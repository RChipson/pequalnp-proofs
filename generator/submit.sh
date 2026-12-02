#!/bin/bash
# Usage: generator/submit.sh <step id, e.g. L-meta-5006 or R-meta-5006-1> <proof file>
# Sends one proof (or reduction) exactly as https://pequalnp.com/join.txt asks:
#   - only for a step we hold a live lease on (.pnp/<step>.json, written by generator/desk.py);
#   - the lease is renewed once first, and nothing is sent if the desk answers 410;
#   - the project's own file-rule guard is run against the live step list;
#   - one branch named after the step, ONE unsigned commit whose message is the step id,
#     one file, made off upstream/main with the numbered no-reply address;
#   - the request line (the step id, the lease id for the pull request's Lease line, and the word types when the file declares its own data types or
#     instances) makes the fork's workflow open the pull request;
#   - once the desk shows the pull request, the lease is released with reason submitted
#     (reason reduced for a reduction).
# Set NOCHECK=1 to skip the local run of the project's checker afterwards.
set -e
ID=$1; SRC=$2
# The checks and the proof commit below touch only this step's own scratch folder and its own branch, so several
# sends may run side by side; the lock is taken further down, for the request file in the shared working tree.
S=${SCRATCH:-/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad}
cd /home/user/pequalnp-proofs
case "$ID" in
  L-*) STEP=$ID;;
  R-*) STEP=L-$(echo "$ID" | cut -d- -f2-3);;
  *) echo "not a step id: $ID"; exit 1;;
esac
[ -f .pnp/$STEP.json ] || { echo "no live lease on $STEP: nothing is sent"; exit 1; }
F=lean/PEqualNP/Outside/$(echo "$ID" | tr '-' '_').lean
# a value step's file is named after the value claimed (set by: generator/desk.py value <step> <k>)
if [ "${ID#L-}" != "$ID" ]; then
  LF=$(python3 -c "import json;print(json.load(open('.pnp/$STEP.json'))['gap'].get('file') or '')")
  echo "$LF" | grep -Eq '^lean/PEqualNP/Outside/[A-Za-z0-9_]+\.lean$' && F=$LF
fi
W=$S/send-$ID; mkdir -p $W
if grep -q '"' "$SRC"; then echo "double quote in file"; exit 1; fi
[ "$(wc -c < "$SRC")" -le 524288 ] || { echo "file larger than 512 KiB"; exit 1; }

# renew once before sending; a 410 means the step is settled or withdrawn
LEASE=$(python3 -c "import json;print(json.load(open('.pnp/$STEP.json'))['lease']['id'])")
CODE=$(curl -sS -m 30 -o $W/beat.json -w '%{http_code}' -X POST "https://pequalnp.com/desk/beat?lease=$LEASE")
# join.txt: after a 503 "the desk is loading its list" nothing changed and the same request is sent again; a beat
# is safe to repeat in any case (it only moves the lease's end)
for try in 1 2 3; do
  case "$CODE" in 500|502|503) sleep $((2 + try)); CODE=$(curl -sS -m 30 -o $W/beat.json -w '%{http_code}' -X POST "https://pequalnp.com/desk/beat?lease=$LEASE");; *) break;; esac
done
[ "$CODE" = 200 ] || { echo "the desk answered $CODE to the renewal: not sending"; exit 1; }
# A pull request for the same step may already be waiting (the desk's list of them runs minutes behind): then
# a second one only burdens the checker, and the desk pauses a handle that keeps sending such duplicates.
# GitHub is asked directly; if it cannot be asked, nothing is sent.
SEEN="?"
# the search is limited to a few calls a minute: when it cannot be asked, it is asked again a little later (three tries)
for try in 1 2 3; do
  SEEN=$(gh api -X GET search/issues -f q="repo:open-goat/pequalnp-proofs is:pr in:title $ID" --jq '[.items[] | select(.title | test("(^|[^0-9A-Za-z-])'$ID'($|[^0-9])"))] | length' 2>/dev/null || echo "?")
  [ "$SEEN" != "?" ] && break
  sleep 25
done
if [ "$SEEN" != 0 ] && [ "$SEEN" != "?" ]; then
  # join.txt: a unit you took is yours alone while you hold it.  When our lease is the first one (its terms do not say
  # "racing another holder") and was issued before every pull request that is there, those came from later, racing
  # or leaseless proofs, and ours is still sent.  (A pull request older than our lease is a first holder's: we drop.)
  FIRST=$(gh api -X GET search/issues -f q="repo:open-goat/pequalnp-proofs is:pr in:title $ID" --jq '[.items[] | select(.title | test("(^|[^0-9A-Za-z-])'$ID'($|[^0-9])")) | .created_at] | min' 2>/dev/null || echo "")
  OURS=$(python3 -c "
import json
t=json.load(open('.pnp/$STEP.json'))['lease'].get('terms') or {}
print('' if t.get('race') else (t.get('issued_at') or ''))" 2>/dev/null || echo "")
  if [ -n "$FIRST" ] && [ -n "$OURS" ] && [[ "${OURS:0:19}" < "${FIRST:0:19}" ]]; then
    echo "pull requests for $ID are there ($SEEN), all opened after our first lease of ${OURS:0:19}: sending ours"; SEEN=0
  fi
fi
if [ "$SEEN" != 0 ]; then
  echo "a pull request for $ID is already there, or GitHub could not be asked ($SEEN): nothing is sent"
  python3 generator/desk.py release $STEP other | tail -1
  exit 3
fi

# another job may be fetching at the same moment (the ref is then locked): in that case its result is as fresh
# (not again when the last fetch is under 40 seconds old: during a large batch the fetch is most of a send's time)
if [ ! -f .git/FETCH_HEAD ] || [ $(( $(date +%s) - $(stat -c %Y .git/FETCH_HEAD) )) -ge 40 ]; then
  git fetch -q upstream main 2>/dev/null || { sleep 2; git fetch -q upstream main 2>/dev/null || true; }
fi
# the base is pinned here: other jobs may fetch again while this one runs
BASE=$(git rev-parse upstream/main)
# the project's stop notice, and its rule that a recorded proof is final
if git cat-file -e $BASE:STOP 2>/dev/null; then echo "STOPPED by a notice on the proofs repository: nothing is sent"; exit 120; fi
if git cat-file -e $BASE:$F 2>/dev/null; then echo "$ID was just proved by someone else (its file is on main): nothing is sent"; exit 1; fi
# the file is read from a copy in the scratch folder; nothing is written into the repository's working tree
COPY=$W/proof.lean; cp "$SRC" $COPY
# the public list: the copy the sweeps keep is used when it is under a minute old (the file is several megabytes)
if [ -f $S/gaps_sweep.json ] && [ $(( $(date +%s) - $(stat -c %Y $S/gaps_sweep.json) )) -lt 60 ]; then cp $S/gaps_sweep.json $W/gaps.json
else curl -s https://data.pequalnp.com/data/desk/gaps.json -o $W/gaps.json; fi
if [ "${ID#L-}" != "$ID" ]; then
  # the project's current guard, read from its main branch
  git show $BASE:.github/scripts/outside-guard.mjs > $W/outside-guard.mjs
  node $W/outside-guard.mjs gap $W/gaps.json $ID $F $W check | tail -1
  node $W/outside-guard.mjs imports $COPY $W/imports.json $F check | tail -1
  python3 -c "import json;open('$W/lease-statement.txt','w').write(json.load(open('.pnp/$STEP.json'))['gap']['statement'])"
  cmp $W/statement.txt $W/lease-statement.txt
fi
NOTE=""
if grep -Eq '^[[:space:]]*(private |protected )?(inductive|structure|instance|class)[[:space:]]' "$SRC"; then NOTE=" types"; fi

TRAILER=$'Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>\nClaude-Session: https://claude.ai/code/session_01TpFXUkpyLFra3HXQJVTCWi'
rm -rf $W/wt; git worktree prune; git branch -D $ID 2>/dev/null || true
# ONE unsigned commit with the one file on top of the project's main branch, made without a checkout
# (the project tree is large; a checkout cost many seconds)
WHO=RChipson; MAIL=213504381+RChipson@users.noreply.github.com
BLOB=$(git hash-object -w $COPY)
rm -f $W/index
GIT_INDEX_FILE=$W/index git read-tree $BASE
GIT_INDEX_FILE=$W/index git update-index --add --cacheinfo 100644,$BLOB,$F
TREE=$(GIT_INDEX_FILE=$W/index git write-tree)
COMMIT=$(GIT_AUTHOR_NAME=$WHO GIT_AUTHOR_EMAIL=$MAIL GIT_COMMITTER_NAME=$WHO GIT_COMMITTER_EMAIL=$MAIL git commit-tree $TREE -p $BASE -m "$ID")
[ "$(git diff --name-only $BASE $COMMIT)" = "$F" ] || { echo "the commit does not hold exactly the one file"; exit 1; }
git branch -f $ID $COMMIT
# the proof branch first, outside the lock (several sends push their branches side by side); the request that makes
# the fork's workflow open the pull request follows under the lock, when the branch is on the fork
PUSHED=""
for i in 1 2 3 4; do git push -q origin $ID && { PUSHED=1; break; }; sleep $((2**i)); done
[ -n "$PUSHED" ] || { echo "the push was refused four times: NOT sent (is there already a branch $ID on the fork?)"; exit 1; }
# one request at a time from here: the request file is committed in the shared working tree and pushed
exec 9>/tmp/submit_sh.lock; flock 9
echo "$ID $LEASE$NOTE" >> generator/pr-requests.txt
git add generator/pr-requests.txt
git commit -q -m "Request a pull request for $ID" -m "$TRAILER"
PUSHED=""
for i in 1 2 3 4; do git push -q origin claude/optimistic-ride-tshloe && { PUSHED=1; break; }; sleep $((2**i)); done
[ -n "$PUSHED" ] || { echo "the request could not be pushed four times: the branch $ID is on the fork, the request line is committed here"; exit 1; }
echo "pushed $ID at $(git rev-parse --short $COMMIT)$NOTE, $(date -u)"

# wait until the desk shows the pull request, then report it.  The lock is given up first; with BG_RELEASE=1
# the wait runs in the background (the lease stays on its renewal job until the release), so that the caller
# can go on to its next step.
flock -u 9; exec 9>&-
REASON=submitted; [ "${ID#R-}" != "$ID" ] && REASON=reduced
wait_and_release() {
  # (GitHub allows 30 searches a minute for all jobs together: during a burst of sends each waiting release asks
  # only every 20 seconds, first after 45; a sent unit counts among the five held until it is released, so a
  # shorter wait lets the next unit be taken sooner)
  sleep 25
  for i in $(seq 1 120); do
    sleep 20
    # our own pull request, not somebody else's on the same step
    if [ "$(gh api -X GET search/issues -f q="repo:open-goat/pequalnp-proofs is:pr author:RChipson in:title $ID" --jq '[.items[] | select(.title == "'$ID'")] | length' 2>/dev/null)" = 1 ]; then
      python3 generator/desk.py release $STEP $REASON; break
    fi
    [ $i = 120 ] && echo "no pull request seen after 40 minutes: lease NOT released, look at the workflow run"
  done
}
if [ -n "$BG_RELEASE" ]; then
  ( wait_and_release > /tmp/release_$ID.log 2>&1 & )
  echo "release of $STEP follows in the background once the pull request shows"
  exit 0
fi
wait_and_release
if [ -z "$NOCHECK" ] && [ "${ID#L-}" != "$ID" ]; then
  cp "$SRC" $F
  (export PATH=$HOME/.elan/bin:$PATH; flock /tmp/lean.lock node tools/check-lean.mjs $F $W/statement.txt check > $W/checker.log 2>&1; echo "exit $?" >> $W/checker.log; rm -f $F) > /dev/null 2>&1 &
  rm -f $F
fi
