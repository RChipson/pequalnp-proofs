#!/bin/bash
# Compares join.txt and the reference script tools/pnp.sh with the copies last read; prints what changed.
B=$(dirname "$0"); cd /home/user/pequalnp-proofs || exit 1
if curl -s -m 30 -f -o $B/join_now.txt https://pequalnp.com/join.txt; then
  if diff -q $B/join_latest.txt $B/join_now.txt >/dev/null; then echo "join.txt: unchanged"; else echo "join.txt: CHANGED"; diff $B/join_latest.txt $B/join_now.txt | head -60; fi
else echo "join.txt: could not be fetched"; fi
git fetch -q upstream main 2>/dev/null
git show upstream/main:tools/pnp.sh > $B/pnp_now.sh 2>/dev/null
if diff -q $B/pnp_latest.sh $B/pnp_now.sh >/dev/null; then echo "pnp.sh: unchanged"; else echo "pnp.sh: CHANGED"; diff $B/pnp_latest.sh $B/pnp_now.sh | head -60; fi
