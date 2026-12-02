#!/bin/bash
# The send script's guard reads the statement from the public list.  A twin leased the moment it opens may still be a
# stub there; so wait (up to about ninety seconds, the lease is ours meanwhile) until the list shows it in full.
S=/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad
t=$1; out=$2; cd /home/user/pequalnp-proofs; export PATH=$HOME/.elan/bin:$PATH
for i in 1 2 3 4 5 6 7 8 9 10; do
  if python3 -c "
import json,sys
try: g=json.load(open('$S/gaps_sweep.json'))
except Exception: sys.exit(1)
x=[y for y in g['gaps'] if y['id']=='$t']
sys.exit(0 if x and x[0].get('statement') else 1)"; then
    NOCHECK=1 BG_RELEASE=1 exec bash generator/submit.sh $t $out
  fi
  sleep 8
  curl -s -m 60 https://data.pequalnp.com/data/desk/gaps.json -o $S/gaps_sweep.json.t$t && python3 -c "
import json,os
json.load(open('$S/gaps_sweep.json.t$t')); os.replace('$S/gaps_sweep.json.t$t','$S/gaps_sweep.json')" 2>/dev/null
done
echo "the public list never showed $t in full: not sent"; exit 5
