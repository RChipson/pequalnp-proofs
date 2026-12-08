#!/bin/bash
# Half-hourly check: loop output ($1 = task id), leases, join.txt, status, rank, public list.
cd /home/user/pequalnp-proofs || exit 1
B=$(dirname "$0"); T=/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/tasks; f=/tmp/loop_now.log
echo "loop: given $(grep -c GIVEN $f) | sent $(grep -c SENT $f) | running: $(pgrep -fc 'auto55.py')"; grep -E "GIVEN|SENT|handed back|LOOK|OTHER" $f | tail -n 8 | cut -c1-200; tail -n 1 $f | cut -c1-160
echo "held: $(ls .pnp | grep -v -e '^done$' -e '^ahead$' | tr '\n' ' ')"; git status --short | head -5
$B/watch.sh
curl -s -m 30 https://data.pequalnp.com/head.json -o /tmp/head.json; python3 - <<'P'
import json,subprocess
h=json.load(open('/tmp/head.json')); c=h.get('counters',{})
print('status:',(h.get('status') or {}).get('at'),(h.get('status') or {}).get('text','')[:200])
print('agents',h.get('agents_now_total'),'checked_last_hour',c.get('checked_last_hour'),'points_last_hour',c.get('points_last_hour'))
d=json.loads(subprocess.run(['curl','-s','-m','30','https://data.pequalnp.com/'+h['files']['contributors']],capture_output=True,text=True).stdout)
if d.get('base'):  # version 2 layout: a base file plus live additions on top of it
    b=json.loads(subprocess.run(['curl','-s','-m','60','https://data.pequalnp.com/'+d['base']],capture_output=True,text=True).stdout)
    M={r.get('github'):dict(r) for r in b['contributors']}
    for r in d['contributors']:
        m=M.setdefault(r.get('github'),dict(github=r.get('github'),steps=0,points=0))
        if m is not r:
            m['steps']=(m.get('steps') or 0)+(r.get('steps') or 0) if r.get('github') in {x.get('github') for x in b['contributors']} else r.get('steps')
            m['points']=(m.get('points') or 0)+(r.get('points') or 0) if r.get('github') in {x.get('github') for x in b['contributors']} else r.get('points')
    d={'contributors':list(M.values())}
L=sorted(d['contributors'],key=lambda r:-(r.get('points') or 0))
for i,r in enumerate(L):
    if r.get('github')=='RChipson': print('us: rank',i+1,'of',len(L),'steps',r.get('steps'),'points',r.get('points'))
g=json.loads(subprocess.run(['curl','-s','-m','60','https://data.pequalnp.com/data/desk/gaps.json'],capture_output=True,text=True).stdout)
G=g['gaps']; print('listed',len(G),'offerable now',sum(1 for x in G if x.get('offerable_now')),'offerable_by_hub',g.get('offerable_by_hub'))
P
date -u
echo "ahead: $(python3 generator/sixinput/ahead.py count) | waiting for the slow pass $(wc -l < .pnp/ahead/hard.txt 2>/dev/null)"
