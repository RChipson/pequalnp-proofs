#!/bin/bash
# Every bounded loop side by side (each ends by itself after 112 minutes); a loop still running is not started twice.
cd /home/user/pequalnp-proofs || exit 1
start() { if pgrep -f -- "$(echo "$*" | sed 's/^nice -n [0-9]* //')" >/dev/null; then echo "already running: $*"; else "$@" & fi; }
for c in 2 3 4 5; do pgrep -f "sweep.py --minutes [0-9]* --copy $c --family six" >/dev/null || python3 generator/onenot8k/sweep.py --minutes 112 --copy $c --family six & done
start python3 generator/onenot8k/sweep.py --minutes 112 --copy 6 --family promise
start python3 generator/onenot8k/sweep.py --minutes 112 --copy 7 --family three
for c in 0 1; do start python3 generator/onenot8k/sweep.py --minutes 112 --copy $c --family side5; done
for c in 0 1 2 3; do start python3 generator/onenot8k/sweep.py --minutes 112 --copy $c --family inc7; done
for c in 0 1; do start python3 generator/onenot8k/sweep.py --minutes 112 --copy $c --family tab2; done
pgrep -f "sweep.py --minutes [0-9]* --copy 0$" >/dev/null || python3 generator/onenot8k/sweep.py --minutes 112 --copy 0 &
for c in 9 10 11 12 13; do pgrep -f "sweep.py --minutes [0-9]* --copy $c$" >/dev/null || python3 generator/onenot8k/sweep.py --minutes 112 --copy $c & done
pgrep -f "auto55.py --minutes [0-9]* --copy 0 " >/dev/null || ( python3 -u generator/table1a5/auto55.py --minutes 112 --copy 0 --max-held 4 2>&1 | tee -a /tmp/loop_desk.log > /dev/null ) &
for c in 0 1 2 3; do VLOOP_MAX=99 start python3 generator/value7/vloop.py --minutes 112 --copy $c; done
for c in 20 21 22 23; do pgrep -f "vloop.py --minutes [0-9]* --copy $c$" >/dev/null || VLOOP_FAM=side5 VLOOP_MAX=99 python3 generator/value7/vloop.py --minutes 112 --copy $c & done
for c in 1 2; do pgrep -f "auto55.py --minutes [0-9]* --copy $c " >/dev/null || ( python3 -u generator/table1a5/auto55.py --minutes 112 --copy $c --max-held 4 2>&1 | tee /tmp/loop_desk$c.log > /dev/null ) & done
for c in 0 1 2 3; do pgrep -f "hloop.py --minutes [0-9]* --copy $c$" >/dev/null || python3 generator/hull/hloop.py --minutes 112 --copy $c & done
for c in 0 1; do pgrep -f "cloop.py --minutes [0-9]* --copy $c$" >/dev/null || python3 generator/cover6/cloop.py --minutes 112 --copy $c & done
# (the workers that prepare six-input proofs ahead are left out while the six-by-six value builds need the cores)
pgrep -f "auto55.py --minutes [0-9]* --copy 0 " >/dev/null || true
pgrep -f "cover6/rloop.py" >/dev/null || ( python3 -u generator/cover6/rloop.py --minutes 112 2>&1 | tee -a /tmp/loop_refute.log > /dev/null ) &
pgrep -f "cover6/twins.py" >/dev/null || ( python3 generator/cover6/twins.py 112 >> /tmp/loop_twins.log 2>&1 ) &
wait
echo "all loops over $(date -u)"
