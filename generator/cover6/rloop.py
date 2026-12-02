"""Refute units from the desk (generator/desk.py next --another --kind refute).  A refute unit's statement is already
the negation of the claim it refutes (join.txt).  The ones we can prove are the opposite twins of the false
"union of at most k subcubes" rows: a proof compiled ahead is used when there is one, else it is built and compiled
now.  Any other refute unit goes back at once with the honest reason.  Usage: rloop.py --minutes N"""
import json, os, re, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import gencov
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
os.chdir('/home/user/pequalnp-proofs')
MIN = float(sys.argv[sys.argv.index('--minutes') + 1]) if '--minutes' in sys.argv else 100
end = time.time() + MIN * 60; OUT = f'{S}/cov/rout'; os.makedirs(OUT, exist_ok=True)
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
def log(*a): print(time.strftime('%H:%M:%S', time.gmtime()), *a, flush=True)
def release(step, why='other'):
    r = subprocess.run(['python3', 'generator/desk.py', 'release', step, why], capture_output=True, text=True); return r.stdout.strip()[:60]
log('refute loop for', MIN, 'minutes')
while time.time() < end:
    # (solid units only: the twins are solid, and a hard unit must be kept twenty minutes before it may go back)
    q = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--kind', 'refute', '--level', 'solid'], capture_output=True, text=True)
    if q.returncode == 120: log('STOPPED by the project:', q.stdout.strip()[:200]); break
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', q.stdout, re.M)
    if not m:
        msg = ' '.join(q.stdout.split())
        try: until = float(open('/tmp/desk_paused_until_refute').read().strip())
        except Exception: until = 0
        wait = min(max(until - time.time(), 20), 320)
        if 'five units' in msg: wait = 20
        log('none |', msg[:110], '| asking again in', int(wait), 's'); time.sleep(wait); continue
    step = m.group(1); d = json.load(open(f'.pnp/{step}.json')); stmt = d['gap']['statement'].strip(); tm = d['lease'].get('terms') or {}
    pre = f'{S}/cov/pre/{step.replace("-", "_")}.lean'; out = None; why = ''
    if os.path.exists(pre + '.ok') and os.path.exists(pre + '.stmt') and open(pre + '.stmt').read().strip() == stmt:
        out = pre; why = 'compiled ahead'
    else:
        try: text, facts = gencov.build(step, stmt)
        except Exception as e: text, facts = None, 'generator error: ' + str(e)[:80]
        if text is not None:
            o = f'{OUT}/{step.replace("-", "_")}.lean'; open(o, 'w').write(text)
            c = subprocess.run(f'flock /tmp/lean_six_0.lock python3 generator/onenot8k/compile_capped.py {o} 9 400', shell=True, capture_output=True, text=True, env=ENV)
            if c.returncode == 0: out = o; why = str(facts) + ' | ' + c.stdout.strip().split('\n')[-1]
            else: why = 'does not compile here: ' + c.stdout.strip()[-80:]
        else: why = str(facts)
    if out is None and tm.get('level') in ('hard', 'open'):
        # join.txt: give a hard unit at least twenty minutes first
        log('a hard unit we cannot prove:', step, '| kept twenty minutes, then handed back as out_of_time')
        time.sleep(20 * 60 + 5); log('handed back', step, release(step, 'out_of_time')); continue
    if out is None:
        log('handed back', step, '|', tm.get('points'), 'points |', (d['gap'].get('title') or '')[:70], '|', why[:90], '|', release(step)); time.sleep(45); continue
    s = subprocess.run(['bash', f'{S}/cov/send_twin.sh', step, out], capture_output=True, text=True, env=ENV)
    last = (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:170]; ok = 'release of' in last or 'pushed L-' in s.stdout
    log('SENT' if ok else 'NOT SENT', step, '|', tm.get('kind'), tm.get('points'), 'points', '| racing' if tm.get('race') else '| first holder', '|', why[:60], '|', last)
    if not ok and os.path.exists(f'.pnp/{step}.json'): log('handed back', step, release(step))
    time.sleep(3)
log('bounded run over')
