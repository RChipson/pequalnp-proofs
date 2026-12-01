#!/usr/bin/env python3
"""Works through the rows "Relation N on K classes: the 0/1 points of its hull modulo m are (not) exactly the
relation" on the public list (generator/hull/genhull.py makes the file for the true side of each pair).

For each free row: which side is true is computed first (a fraction of a second; the false side is left alone);
the unit is then taken from the desk by name (generator/desk.py next --another --unit), the file is compiled here
and sent with generator/submit.sh; the lease is released as submitted once the pull request shows.  A unit whose
file does not compile here is handed back at once.

  python3 generator/hull/hloop.py --minutes 110 --copy 0
"""
import fcntl, json, os, random, re, subprocess, sys, time
ROOT = '/home/user/pequalnp-proofs'
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
sys.path.insert(0, f'{ROOT}/generator/hull')
import genhull
MIN = float(sys.argv[sys.argv.index('--minutes') + 1]) if '--minutes' in sys.argv else 110
COPY = int(sys.argv[sys.argv.index('--copy') + 1]) if '--copy' in sys.argv else 0
LIST = f'{S}/gaps_sweep.json'
TRIED = '/tmp/hloop_tried.txt'
OUT = f'{S}/hull/out'
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
LOGF = f'/tmp/loop_hull_{COPY}.log'
os.chdir(ROOT); os.makedirs(OUT, exist_ok=True)
open(LOGF, 'w').close()
def log(*a):
    with open(LOGF, 'a') as f: f.write(time.strftime('%H:%M:%S ', time.gmtime()) + ' '.join(str(x) for x in a) + '\n')

def held():
    return sorted(f[:-5] for f in os.listdir('.pnp') if f.endswith('.json') and not f.startswith('.'))

def rows():
    if not os.path.exists(LIST) or time.time() - os.path.getmtime(LIST) > 25:
        subprocess.run(['curl', '-s', '-m', '60', 'https://data.pequalnp.com/data/desk/gaps.json', '-o', LIST + f'.h{COPY}'], capture_output=True)
        try: json.load(open(LIST + f'.h{COPY}')); os.replace(LIST + f'.h{COPY}', LIST)
        except Exception: pass
    try: gaps = json.load(open(LIST))['gaps']
    except Exception: return []
    return [g for g in gaps if re.match(r'Relation \d+ on \d+ classes(: the 0/1 points of its hull modulo \d+ are | equals the set of 0/1 points of its hull modulo | differs from the set of 0/1 points of its hull modulo )', g.get('title') or '')
            and str(g.get('pr_open', '0')) in ('0', 'None') and not g.get('held_now') and g.get('offerable_now') is not False]

def claim(rs):
    with open(TRIED, 'a+') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.seek(0); done = set(f.read().split())
        rs = [g for g in rs if g['id'] not in done]
        if not rs: return None
        g = random.choice(rs)
        f.write(g['id'] + '\n'); f.flush(); return g

def release(step, why='other'):
    subprocess.run(['python3', 'generator/desk.py', 'release', step, why], capture_output=True, text=True)

end = time.time() + 60 * MIN
log('hull loop copy', COPY, 'for', MIN, 'minutes')
dry = False
while time.time() < end and not os.path.exists('/tmp/hloop_stop'):
    g = claim(rows())
    if not g:
        if not dry: log('no free row of the family left that we have not tried; looking again every 20 seconds')
        dry = True; time.sleep(20); continue
    dry = False
    step = g['id']; stmt = (g.get('statement') or '').strip()
    try: text, facts = genhull.build(step, stmt)
    except Exception as e: text, facts = None, 'error: ' + repr(e)[:120]
    if text is None:
        if facts != 'the false side of the pair': log('left alone', step, '|', facts)
        continue
    while len(held()) >= 5: time.sleep(3)      # join.txt: up to five units held at a time
    q = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--unit', step], capture_output=True, text=True)
    if q.returncode == 120: log('STOPPED by the project:', q.stdout.strip()[:200]); sys.exit(0)
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', q.stdout, re.M)
    if not m or m.group(1) != step:
        if m: release(m.group(1))
        log('not leased', step, '|', ' '.join(q.stdout.split())[-150:])
        if 'PAUSED' in q.stdout or 'No new step is handed out' in q.stdout: time.sleep(60)
        continue
    lease = json.load(open(f'.pnp/{step}.json')); lg = lease['gap']; pts = (lease['lease'].get('terms') or {}).get('points')
    if (lg.get('statement') or '').strip() != stmt or str(lg.get('pr_open', '0')) not in ('0', 'None'):
        release(step); log('handed back', step, '| the leased unit differs from the list, or a pull request is already waiting'); continue
    out = f'{OUT}/{step.replace("-", "_")}.lean'; open(out, 'w').write(text)
    c = subprocess.run(f'flock /tmp/lean_six_{COPY % 2}.lock python3 generator/onenot8k/compile_capped.py {out} 10 300', shell=True, capture_output=True, text=True, env=ENV)
    last = (c.stdout.strip().split('\n') or [''])[-1]
    if c.returncode != 0:
        release(step); log('handed back', step, '| does not compile here:', last[-80:], '|', facts); continue
    s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
    lastl = (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:170]
    ok = 'release of' in lastl
    log('SENT' if ok else 'NOT SENT', step, '|', pts, 'points |', facts, '|', last, '|', lastl)
    if not ok and os.path.exists(f'.pnp/{step}.json'): release(step)
log('bounded run over; held now:', held())
