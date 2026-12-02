#!/usr/bin/env python3
"""Works through the rows "Six-bit table with low word A and high word B has an exact cover by at most k axis-aligned
subcubes" on the public list (generator/cover6/gencov.py finds the subcubes and writes the file).

For each free row: the cover is computed and the file compiled here first (seconds); the unit is then asked for with
the proof in hand (generator/desk.py next --another --proof-of) and the file sent with generator/submit.sh; the
lease is released as submitted once the pull request shows.  A row with no cover within its bound is left alone.

  python3 generator/cover6/cloop.py --minutes 110 --copy 0
"""
import fcntl, json, os, random, re, subprocess, sys, time
ROOT = '/home/user/pequalnp-proofs'
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
sys.path.insert(0, f'{ROOT}/generator/cover6')
import gencov
MIN = float(sys.argv[sys.argv.index('--minutes') + 1]) if '--minutes' in sys.argv else 110
COPY = int(sys.argv[sys.argv.index('--copy') + 1]) if '--copy' in sys.argv else 0
LIST = f'{S}/gaps_sweep.json'
TRIED = '/tmp/cloop_tried.txt'
OUT = f'{S}/cov/out'
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
LOGF = f'/tmp/loop_cov_{COPY}.log'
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
    # (any wording of the family, and its opposite rows: the statement decides, not the title)
    def ours(g):
        st = (g.get('statement') or '').strip()
        return gencov.parse(st[3:-1] if st.startswith('¬ (') and st.endswith(')') else st) is not None
    return [g for g in gaps if 'ix-bit table' in (g.get('title') or '') and ours(g)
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
log('cover loop copy', COPY, 'for', MIN, 'minutes')
dry = False
while time.time() < end and not os.path.exists('/tmp/cloop_stop'):
    g = claim(rows())
    if not g:
        if not dry: log('no free row of the family left that we have not tried; looking again every 20 seconds')
        dry = True; time.sleep(20); continue
    dry = False
    step = g['id']; stmt = (g.get('statement') or '').strip()
    try: text, facts = gencov.build(step, stmt)
    except Exception as e: text, facts = None, 'error: ' + repr(e)[:120]
    if text is None:
        log('left alone', step, '|', facts); continue
    # the proof first (three seconds), then the unit with it
    out = f'{OUT}/{step.replace("-", "_")}.lean'; open(out, 'w').write(text)
    c = subprocess.run(f'flock /tmp/lean_six_{COPY % 2}.lock python3 generator/onenot8k/compile_capped.py {out} 8 200', shell=True, capture_output=True, text=True, env=ENV)
    last = (c.stdout.strip().split('\n') or [''])[-1]
    if c.returncode != 0:
        log('left alone', step, '| does not compile here:', last[-80:], '|', facts); continue
    q = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--proof-of', step], capture_output=True, text=True)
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
    s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
    lastl = (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:170]
    ok = 'release of' in lastl
    log('SENT' if ok else 'NOT SENT', step, '|', pts, 'points |', facts, '|', last, '|', lastl)
    if not ok and os.path.exists(f'.pnp/{step}.json'): release(step)
log('bounded run over; held now:', held())
