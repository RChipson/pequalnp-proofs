#!/usr/bin/env python3
"""Works through the value rows "The 7-input function with table T has an AND/OR/NOT circuit of fan-in two with at
most VALUE gates, and none smaller" on the public list, as https://pequalnp.com/join.txt asks for a value unit:

  1. the proof is made first (generator/value7/gen7v.py: the least k and the file) and compiled here;
  2. the unit is asked for by name with the proof in hand (generator/desk.py next --another --value --proof-of);
  3. the value is recorded (generator/desk.py value <unit> <k>, which names the file V_<gap>__k<k>.lean and fixes the
     statement, as tools/pnp.sh value does) and the file is sent with generator/submit.sh; the lease is released as
     submitted once the pull request shows.

Only rows with a known bound of at most 12 gates are tried (the method settles about three in four of those in
seconds, none of the larger ones).  A row another team has a pull request for is left alone.

  python3 generator/value7/vloop.py --minutes 95 --copy 0
"""
import fcntl, json, os, random, re, subprocess, sys, time
ROOT = '/home/user/pequalnp-proofs'
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
sys.path.insert(0, f'{ROOT}/generator/value7')
import gen7v
MIN = float(sys.argv[sys.argv.index('--minutes') + 1]) if '--minutes' in sys.argv else 95
COPY = int(sys.argv[sys.argv.index('--copy') + 1]) if '--copy' in sys.argv else 0
MAXV = int(os.environ.get('VLOOP_MAX', '12'))
LIST = f'{S}/gaps_sweep.json'
# VLOOP_FAM=side5: the value rows "On one active row and one active column, table T needs exactly VALUE AND/OR/NOT
# gates of fan-in at most two" (generator/sidefive/gen5w.py) instead of the seven-input rows
FAM5 = os.environ.get('VLOOP_FAM') == 'side5'
# VLOOP_FAM=six: the value rows "Six-by-six table T needs exactly VALUE AND/OR/NOT gates ... on one active row and
# column" (generator/six/gen6v.py; hard units, so the proof is made first, as for the side-five tables)
FAM6 = os.environ.get('VLOOP_FAM') == 'six'
TITLE = (r'On one active row and one active column, table \d+ needs exactly VALUE AND/OR/NOT gates' if FAM5
         else r'Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates .* on one active row and column' if FAM6
         else r'The 7-input function with table \d+ has an AND/OR/NOT circuit')
TRIED = '/tmp/vloop_tried_side5.txt' if FAM5 else '/tmp/vloop_tried_six.txt' if FAM6 else '/tmp/vloop_tried.txt'
OUT = f'{S}/val/out5' if FAM5 else f'{S}/val/out6' if FAM6 else f'{S}/val/out'
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
LOGF = f'/tmp/loop_value5_{COPY}.log' if FAM5 else f'/tmp/loop_value6_{COPY}.log' if FAM6 else f'/tmp/loop_value_{COPY}.log'
if FAM6:
    sys.path.insert(0, f'{ROOT}/generator/six')
    import gen6v
if FAM5:
    sys.path.insert(0, f'{ROOT}/generator/sidefive')
    import gen5w
os.chdir(ROOT); os.makedirs(OUT, exist_ok=True)
os.environ['GEN7V_LOCK'] = f'/tmp/lean_six_{COPY % 2}.lock'
open(LOGF, 'w').close()
def log(*a):
    with open(LOGF, 'a') as f: f.write(time.strftime('%H:%M:%S ', time.gmtime()) + ' '.join(str(x) for x in a) + '\n')

def held():
    return sorted(f[:-5] for f in os.listdir('.pnp') if f.endswith('.json') and not f.startswith('.'))

def rows():
    if not os.path.exists(LIST) or time.time() - os.path.getmtime(LIST) > 25:
        subprocess.run(['curl', '-s', '-m', '60', 'https://data.pequalnp.com/data/desk/gaps.json', '-o', LIST + f'.v{COPY}'], capture_output=True)
        try: json.load(open(LIST + f'.v{COPY}')); os.replace(LIST + f'.v{COPY}', LIST)
        except Exception: pass
    try: gaps = json.load(open(LIST))['gaps']
    except Exception: return []
    rs = [g for g in gaps if g.get('kind') == 'value' and re.match(TITLE, g.get('title') or '')
            and isinstance(g.get('value_max'), int) and g['value_max'] <= MAXV
            and str(g.get('pr_open', '0')) in ('0', 'None') and not g.get('held_now')]      # (the desk says whether it hands a row out)
    if FAM6:
        # the rows without a bound on NOT gates first, then the smaller bounds; copies start at different rows
        rs = [g for g in rs if g.get('offerable_now') is not False]
        rs.sort(key=lambda g: ('with at most' in g['title'], g['value_max'], g['id']))
        rs = rs[COPY::max(1, int(os.environ.get('VLOOP_COPIES', '1')))] or rs
    return rs

def claim(rs):
    with open(TRIED, 'a+') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.seek(0); done = set(f.read().split())
        rs = [g for g in rs if g['id'] not in done]
        if not rs: return None
        # rows the list shows as offerable (or too new to carry the flag) before the others; then the smaller bounds
        # ... and among those the newest posting first (older rows are mostly taken by the time we come to them)
        key = lambda g: (g.get('offerable_now') is False, g['value_max'] > 12, -int((g.get('posted_at') or '0')[:16].replace('-', '').replace('T', '').replace(':', '') or 0), g['value_max'])
        lo = min(key(g) for g in rs)
        g = random.choice([g for g in rs if key(g) == lo])
        f.write(g['id'] + '\n'); f.flush(); return g

def pr_seen(step):
    # GitHub allows 30 searches a minute for all loops together: the calls are spaced under one lock, and only a
    # plain number counts as an answer (the same lock file as generator/onenot8k/sweep.py)
    for attempt in range(6):
        with open('/tmp/gh_search.lock', 'a+') as f:
            fcntl.flock(f, fcntl.LOCK_EX); f.seek(0)
            try: last = float(f.read().strip() or 0)
            except Exception: last = 0
            wait = last + 2.4 - time.time()
            if wait > 0: time.sleep(wait)
            r = subprocess.run(['gh', 'api', '-X', 'GET', 'search/issues', '-f', f'q=repo:open-goat/pequalnp-proofs is:pr in:title {step}',
                                '--jq', '[.items[] | select(.title | startswith("' + step + '"))] | length'], capture_output=True, text=True)
            f.seek(0); f.truncate(); f.write(str(time.time())); f.flush()
        out = r.stdout.strip()
        if r.returncode == 0 and out.isdigit(): return out
        time.sleep(20)
    return ''

def take(step):
    """The unit is asked for by name before it is proved (join.txt: take the unit from the desk before you prove it).
    Returns 'leased', 'proof' (the desk hands new units only against a finished proof just now), or 'no'."""
    while len(held()) >= 5: time.sleep(3)      # join.txt: up to five units held at a time
    q = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--value', '--unit', step], capture_output=True, text=True)
    if q.returncode == 120: log('STOPPED by the project:', q.stdout.strip()[:200]); sys.exit(0)
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', q.stdout, re.M)
    if m and m.group(1) == step: return 'leased'
    if m: subprocess.run(['python3', 'generator/desk.py', 'release', m.group(1), 'other'], capture_output=True, text=True)
    if 'have=proof' in q.stdout or 'PAUSED' in q.stdout: return 'proof'
    if 'five units are held' in q.stdout: return 'later'      # (our own limit: asked again in five minutes)
    if 'not open' in q.stdout: return 'notopen'       # posted minutes ago: the desk has not opened it yet
    # another team's lease ran out, or they passed: the row rests for a while and is then free again.  Those are the
    # rows other teams could not do; they are asked for again in five minutes.
    if 'resting_after_expiry' in q.stdout or '(passed)' in q.stdout: return 'later'
    # "No new step is handed out until the list is updated ... Ask again in 2 minutes": the whole desk waits
    if 'No new step is handed out' in q.stdout: return 'hold'
    log('not leased', step, '|', ' '.join(q.stdout.split())[-150:])
    return 'no'

def untry(step):
    # a row the desk has not opened yet is not counted as tried: it is asked for again later
    with open(TRIED, 'a+') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.seek(0); ids = [x for x in f.read().split() if x != step]
        f.seek(0); f.truncate(); f.write('\n'.join(ids) + ('\n' if ids else ''))

def offer(step, tmpl, out, k, facts, last, leased=False):
    """The proof is in hand: the unit is asked for (unless it is leased already), the value recorded, the file sent.
    Returns 'sent', 'drop', or the number of seconds after which the desk asks to bring the proof back (another
    agent holds the unit)."""
    while not leased and len(held()) >= 5: time.sleep(3)      # join.txt: up to five units held at a time
    q = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--value', '--proof-of', step], capture_output=True, text=True) if not leased else None
    if q is not None and q.returncode == 120: log('STOPPED by the project:', q.stdout.strip()[:200]); sys.exit(0)
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', q.stdout, re.M) if q is not None else None
    if q is not None and (not m or m.group(1) != step):
        log('not leased', step, '|', ' '.join(q.stdout.split())[-170:])
        if m: subprocess.run(['python3', 'generator/desk.py', 'release', m.group(1), 'other'], capture_output=True, text=True)
        if 'PAUSED' in q.stdout: time.sleep(60); return 120
        ra = re.search(r'\[retry after (\d+) s\]', q.stdout)
        if ra and 'not open' not in q.stdout: return int(ra.group(1)) + 5
        if 'desk answered 5' in q.stdout: return 30
        return 'drop'
    lease = json.load(open(f'.pnp/{step}.json')); pts = (lease['lease'].get('terms') or {}).get('points')
    lg = lease['gap']
    if (lg.get('template') or '').strip() != tmpl or lg.get('kind') != 'value' or k > lg.get('value_max', -1) or str(lg.get('pr_open', '0')) not in ('0', 'None'):
        log(step, ': the leased unit differs from the list or a pull request is already waiting; handed back')
        subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True); return 'drop'
    v = subprocess.run(['python3', 'generator/desk.py', 'value', step, str(k)], capture_output=True, text=True)
    if v.returncode != 0:
        log(step, ': the value could not be recorded; handed back |', (v.stdout + v.stderr).strip()[-150:])
        subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True); return 'drop'
    s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
    lastl = (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:170]
    ok = 'release of' in lastl
    log('SENT' if ok else 'NOT SENT', step, '| k', k, '|', pts, 'points |', facts.get('drops'), 'drops, base', facts.get('base'), '|', last, '|', lastl)
    if not ok and os.path.exists(f'.pnp/{step}.json'):
        subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True)
    return 'sent'

end = time.time() + 60 * MIN
log('value loop copy', COPY, 'for', MIN, 'minutes; rows with a bound of at most', MAXV, '| side-five tables' if FAM5 else '| six-by-six tables' if FAM6 else '')
dry = False; sent = 0; pending = []; notopen_until = 0; notopen_log = 0; hold_log = 0; cool = {}; LIMIT = int(os.environ.get('VLOOP_N', '100000'))     # VLOOP_N: stop after this many sends (a first trial)
while time.time() < end and not os.path.exists('/tmp/vloop_stop') and sent < LIMIT:
    # proofs the desk asked to bring back later (another agent held the unit)
    due = [x for x in pending if x[0] <= time.time()]
    for x in due:
        pending.remove(x)
        if pr_seen(x[1]) not in ('0', ''): log('kept proof of', x[1], ': a pull request is already waiting; dropped'); continue
        r2 = offer(*x[1:])
        if r2 == 'sent': sent += 1
        elif r2 != 'drop' and x[0] > time.time() - 1800: pending.append((time.time() + r2,) + x[1:])
    # (rows too new to carry a flag are left out for 40 seconds after the desk said one of them is not open)
    g = claim([x for x in rows() if (time.time() > notopen_until or x.get('offerable_now') is not None) and cool.get(x['id'], 0) < time.time()])
    if not g:
        if not dry: log('no free value row left that we have not tried; looking again every 30 seconds')
        dry = True; time.sleep(30); continue
    dry = False
    step = g['id']; tmpl = (g.get('template') or '').strip()
    def _until0(f):
        try: return float(open(f).read())
        except Exception: return 0
    takefirst = time.time() >= max(_until0('/tmp/desk_proof_only_until'), _until0('/tmp/desk_paused_until'))
    # The side-five value units are hard units: join.txt asks to give a hard unit at least twenty minutes before it
    # is handed back, so a unit taken first and not settled would fill one of the five places for that long.  For
    # this family the proof is made first and the unit is asked for with it (next --proof-of).
    if FAM5 or FAM6: takefirst = False
    # (when the unit is taken first, the desk's answer says whether it is free and whether a pull request waits, and
    # the send script asks GitHub once more before anything goes out: the search here, 25 a minute for all loops
    # together, is kept for the proof-first order)
    if not takefirst and pr_seen(step) not in ('0', ''): log('left alone', step, '| a pull request for it is already waiting'); continue
    if takefirst: time.sleep(0.6)
    # the unit is taken first (it is then ours alone while the proof is made); when the desk hands new units only
    # against a finished proof, the proof is made first and offered with it
    def _until(f):
        try: return float(open(f).read())
        except Exception: return 0
    leased = False
    if takefirst:
        t = take(step)
        if t == 'notopen':
            untry(step)
            if time.time() > notopen_log: log('the newest rows are not open at the desk yet (', step, '); waiting')
            notopen_until = time.time() + 40; notopen_log = time.time() + 600; continue
        if t == 'later': untry(step); cool[step] = time.time() + 300; continue
        if t == 'hold':
            untry(step)
            if time.time() > hold_log: log('the desk hands out no new step until its list is updated; asking again in two minutes')
            hold_log = time.time() + 900; time.sleep(125); continue
        if t == 'no': continue
        leased = (t == 'leased')
        if leased:
            lg0 = json.load(open(f'.pnp/{step}.json'))['gap']
            if str(lg0.get('pr_open', '0')) not in ('0', 'None'):
                subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True)
                log('left alone (handed back)', step, '| a pull request for it is already waiting (the desk)'); continue
        elif pr_seen(step) not in ('0', ''): log('left alone', step, '| a pull request for it is already waiting'); continue
    def back(why):
        if leased: subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True)
    msgs = []
    # (rows with a loose bound from the hub, 13 and more, have sizes of about 12: only the quick chain is tried there)
    os.environ['GEN7V_SIX'] = '1' if g['value_max'] <= 12 else '0'
    try:
        if FAM6:
            t6, v6, f6 = gen6v.build(step, tmpl, g['value_max'], f'{S}/val/work6', log=lambda *a: msgs.append(' '.join(str(x) for x in a)))
            r = (t6, dict(f6, k=v6)) if t6 is not None else None
            if t6 is None: msgs.append(str(f6))
        elif FAM5:
            code5, r5 = gen5w.build(step, tmpl, g['value_max'], int(os.environ.get('GEN5W_SECS', '60')), msgs.append)
            r = r5 if code5 == 0 else None
            if code5: msgs.append(str(r5))
        else:
            r = gen7v.build(step, tmpl, 120, log=msgs.append)
    except Exception as e: r = None; msgs.append('error: ' + repr(e)[:120])
    if not r: back('no proof'); log('left alone' + (' (handed back)' if leased else ''), step, '| bound', g['value_max'], '|', ' / '.join(msgs[-2:])[:170]); continue
    text, facts = r; k = facts['k']
    out = f'{OUT}/V_{step[2:].replace("-", "_")}__k{k}.lean'
    open(out, 'w').write(text)
    if facts.get('compiled'):
        last = facts['compiled']        # (the stronger route compiles its file itself: the compile decides which restriction works)
    else:
        # (the six-by-six files: the checker's own limits are about 6.5 GB and twenty minutes)
        lim = '6.4 1100' if FAM6 else '12.5 300'
        c = subprocess.run(f'flock /tmp/lean_six_{COPY % 2}.lock python3 generator/onenot8k/compile_capped.py {out} {lim}', shell=True, capture_output=True, text=True, env=ENV)
        last = (c.stdout.strip().split('\n') or [''])[-1]
        if c.returncode != 0: back('no compile'); log('does not compile here', step, '| k', k, '|', last[-120:]); continue
    r2 = offer(step, tmpl, out, k, facts, last, leased)
    if r2 == 'sent': sent += 1
    elif r2 != 'drop': pending.append((time.time() + r2, step, tmpl, out, k, facts, last))
log('bounded run over; held now:', held())
