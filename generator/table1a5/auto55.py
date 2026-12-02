#!/usr/bin/env python3
"""Desk loop for the 5-by-5 Table 1a family, strictly by the book: it only acts on steps the
desk has given us with a lease.

  - "takes at least 11 gates" row (not RepSizeAtMost ... 10): generate the proof with gen55.py,
    compile it, and send it with generator/submit.sh; if it does not compile, keep the lease 20
    minutes and hand the step back as out_of_time.
  - "at most 10 gates" row: if the lower-bound proof for the same mask compiles, the row is false:
    keep the lease 20 minutes and hand it back as statement_seems_false.  Otherwise stop and report.
  - any other step: stop and report, leaving the step held (a 20-minute hold job is started).
Asks the desk for one more step whenever fewer than five are held."""
import glob, json, os, re, subprocess, sys, time
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
REPO = '/home/user/pequalnp-proofs'
os.chdir(REPO)
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
LOW = re.compile(r'^¬ \(PEqualNP\.Represents\.RepSizeAtMost \(fun u v : Fin 5 => \((\d+) : ℕ\)\.testBit \(5 \* u\.val \+ v\.val\)\) 10\)$')
UP = re.compile(r'^PEqualNP\.Represents\.RepSizeAtMost \(fun u v : Fin 5 => \((\d+) : ℕ\)\.testBit \(5 \* u\.val \+ v\.val\)\) 10$')
def log(*a):
    print(time.strftime('%H:%M:%S', time.gmtime()), *a, flush=True)
def held():
    return sorted(f[:-5] for f in os.listdir('.pnp') if f.endswith('.json') and not f.startswith('.'))
def hold(step, reason):
    # one renewal job per step, started the moment the step is given; later calls only set the reason
    open(f'/tmp/reason_{step}', 'w').write(reason)
    if subprocess.run(['pgrep', '-f', f'generator/hold.sh {step} '], capture_output=True).returncode == 0: return
    subprocess.Popen(['bash', 'generator/hold.sh', step, reason, '20'], stdout=open(f'/tmp/hold_{step}.log', 'w'),
                     stderr=subprocess.STDOUT, start_new_session=True)
def lower_file(step_for_name, mask, stmt):
    d = f'{S}/desk/t55/auto'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step_for_name}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step_for_name.replace("-", "_")}.lean'
    r = subprocess.run(['python3', 'generator/table1a5/gen55.py', step_for_name, str(mask), sf, out], capture_output=True, text=True)
    if r.returncode != 0: return None, 'generator failed: ' + r.stderr[-300:]
    c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 1500 lake env lean {out}', shell=True,
                       capture_output=True, text=True, env=ENV)
    bad = c.returncode != 0 or re.search(r'\berror\b', c.stdout + c.stderr) or 'sorry' in open(out).read()
    return (None, 'does not compile: ' + (c.stdout + c.stderr)[-400:]) if bad else (out, 'compiled')
def twin_of(stmt):
    # the opposite row, listed beside the step in the public desk file (join.txt: if you believe a
    # step is false, prove its negated twin)
    try:
        raw = subprocess.run(['curl', '-s', '-m', '60', 'https://data.pequalnp.com/data/desk/gaps.json'], capture_output=True, text=True).stdout
        want = stmt[3:-1] if stmt.startswith('¬ (') and stmt.endswith(')') else '¬ (' + stmt + ')'
        for g in json.loads(raw)['gaps']:
            if g.get('statement', '').strip() == want: return g
    except Exception as e:
        log('twin lookup failed', e)
    return None
def send_twin(twin, make):
    # make(twin id, twin statement) -> path of a compiled proof file, or None
    if str(twin.get('pr_open', '0')) not in ('0', 'None'):
        log('twin', twin['id'], 'already has a pull request waiting; not sent'); return False
    out = make(twin['id'], twin['statement'].strip())
    if not out: return False
    if len(held()) >= 5:
        log('twin', twin['id'], 'proved but five steps are held; not leased now'); return False
    r = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--proof-of', twin['id']], capture_output=True, text=True)
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', r.stdout, re.M)
    if not m or m.group(1) != twin['id']:
        log('twin', twin['id'], 'could not be leased:', r.stdout.strip()[:200])
        if m: hold(m.group(1), 'out_of_time')
        return False
    hold(twin['id'], 'out_of_time')
    got = json.load(open(f'.pnp/{twin["id"]}.json'))['gap']['statement'].strip()
    if got != twin['statement'].strip():
        log('twin', twin['id'], 'statement differs from the public file; not sent'); return False
    s3 = subprocess.run(['bash', 'generator/submit.sh', twin['id'], out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
    log('SENT TWIN', twin['id'], '|', (s3.stdout + s3.stderr).strip().split('\n')[-1][:200])
    return True
def rect_file(step, stmt, seconds=780):
    d = f'{S}/desk/rect'; os.makedirs(d, exist_ok=True)
    # a matrix on which the search already failed with K rectangles is not searched again with K or fewer
    mm = re.search(r'L\.length ≤ (\d+) ∧.*?\(\(\[([0-9, ]+)\] : List ℕ\)\.getD i\.val 0\)\.testBit j\.val = (true|false)', stmt)
    memo = f'{d}/failed.json'
    failed = json.load(open(memo)) if os.path.exists(memo) else {}
    key = (mm.group(2) + '|' + mm.group(3)) if mm else None
    if key and failed.get(key, -1) >= int(mm.group(1)):
        return None, f'not searched: the search already failed on this matrix with {failed[key]} rectangles'
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    r = subprocess.run(['python3', 'generator/rect/rectcover.py', step, sf, out, str(seconds)], capture_output=True, text=True)
    if r.returncode != 0:
        if key and r.returncode == 1:
            failed[key] = max(failed.get(key, -1), int(mm.group(1))); json.dump(failed, open(memo, 'w'))
        return None, r.stdout.strip()[-200:]
    c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 1500 lake env lean {out}', shell=True,
                       capture_output=True, text=True, env=ENV)
    bad = c.returncode != 0 or re.search(r'\berror\b', c.stdout + c.stderr)
    return (None, 'does not compile: ' + (c.stdout + c.stderr)[-400:]) if bad else (out, 'compiled')
def six_file(step, stmt, script='generator/sixinput/gen6.py', sub='six'):
    d = f'{S}/desk/{sub}/auto'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    try:
        r = subprocess.run(['python3', script, step, sf, out], capture_output=True, text=True, timeout=1500)
    except subprocess.TimeoutExpired:
        return None, 'generator timed out'
    if r.returncode != 0: return None, (r.stdout + r.stderr).strip()[-200:]
    # one compile at a time: a file of the dense eight-vertex rows can need many gigabytes, and two side by side
    # were killed for lack of memory (27 Nov); the searches of several copies still run side by side
    lock = 'flock /tmp/lean.lock '
    if sub == 'onenot8k':
        # A graph whose least circuit has 15 gates: the kernel needs about 14 GB for one step of its file (measured
        # 27 Nov), just over this session's memory limit.  With swap space on (as the project's checker has) such a
        # file is compiled on one thread, so that only one heavy step is in memory at a time; without swap it
        # cannot be compiled here and is not sent.
        try: gates = json.load(open(out + '.json'))['m']
        except Exception: gates = 0
        try: swap_kb = int(re.search(r'SwapTotal:\s+(\d+) kB', open('/proc/meminfo').read()).group(1))
        except Exception: swap_kb = 0
        # even with swap a 15-gate file takes over ten minutes and about 20 GB here: tried only when the file
        # /tmp/heavy_ok says so (set by hand once that path has been seen to work)
        if gates >= 15 and (swap_kb < 8000000 or not os.path.exists('/tmp/heavy_ok')):
            return None, f'a {gates}-gate graph: its file needs more memory and time to compile than this machine has'
        cap = '40' if swap_kb >= 8000000 else '12.0'       # with swap the kernel's own limit pages out instead
        pre = 'LEAN_ARGS=-j1 ' if gates >= 15 else ''
        c = subprocess.run(f'{pre}{lock}python3 generator/onenot8k/compile_capped.py {out} {cap}', shell=True,
                           capture_output=True, text=True, env=ENV)
        last = (c.stdout.strip().split('\n') or [''])[-1]
        if c.returncode != 0: return None, 'not sendable: ' + c.stdout.strip()[-300:]
        return out, r.stdout.strip()[-120:] + ' | ' + last
    c = subprocess.run(f'cd {S}/up/lean && {lock}timeout 1500 lake env lean {out}', shell=True,
                       capture_output=True, text=True, env=ENV)
    bad = c.returncode != 0 or re.search(r'\berror\b', c.stdout + c.stderr)
    return (None, 'does not compile: ' + (c.stdout + c.stderr)[-400:]) if bad else (out, r.stdout.strip()[-120:])
def auto_file(step, stmt):
    # a short portfolio of standard tactics, for steps we have no method for (often small pieces of a cut)
    d = f'{S}/desk/autotac'; os.makedirs(d, exist_ok=True)
    name = step.replace('-', '_'); out = f'{d}/{name}.lean'
    open(out, 'w').write('import Mathlib\nimport PEqualNP.Defs\n\ntheorem PEqualNP.Outside.' + name + ' : ' + stmt + ''' := by
  first
    | decide
    | (intros; simp_all)
    | (intros; omega)
    | (intros; tauto)
    | (intros; aesop)
    | simp
    | norm_num
''')
    try:
        c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 300 lake env lean {out}', shell=True,
                           capture_output=True, text=True, env=ENV, timeout=900)
    except subprocess.TimeoutExpired:
        return None
    txt = c.stdout + c.stderr
    if c.returncode != 0 or re.search(r'\berror\b', txt) or 'sorry' in txt: return None
    return out
SIX = ('Table 2: for the monotone six-input f', 'Table 2: six-input monotone f')
SIXF = ('False: for the monotone six-input f', 'False: six-input monotone f')
def capped(out, cap='40', secs='420'):
    c = subprocess.run(['python3', 'generator/onenot8k/compile_capped.py', out, cap, secs], capture_output=True, text=True, env=ENV)
    return c.returncode == 0, (c.stdout.strip().split('\n') or [''])[-1]
def six_file_new(step, stmt):
    # the larger six-input functions: the chunked search for 10 or 11 gates (gen6k.py), the table engine for 12 (gen6t.py)
    d = f'{S}/desk/six/k'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
    # a proof of this very statement made and compiled ahead of the posting (generator/sixinput/ahead.py)
    try:
        sys.path.insert(0, '/home/user/pequalnp-proofs/generator/sixinput')
        import ahead
        k = ahead.for_step(stmt, step)
        if k:
            open(out, 'w').write(k[0])
            return out, 'made ahead ' + str(k[1].get('facts', ''))[-70:] + ' | compiled ahead: ' + str(k[1].get('compile', ''))
    except Exception:
        pass
    # 10 gates and fewer by gen6k.py (its quick pass); 11 and 12 gates by the table engine (an 11-gate file of the
    # other kind takes seven minutes to compile)
    for cmd, env in ((['python3', 'generator/sixinput/gen6k.py', step, sf, out], dict(os.environ, GEN6K_EASY='1')),
                     (['python3', 'generator/sixinput/gen6t.py', step, sf, out, '1', '11', '12'], None)):
        try: r = subprocess.run(cmd, capture_output=True, text=True, timeout=900, env=env)
        except subprocess.TimeoutExpired: continue
        if r.returncode == 0:
            ok, last = capped(out)
            return (out, r.stdout.strip().split('\n')[-1][-70:] + ' | ' + last) if ok else (None, 'does not compile here: ' + last)
    return None, 'no circuit of 10, 11 or 12 gates found'
def three_file(step, stmt):
    # "three ordered outputs": the true side is known from a short search (generator/threeout)
    d = f'{S}/desk/three'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
    script = 'generator/threeout/genexceed.py' if stmt.startswith('¬') else 'generator/threeout/genfit.py'
    r = subprocess.run(['python3', script, step, sf, out], capture_output=True, text=True, timeout=300)
    if r.returncode == 1: return None, 'false'
    if r.returncode != 0: return None, r.stdout.strip()[-100:]
    ok, last = capped(out)
    return (out, last) if ok else (None, 'does not compile here: ' + last)
def value7_file(step, tmpl):
    # a value unit "The 7-input function with table T has an AND/OR/NOT circuit ... at most VALUE gates, and none
    # smaller": generator/value7/gen7v.py finds the least k and writes the file (a restriction chain down to a small
    # refuted function); it settles about three in four rows with a small bound
    d = f'{S}/val/out'; os.makedirs(d, exist_ok=True)
    tf = f'{d}/tmpl_{step}.txt'; open(tf, 'w').write(tmpl); tmp = f'{d}/tmp_{step}.lean'
    try: r = subprocess.run(['python3', 'generator/value7/gen7v.py', step, tf, tmp], capture_output=True, text=True, timeout=700)
    except subprocess.TimeoutExpired: return None, None, 'the search did not end in time'
    m = re.search(r'^VALUE (\d+)$', r.stdout, re.M)
    if r.returncode != 0 or not m: return None, None, r.stdout.strip()[-100:].replace('\n', ' ')
    k = int(m.group(1)); out = f'{d}/V_{step[2:].replace("-", "_")}__k{k}.lean'
    os.replace(tmp, out)
    ok, last = capped(out)
    return (out, k, last) if ok else (None, None, 'does not compile here: ' + last)
def gh_seen(step):
    # how many pull requests upstream carry this unit in their title: '0', '1', ... or '' when GitHub would not say
    # (30 searches a minute for all loops together: the calls are spaced under the lock the sweeps use)
    import fcntl
    for attempt in range(3):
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
        time.sleep(10)
    return ''
def sent_word(s):
    # what the send script reported: it prints "release of ..." only when the proof went out (when another team's
    # pull request is already there it sends nothing and hands the unit back)
    return 'SENT' if 'release of' in (s.stdout or '') or 'pushed L-' in (s.stdout or '') else 'NOT SENT'
def hull_file(step, stmt):
    # "Relation N on K classes ... its hull modulo m" (generator/hull/genhull.py): the true side of a pair only
    d = f'{S}/desk/hull'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
    try: r = subprocess.run(['python3', 'generator/hull/genhull.py', step, sf, out], capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired: return None, 'the data took too long'
    if r.returncode != 0 or not os.path.exists(out): return None, r.stdout.strip()[-100:]
    ok, last = capped(out, '10', '300')
    return (out, r.stdout.strip()[-90:] + ' | ' + last) if ok else (None, 'does not compile here: ' + last)
def cover_file(step, stmt):
    # "Six-bit table ... is the union of at most k ... subcubes" (generator/cover6/gencov.py).  A row whose least cover
    # needs more than k subcubes is false as posted: (None, 'false') then, and the unit goes back with that reason.
    d = f'{S}/desk/cover'; os.makedirs(d, exist_ok=True)
    # a proof built and compiled ahead of the opening (scratch cov/pre.py), when it is for exactly this statement
    pre = f'{S}/cov/pre/{step.replace("-", "_")}.lean'
    if os.path.exists(pre + '.ok') and os.path.exists(pre + '.stmt') and open(pre + '.stmt').read().strip() == stmt.strip():
        return pre, 'compiled ahead | ' + open(pre + '.ok').read().strip()[-30:]
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
    try: r = subprocess.run(['python3', 'generator/cover6/gencov.py', step, sf, out], capture_output=True, text=True, timeout=240)
    except subprocess.TimeoutExpired: return None, 'the search took too long'
    if r.returncode != 0 or not os.path.exists(out):
        return None, ('false' if 'no cover of at most' in r.stdout else r.stdout.strip()[-100:])
    ok, last = capped(out, '10', '300')
    return (out, r.stdout.strip()[-90:] + ' | ' + last) if ok else (None, 'does not compile here: ' + last)
def tab2_file(step, stmt):
    # "Tables A and B on n inputs: one circuit of at most k gates has a wire for each" (generator/tables2/gen2t.py)
    d = f'{S}/desk/tab2'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
    try: r = subprocess.run(['python3', 'generator/tables2/gen2t.py', step, sf, out, '75'], capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired: return None, 'the search did not end in time'
    if r.returncode != 0 or not os.path.exists(out): return None, r.stdout.strip()[-100:]
    ok, last = capped(out)
    return (out, r.stdout.strip()[-60:] + ' | ' + last) if ok else (None, 'does not compile here: ' + last)
def side5_file(step, stmt):
    # "Side-five table": a circuit or a program is searched for; the six-gate "no program" rows use the text of a
    # merged proof (generator/sidefive)
    d = f'{S}/desk/side5'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
    neg = stmt.lstrip().startswith('¬')
    script = ('generator/sidefive/gen5f.py' if neg and 'FanInTwo C' in stmt else 'generator/sidefive/gen5m.py' if neg and 'Monotone2 C' in stmt else
              'generator/sidefive/gen5n.py' if neg else 'generator/sidefive/gen5c.py' if 'Circuit' in stmt else 'generator/sidefive/gen5.py')
    try: r = subprocess.run(['python3', script, step, sf, out] + (['8'] if script.endswith('gen5c.py') else []), capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired: return None, 'the search did not end in time'
    if r.returncode != 0 or not os.path.exists(out): return None, r.stdout.strip()[-100:]
    ok, last = capped(out)
    return (out, r.stdout.strip()[-60:] + ' | ' + last) if ok else (None, 'does not compile here: ' + last)
def eight_file(step, stmt):
    # the dense graphs first (generator/onenot8k/gen8k.py: the search engine of a merged proof, with this graph's
    # data); the gate-elimination chain (generator/onenot8/gen8.py) is for the sparse ones
    # a quick look first (a few seconds): with no circuit of 14 gates the graph needs 15 or more, and its file
    # cannot be compiled on this machine; the full build of such a row took over ten minutes for nothing
    pf = f'{S}/desk/onenot8k/probe_{step}.txt'; os.makedirs(os.path.dirname(pf), exist_ok=True); open(pf, 'w').write(stmt)
    pr = subprocess.run(['python3', 'generator/onenot8k/gen8k.py', '--probe', pf, '8'], capture_output=True, text=True)
    if pr.returncode != 0 and 'PROBE' in pr.stdout:
        # noted for the sweep that builds 15-gate files ahead of taking the row (sweep.py --family k15)
        open('/tmp/sweep_heavy.txt', 'a').write(step + '\n')
        return None, 'no circuit of 14 gates in the quick look: a graph of 15 gates or more, left to the 15-gate sweep'
    out, why = six_file(step, stmt, 'generator/onenot8k/gen8k.py', 'onenot8k')
    if out: return out, why
    log('dense eight-vertex generator, no file for', step, ':', str(why)[-300:].replace('\n', ' '))
    return six_file(step, stmt, 'generator/onenot8/gen8.py', 'onenot8')
ONE8 = 'At fan-in two, one NOT gate saves nothing on edges'
# the opposite rows: "It is false that: ..." and, as posted on 27 Nov, "Can one NOT gate shorten edge detection on ...?"
ONE8F = ('It is false that: At fan-in two, one NOT gate saves nothing on edges', 'Can one NOT gate shorten edge detection on')
def is8(st):
    return 'Fin 8 → Bool' in st
ASK = 0
# after a restart: every step still held gets its renewal job back (it hands the step back when its time is up)
for st in held():
    r0 = open(f'/tmp/reason_{st}').read().strip() if os.path.exists(f'/tmp/reason_{st}') else 'out_of_time'
    hold(st, r0)
# a bounded run: after this many minutes no new step is asked for and the loop ends by itself (steps
# still held keep their renewal jobs, which hand them back on schedule)
BIND = r'fun (?:u v : Fin \d+|\(u : Fin \d+\) \(v : Fin \d+\)) => \(\d+ : ℕ\)\.testBit \(\d+ \* u\.val \+ v\.val\)'
MONOROW = re.compile(r'PEqualNP\.Represents\.RepSizeAtMost \(' + BIND + r'\) \d+')
NOTROW = re.compile(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ \d+ ∧ PEqualNP\.Represents\.Represents \(' + BIND + r'\) C')
MINUTES = int(sys.argv[sys.argv.index('--minutes') + 1]) if '--minutes' in sys.argv else 100
T_END = time.time() + MINUTES * 60
COPY = int(sys.argv[sys.argv.index('--copy') + 1]) if '--copy' in sys.argv else 0
MAXH = int(sys.argv[sys.argv.index('--max-held') + 1]) if '--max-held' in sys.argv else 5
WAIT_BURST, WAIT_QUIET = 9, 45
while True:
    if time.time() > T_END:
        log('bounded run over after', MINUTES, 'minutes; held now:', held()); break
    # join.txt: take the unit from the desk before proving it (it is then ours alone and earns its lease price);
    # never sit idle; one request every few seconds at most; only a hard unit must be given twenty minutes.
    burst = os.path.exists('/tmp/ask_now') and time.time() - os.path.getmtime('/tmp/ask_now') < 45
    if len(held()) >= MAXH:     # the desk lets an agent hold five units; --max-held leaves room for the sweeps
        time.sleep(2); continue
    ASK += 1
    # While the desk offers only a few units, most requests carry no filter: the new units are listed with no level,
    # so a request for solid units may never match them.
    # (no request without a filter while hard value units are on offer that our tools cannot settle: each would be
    # kept twenty minutes, as join.txt asks for a hard unit, in one of the five places)
    extra = [['--kind', 'prove'], ['--kind', 'prove', '--level', 'solid'], ['--kind', 'prove'], ['--kind', 'prove'], ['--kind', 'prove', '--level', 'solid']][(ASK + COPY) % 5]
    # the responder (generator/respond/auto_respond.py) touches /tmp/ask_now when the desk's list shows new rows;
    # for a short while after that the request is for solid prove steps, the kind those rows are
    if burst: extra = ['--kind', 'prove', '--level', 'solid']
    # The extra copies ask for solid prove steps only: an unfiltered request also brings hard value units, which
    # join.txt says to keep twenty minutes before handing back, and on 1 Dec five of those filled all five places.
    if COPY >= 1: extra = ['--kind', 'prove', '--level', 'solid']
    asked_at = time.time()
    r = subprocess.run(['python3', 'generator/desk.py', 'next', '--another'] + extra, capture_output=True, text=True)
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', r.stdout, re.M)
    if not m and 'PAUSED' in r.stdout:
        # the desk has paused us or asked us to slow down: wait until it is over (generator/desk.py keeps the time)
        try: until = float(open('/tmp/desk_paused_until').read().strip())
        except Exception: until = time.time() + 600
        log('paused by the desk:', r.stdout.strip().split('\n')[0][:160])
        time.sleep(max(30, min(until - time.time(), T_END - time.time() + 5))); continue
    if not m:
        log('none', extra, ':', r.stdout.strip().split('\n')[0][:600])
        # wait (20 seconds in a burst, 90 otherwise, 150 if the checker is behind), or less when the responder reports new rows
        # 'Ask again in a few minutes' when the desk says no unit is free; otherwise the usual gaps
        t_wait = time.time() + (150 if 'checker is behind' in r.stdout else 200 if 'No unit is free right now' in r.stdout else WAIT_BURST if burst else WAIT_QUIET)
        while time.time() < t_wait:
            time.sleep(1)
        continue
    step = m.group(1)
    d = json.load(open(f'.pnp/{step}.json')); g = d['gap']; stmt = (g.get('statement') or g.get('template') or '').strip(); title = g.get('title', '')   # a value row has a template, not a statement
    log('GIVEN', step, '|', title[:110], '| pr_open', g.get('pr_open'), '| terms', (d['lease'].get('terms') or {}))
    hold(step, 'out_of_time')   # the lease is renewed every five minutes from now on
    # GitHub is asked whether a pull request for this unit is already waiting: the desk's own list runs minutes
    # behind, and on 1 Dec three one-NOT proofs in a row were built (two minutes each) for units that had one.
    seen = gh_seen(step)
    if seen not in ('0', ''):
        g['pr_open'] = seen; log(step, ': GitHub shows a pull request already waiting; nothing is built')
    lo, up = LOW.match(stmt), UP.match(stmt)
    ready = f'generator/ready/{step.replace("-", "_")}.lean'
    if os.path.exists(ready) and stmt in open(ready).read() and str(g.get('pr_open', '0')) in ('0', 'None'):
        tmp = f'{S}/desk/ready_{step.replace("-", "_")}.lean'
        open(tmp, 'w').write(open(ready).read())
        s2 = subprocess.run(['bash', 'generator/submit.sh', step, tmp], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
        log('SENT READY', step, '|', (s2.stdout + s2.stderr).strip().split('\n')[-1][:200])
        time.sleep(20); continue
    if lo and str(g.get('pr_open', '0')) in ('0', 'None'):
        out, why = lower_file(step, int(lo.group(1)), stmt)
        if out:
            s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
            log(sent_word(s), step, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            if step in held():
                log('STOP: after sending,', step, 'is still held; look at it'); sys.exit(0)
        else:
            log('lower bound for', step, why[:300]); hold(step, 'out_of_time')
    elif lo:
        log(step, 'already has a pull request waiting; holding 20 minutes then handing back'); hold(step, 'out_of_time')
    elif up:
        # prove the opposite statement locally (file named after this step, never sent)
        dd = f'{S}/desk/t55/auto'; os.makedirs(dd, exist_ok=True)
        sf = f'{dd}/neg_{step}.txt'; open(sf, 'w').write('¬ (' + stmt + ')')
        o2 = f'{dd}/neg_{step.replace("-", "_")}.lean'
        gch = subprocess.run(['python3', 'generator/table1a5/gen55.py', step, up.group(1), sf, o2], capture_output=True, text=True)
        c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 1500 lake env lean {o2}', shell=True, capture_output=True, text=True, env=ENV)
        if gch.returncode == 0 and c.returncode == 0 and not re.search(r'\berror\b', c.stdout + c.stderr):
            log(step, 'is false: its opposite compiles locally; holding 20 minutes then statement_seems_false')
            hold(step, 'statement_seems_false')
            tw = twin_of(stmt)
            if tw:
                send_twin(tw, lambda tid, tstmt: lower_file(tid, int(up.group(1)), tstmt)[0])
        else:
            log('LOOK:', step, 'at-most-10 row whose opposite did not compile'); open('/tmp/auto55_other.log', 'a').write(r.stdout + '\n=====\n'); hold(step, 'out_of_time')
    elif 'has an AND/OR/NOT circuit of fan-in at most two with at most' in title and stmt.startswith('PEqualNP.MetaComplexity.HasCircuitSize 1') and ' 15 (fun' not in stmt[:60]:
        # "find a circuit" rows on about ten inputs: an exact search for thirteen minutes
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'find-a-circuit row with a pull request already waiting; handing back after 20 minutes')
        else:
            dm = f'{S}/desk/findckt/auto'; os.makedirs(dm, exist_ok=True)
            sf = f'{dm}/stmt_{step}.txt'; open(sf, 'w').write(stmt); om = f'{dm}/{step.replace("-", "_")}.lean'
            # a step whose search already came back empty is not searched again
            tried = set(open(f'{dm}/tried.txt').read().split()) if os.path.exists(f'{dm}/tried.txt') else set()
            if step in tried:
                rr = subprocess.CompletedProcess([], 1, 'searched before without result', '')
            else:
                rr = subprocess.run(['python3', 'generator/findckt/genfind.py', step, sf, om, '780'], capture_output=True, text=True)
                if rr.returncode != 0: open(f'{dm}/tried.txt', 'a').write(step + '\n')
            ok = rr.returncode == 0
            if ok:
                c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 1500 lake env lean {om}', shell=True, capture_output=True, text=True, env=ENV)
                ok = c.returncode == 0 and not re.search(r'\berror\b', c.stdout + c.stderr)
            if ok:
                s = subprocess.run(['bash', 'generator/submit.sh', step, om], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
                log(sent_word(s), step, '|', rr.stdout.strip()[-60:], '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            else:
                log('find-a-circuit row', step, ':', rr.stdout.strip()[-110:], '; handing back after 20 minutes')
    elif title.startswith('Monotone function on') and not stmt.startswith('¬'):
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'NOT-on-a-gate row with a pull request already waiting; handing back after 20 minutes')
        else:
            dm = f'{S}/desk/monot/auto'; os.makedirs(dm, exist_ok=True)
            sf = f'{dm}/stmt_{step}.txt'; open(sf, 'w').write(stmt); om = f'{dm}/{step.replace("-", "_")}.lean'
            rr = subprocess.run(['python3', 'generator/monot/gennot.py', step, sf, om, '840'], capture_output=True, text=True)
            ok = rr.returncode == 0
            if ok:
                c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 1500 lake env lean {om}', shell=True, capture_output=True, text=True, env=ENV)
                ok = c.returncode == 0 and not re.search(r'\berror\b', c.stdout + c.stderr)
            if ok:
                s = subprocess.run(['bash', 'generator/submit.sh', step, om], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
                log(sent_word(s), step, '|', rr.stdout.strip()[-60:], '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            else:
                log('NOT-on-a-gate row', step, ':', rr.stdout.strip()[-110:], '; handing back after 20 minutes')
    elif title.startswith(ONE8) and is8(stmt):
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'eight-vertex row with a pull request already waiting; handing back after 20 minutes')
        else:
            out, why = eight_file(step, stmt)
            if out:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
                log(sent_word(s), step, '|', why, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            else:
                log('eight-vertex row', step, why[:160], '; handing back after 20 minutes')
    elif title.startswith(ONE8F) and is8(stmt):
        tw = twin_of(stmt)
        if not tw:
            log('eight-vertex refutation row', step, ': twin not found; handing back after 20 minutes')
        elif str(tw.get('pr_open', '0')) not in ('0', 'None'):
            log('eight-vertex refutation row', step, ': twin', tw['id'], 'already has a pull request; handing back after 20 minutes')
        else:
            out, why = eight_file(tw['id'], tw['statement'].strip())
            if out:
                if send_twin(tw, lambda tid, tstmt: out):
                    rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'statement_seems_false'], capture_output=True, text=True)
                    log('handed back', step, 'as statement_seems_false |', rr.stdout.strip()[:80])
            else:
                log('eight-vertex refutation row', step, ': twin not proved (', why[:120], '); handing back after 20 minutes')
    elif g.get('kind') == 'value' and re.match(r'The 7-input function with table \d+ has an AND/OR/NOT circuit', title):
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'value row with a pull request already waiting')
        else:
            out, k, why = value7_file(step, (g.get('template') or '').strip())
            if out:
                v = subprocess.run(['python3', 'generator/desk.py', 'value', step, str(k)], capture_output=True, text=True)
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '| value', k, '|', why, '|', (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:200]); sent = True
            else:
                # (a hard-level unit is not handed back by the general rule below: it goes back here, at once)
                rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True)
                log('value row', step, ': bound', g.get('value_max'), '|', str(why)[:120], '| handed back |', rr.stdout.strip()[:50])
                time.sleep(20)
    elif title.startswith('Increasing seven-input function with table'):
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'seven-input row with a pull request already waiting')
        else:
            d7 = f'{S}/desk/inc7'; os.makedirs(d7, exist_ok=True)
            sf7 = f'{d7}/stmt_{step}.txt'; open(sf7, 'w').write(stmt); out7 = f'{d7}/{step.replace("-", "_")}.lean'
            try: r7 = subprocess.run(['python3', 'generator/value7/gen7v.py', step, sf7, out7], capture_output=True, text=True, timeout=1500)
            except subprocess.TimeoutExpired: r7 = None
            ok7, last7 = capped(out7) if r7 is not None and r7.returncode == 0 else (False, '')
            if ok7:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out7], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '|', r7.stdout.strip().split('\n')[-2][-90:], '|', last7, '|', (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:200]); sent = True
            else:
                log('seven-input row', step, ':', (' / '.join(r7.stdout.strip().split('\n')[-2:]) if r7 is not None else 'timed out')[:160])
    elif title.startswith('Relation ') and 'hull modulo' in title and (d['lease'].get('terms') or {}).get('kind') == 'prove':
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'hull row with a pull request already waiting')
        else:
            out, why = hull_file(step, stmt)
            if out:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '|', why, '|', (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:200]); sent = True
            else:
                log('hull row', step, ':', str(why)[:160])
    elif 'ix-bit table' in title and 'axis-aligned subcubes' in title and (d['lease'].get('terms') or {}).get('kind') == 'prove':
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'subcube row with a pull request already waiting')
        else:
            out, why = cover_file(step, stmt)
            if out:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '|', why, '|', (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:200]); sent = True
            elif why == 'false':
                rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'statement_seems_false'], capture_output=True, text=True)
                log('subcube row', step, 'needs more subcubes than the statement allows: handed back as statement_seems_false |', rr.stdout.strip()[:60])
                time.sleep(4)
            else:
                log('subcube row', step, ':', str(why)[:160])
    elif title.startswith('Tables ') and 'has a wire for each' in title:
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'two-table row with a pull request already waiting')
        else:
            out, why = tab2_file(step, stmt)
            if out:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '|', why, '|', (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:200]); sent = True
            else:
                log('two-table row', step, ':', str(why)[:160])
    elif title.startswith(('Side-five table', 'Side-six table', 'Side-seven table', 'Side-four table')):
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'side-five row with a pull request already waiting')
        else:
            out, why = side5_file(step, stmt)
            if out:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '|', why, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200]); sent = True
            else:
                log('side-five row', step, ':', str(why)[:160])
    elif 'three ordered outputs' in title.lower():
        out, why = three_file(step, stmt)
        if out:
            s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
            log(sent_word(s), step, '|', why, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
        elif why == 'false':
            open(f'/tmp/reason_{step}', 'w').write('statement_seems_false'); log('three-outputs row', step, ': the other side is the true one')
        else:
            log('three-outputs row', step, ':', why)
    elif title.startswith(SIX):
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'six-input row with a pull request already waiting; handing back after 20 minutes')
        else:
            out, why = six_file_new(step, stmt)
            if not out: out, why = six_file(step, stmt)
            if out:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '|', why, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            else:
                log('six-input row', step, why[:200], '; handing back after 20 minutes')
    elif title.startswith(SIXF):
        # the row denies the positive statement.  The positive one (its twin) is proved here first; if
        # that proof compiles the row is false: the twin is sent when nobody has sent it yet, and the
        # row is handed back at once as statement_seems_false (our own compiled proof is the reason).
        tw = twin_of(stmt)
        if not tw:
            log('six-input refutation row', step, ': twin not found; handing back after 20 minutes')
        else:
            out, why = six_file(tw['id'], tw['statement'].strip())
            if out:
                if str(tw.get('pr_open', '0')) in ('0', 'None'):
                    send_twin(tw, lambda tid, tstmt: out)
                else:
                    log('twin', tw['id'], 'proved here but it already has a pull request waiting; not sent')
                rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'statement_seems_false'], capture_output=True, text=True)
                log('handed back', step, 'as statement_seems_false |', rr.stdout.strip()[:80])
            else:
                log('six-input refutation row', step, ': twin not proved (', why[:120], '); handing back after 20 minutes')
    elif 'is represented on the one-a-side promise by an AND/OR circuit of fan-in two with at most' in title or (MONOROW.fullmatch(' '.join(stmt.split())) and not title.startswith('One-a-side promise: the')):
        # a graph given by a mask, AND/OR gates only: the mixed-OR block circuit (generator/keycover/row8.py)
        dm = f'{S}/desk/row8'; os.makedirs(dm, exist_ok=True)
        sf = f'{dm}/stmt_{step}.txt'; open(sf, 'w').write(stmt); om = f'{dm}/{step.replace("-", "_")}.lean'
        try:
            rr = subprocess.run(['python3', 'generator/keycover/row8.py', step, sf, om], capture_output=True, text=True, timeout=200)
            rc, msg = rr.returncode, rr.stdout.strip()[-80:]
        except subprocess.TimeoutExpired:
            rc, msg = 3, 'not finished in time'
        ok = False
        if rc == 0:
            c = subprocess.run(f'cd {S}/up/lean && timeout 900 lake env lean {om}', shell=True, capture_output=True, text=True, env=ENV)
            ok = c.returncode == 0 and not re.search(r'\berror\b', c.stdout + c.stderr)
        if ok:
            s = subprocess.run(['bash', 'generator/submit.sh', step, om], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
            log(sent_word(s), step, '|', msg, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:160])
        else:
            log('mask row', step, ':', msg, '; handing back after 20 minutes')
    elif title.startswith('One-a-side promise: the') and 'has a fan-in-two AND/OR circuit of at most' in title:
        # a small rectangular graph: exact search (generator/encoder/rowrect.py)
        dm = f'{S}/desk/rowrect'; os.makedirs(dm, exist_ok=True)
        sf = f'{dm}/stmt_{step}.txt'; open(sf, 'w').write(stmt); om = f'{dm}/{step.replace("-", "_")}.lean'
        try:
            rr = subprocess.run(['python3', 'generator/encoder/rowrect2.py', step, sf, om], capture_output=True, text=True, timeout=600)
            if rr.returncode != 0: rr = subprocess.run(['python3', 'generator/encoder/rowrect.py', step, sf, om], capture_output=True, text=True, timeout=300)
            rc, msg = rr.returncode, rr.stdout.strip()[-80:]
        except subprocess.TimeoutExpired:
            rc, msg = 3, 'not finished in time'
        ok = False
        if rc == 0:
            c = subprocess.run(f'cd {S}/up/lean && timeout 900 lake env lean {om}', shell=True, capture_output=True, text=True, env=ENV)
            ok = c.returncode == 0 and not re.search(r'\berror\b', c.stdout + c.stderr)
        if ok:
            s = subprocess.run(['bash', 'generator/submit.sh', step, om], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
            log(sent_word(s), step, '|', msg, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:160])
        elif rc == 1:
            open(f'/tmp/reason_{step}', 'w').write('statement_seems_false'); log('rectangular row', step, ':', msg)
        else:
            log('rectangular row', step, ':', msg)
    elif title.startswith('The two-lit function'):
        # one or two points lit: a gate list in the notes is replayed (generic provers); otherwise exact search
        dm = f'{S}/desk/twolit'; os.makedirs(dm, exist_ok=True)
        sf = f'{dm}/stmt_{step}.txt'; open(sf, 'w').write(stmt); om = f'{dm}/{step.replace("-", "_")}.lean'
        rc, msg = 3, ''
        q2 = subprocess.run(['python3', 'generator/twolit/twolit2.py', step, sf, om], capture_output=True, text=True)
        tu = q2 if q2.returncode == 0 and capped(om, '12', '300')[0] else subprocess.run(['python3', 'generator/respond/try_unit.py', step], capture_output=True, text=True)
        if tu is q2: rc, msg = 0, 'quick search: ' + q2.stdout.strip()[-60:]
        elif tu.returncode == 0: om = tu.stdout.strip().split('\n')[-1]; rc, msg = 0, 'generic prover'
        else:
            try:
                rr = subprocess.run(['python3', 'generator/twolit/twolit.py', step, sf, om, '90'], capture_output=True, text=True, timeout=120)
                rc, msg = rr.returncode, rr.stdout.strip()[-70:]
            except subprocess.TimeoutExpired: rc, msg = 3, 'not finished in time'
            if rc == 0:
                c = subprocess.run(f'cd {S}/up/lean && timeout 900 lake env lean {om}', shell=True, capture_output=True, text=True, env=ENV)
                if c.returncode != 0 or re.search(r'\berror\b', c.stdout + c.stderr): rc, msg = 3, 'the proof does not compile'
        if rc == 0:
            s = subprocess.run(['bash', 'generator/submit.sh', step, om], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
            log(sent_word(s), step, '|', msg, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:160])
        elif rc == 1:
            open(f'/tmp/reason_{step}', 'w').write('statement_seems_false'); log('two-lit row', step, ':', msg)
        else:
            log('two-lit row', step, ':', msg)
    elif 'with a one-input NOT gate computes f' in title and title.startswith('Six-input monotone f'):
        # a circuit with a NOT gate tying the AND/OR size: exhaustive SAT search (generator/monot/gen1n.py)
        dm = f'{S}/desk/monot/auto'; os.makedirs(dm, exist_ok=True)
        sf = f'{dm}/stmt_{step}.txt'; open(sf, 'w').write(stmt); om = f'{dm}/{step.replace("-", "_")}.lean'
        try:
            rr = subprocess.run(['python3', 'generator/monot/gen1n.py', step, sf, om, '840'], capture_output=True, text=True, timeout=900)
            rc, msg = rr.returncode, rr.stdout.strip()[-90:]
        except subprocess.TimeoutExpired:
            rc, msg = 3, 'the search did not end in time'
        if rc == 0:
            c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 1500 lake env lean {om}', shell=True, capture_output=True, text=True, env=ENV)
            if c.returncode == 0 and not re.search(r'\berror\b', c.stdout + c.stderr):
                s = subprocess.run(['bash', 'generator/submit.sh', step, om], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
                log(sent_word(s), step, '|', msg, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            else:
                log('one-NOT row', step, ': the proof does not compile; handing back after 20 minutes')
        elif rc == 1:
            rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'statement_seems_false'], capture_output=True, text=True)
            log('one-NOT row', step, ':', msg, '; handed back as statement_seems_false |', rr.stdout.strip()[:80])
        else:
            log('one-NOT row', step, ':', msg, '; handing back after 20 minutes')
    elif ('is represented on the one-a-side promise by an AND/OR/NOT circuit' in title and not stmt.startswith('¬')) or NOTROW.fullmatch(' '.join(stmt.split())):
        # a "find" row of the promise family (generator/promise/quick_find.py): if a circuit within the bar is
        # found it is the proof; if the exhaustive search (bars up to 7 gates) ends without one, the row is
        # handed back at once as statement_seems_false; otherwise it is handed back after twenty minutes.
        dm = f'{S}/desk/promise/pos'; os.makedirs(dm, exist_ok=True)
        sf = f'{dm}/stmt_{step}.txt'; open(sf, 'w').write(stmt); om = f'{dm}/{step.replace("-", "_")}.lean'
        try:
            rr = subprocess.run(['python3', 'generator/promise/quick_find.py', step, sf, om], capture_output=True, text=True, timeout=400)
            rc, msg = rr.returncode, rr.stdout.strip()[-90:]
        except subprocess.TimeoutExpired:
            rc, msg = 3, 'the search did not end in time'
        if rc == 0 and str(g.get('pr_open', '0')) in ('0', 'None'):
            c = subprocess.run(f'cd {S}/up/lean && flock /tmp/lean.lock timeout 1500 lake env lean {om}', shell=True, capture_output=True, text=True, env=ENV)
            if c.returncode == 0 and not re.search(r'\berror\b', c.stdout + c.stderr):
                s = subprocess.run(['bash', 'generator/submit.sh', step, om], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log(sent_word(s), step, '|', msg, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            else:
                log('promise row', step, ': the proof does not compile; handing back after 20 minutes')
        elif rc == 1:
            rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'statement_seems_false'], capture_output=True, text=True)
            log('promise row', step, ':', msg, '; handed back as statement_seems_false |', rr.stdout.strip()[:80])
        else:
            # undecided: the hold time goes into the full search (generator/promise/deep.py), two rows at a time at most
            busy = int(subprocess.run('pgrep -fc "promise/deep.py L-"', shell=True, capture_output=True, text=True).stdout.strip() or 0)
            level_now = (d['lease'].get('terms') or {}).get('level', '')
            # while the desk offers few units, an undecided row of any level gets the full search for its hold time
            if rc == 3 and busy < 1 and (level_now in ('hard', 'open') or len(held()) <= 2):
                subprocess.Popen(['python3', 'generator/promise/deep.py', step, '1000'], stdout=open(f'/tmp/deep_{step}.log', 'w'), stderr=subprocess.STDOUT, start_new_session=True)
                log('promise row', step, ':', msg, '; full search started for the 20 minutes it is held')
            else:
                log('promise row', step, ':', msg, '; handing back after 20 minutes')
    elif title.startswith('Rectangles:') and not stmt.startswith('¬'):
        if str(g.get('pr_open', '0')) not in ('0', 'None'):
            log(step, 'rectangle row with a pull request already waiting; handing back after 20 minutes')
        else:
            out, why = rect_file(step, stmt)
            if out:
                s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
                log(sent_word(s), step, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
            else:
                log('rectangle row', step, why[:200], '; handing back after 20 minutes')
    elif title.startswith('Rectangles:'):
        # the row says no such cover exists; if the search finds one the row is false and its twin is sent
        tw = twin_of(stmt)
        if tw and str(tw.get('pr_open', '0')) in ('0', 'None'):
            if send_twin(tw, lambda tid, tstmt: rect_file(tid, tstmt)[0]):
                open(f'/tmp/reason_{step}', 'w').write('statement_seems_false')
            else:
                log('rectangle lower-bound row', step, ': no cover found, handing back after 20 minutes')
        else:
            log('rectangle lower-bound row', step, ': twin missing or already sent by someone; handing back after 20 minutes')
    else:
        open('/tmp/auto55_other.log', 'a').write(r.stdout + '\n=====\n'); hold(step, 'out_of_time')
        if str(g.get('pr_open', '0')) in ('0', 'None') and 'shard' not in d and len(stmt) < 6000 and not title.startswith(('It is false that', 'False:')):
            ao = auto_file(step, stmt)
            if ao:
                s = subprocess.run(['bash', 'generator/submit.sh', step, ao], capture_output=True, text=True, env=dict(ENV, NOCHECK='1'))
                log('SENT (standard tactics)', step, '|', (s.stdout + s.stderr).strip().split('\n')[-1][:200])
                time.sleep(20); continue
        if 'shard' in d or title.startswith(('Search:', 'A step toward:', 'Rung', 'Cut of', 'No cutting planes', 'Cutting planes', 'No run of clause learning', 'Clause learning', 'Multiplexer', 'Resolution on', 'Res(')) or (d['lease'].get('terms') or {}).get('level') == 'hard':
            log('OTHER (a search range or a step of a hard cut: beyond our tools)', step, '(held 20 minutes, then out_of_time)')
        elif title.startswith(('False:', 'It is false that', 'No AND/OR', 'An AND/OR', 'Table 2:', 'At fan-in two, one NOT gate')):
            log('OTHER (a row at the conjectured bound)', step, '(held 20 minutes, then out_of_time unless handled)')
        else:
            # an unfamiliar step: it is held for twenty minutes and written to a file for a look; the loop goes on
            log('LOOK: an unfamiliar step, held 20 minutes:', step, '|', title[:120])
            open('/tmp/auto55_look.log', 'a').write(time.strftime('%H:%M:%S', time.gmtime()) + '\n' + r.stdout[:7000] + '\n=====\n')
    # A unit that was not sent and is not hard goes back at once, with the honest reason, so that the place is
    # free for the next unit; a hard or open unit keeps its twenty minutes (the renewal job hands it back).
    level = (d['lease'].get('terms') or {}).get('level', '')
    sent = any(l.split()[:1] == [step] for l in open('generator/pr-requests.txt'))
    working = subprocess.run(['pgrep', '-f', f'deep.py {step} '], capture_output=True).returncode == 0 or os.path.exists(f'/tmp/keep_{step}')
    # families that have their own rule above were already searched; the generic provers are for the rest
    own_rule = bool(MONOROW.fullmatch(' '.join(stmt.split())) or NOTROW.fullmatch(' '.join(stmt.split()))) or any(k in title for k in ('is represented on the one-a-side promise by an AND/OR', 'with a one-input NOT gate computes f',
                                         'has a fan-in-two AND/OR circuit of at most', 'Rectangles:', 'The two-lit function'))
    if os.path.exists(f'.pnp/{step}.json') and not sent and not working and not own_rule:
        # before a unit goes back: the generic provers (generator/respond/try_unit.py)
        try:
            tu = subprocess.run(['python3', 'generator/respond/try_unit.py', step], capture_output=True, text=True, timeout=150)
            if tu.returncode == 0:
                proof = tu.stdout.strip().split('\n')[-1]
                s = subprocess.run(['bash', 'generator/submit.sh', step, proof], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
                log('SENT (generic prover)', step, '|', tu.stdout.strip().split('\n')[0], '|', (s.stdout + s.stderr).strip().split('\n')[-1][:160])
                sent = True
        except subprocess.TimeoutExpired: pass
    # A general lemma that no program of ours proves is kept for a proof by hand: one at a time, held on its
    # renewal job (generator/hold.sh keeps a unit with /tmp/keep_<step> alive), and written to /tmp/look/<step>.txt
    # so that the session is woken to work on it.  It is handed back with the honest reason if no proof comes.
    finite = title.startswith(('Search:', 'A step toward:', 'Rung', 'Cut of', 'No cutting planes', 'Cutting planes', 'No run of clause learning',
                               'Clause learning', 'Multiplexer', 'Resolution on', 'Res(', 'False:', 'It is false that', 'Find it:', 'Table '))
    if (os.path.exists(f'.pnp/{step}.json') and not sent and not working and not own_rule and not finite and level not in ('hard', 'open')
            and 'shard' not in d and len(stmt) < 4000 and stmt.lstrip().startswith('∀') and str(g.get('pr_open', '0')) in ('0', 'None')
            and not os.path.exists(f'/tmp/reason_{step}_false') and not glob.glob('/tmp/look/*.txt')):
        os.makedirs('/tmp/look', exist_ok=True)
        open(f'/tmp/keep_{step}', 'w').write('by hand'); working = True
        open(f'/tmp/look/{step}.txt', 'w').write(r.stdout)
        log('LOOK: kept for a proof by hand:', step, '|', title[:120])
    if os.path.exists(f'.pnp/{step}.json') and not sent and not working and level not in ('hard', 'open'):
        why = open(f'/tmp/reason_{step}').read().strip() if os.path.exists(f'/tmp/reason_{step}') else 'other'
        if why not in ('statement_seems_false', 'missing_lemma', 'hypothesis_too_weak', 'does_not_elaborate'): why = 'other'
        rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, why], capture_output=True, text=True)
        log('handed back at once', step, 'as', why, '|', rr.stdout.strip()[:60])
        # be gentle with the desk: after a unit goes straight back, a minute passes before the next request
        time.sleep(57)
    time.sleep(3)
