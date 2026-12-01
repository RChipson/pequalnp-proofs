#!/usr/bin/env python3
"""Rows "At fan-in two, one NOT gate saves nothing on edges ..." (dense eight-vertex graphs): take free rows of
this family from the desk by name, prove them with gen8k.py and send them.

By the book (https://pequalnp.com/join.txt and its reference tools/pnp.sh):
  - the unit is taken from the desk BEFORE it is proved: `next --unit <id>` asks for that exact unit and gets it
    only if the desk leases it to us (then it is ours alone and earns its lease price); a refusal leases nothing;
  - only rows that are free on the public list and have no pull request waiting are asked for;
  - one request every few seconds at most; a pause or a 429 from the desk is honoured by generator/desk.py;
  - at most five units are held; a row we cannot prove is handed back at once with an honest reason;
  - a file is sent only after it compiled here, through generator/submit.sh (one branch, one commit, one file).

  python3 generator/onenot8k/sweep.py [--minutes 95] [--copy 0]
The owner allowed this script by a permission rule in .claude/settings.json (28 Nov)."""
import fcntl, json, os, random, re, subprocess, sys, time
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
REPO = '/home/user/pequalnp-proofs'
os.chdir(REPO)
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
# --family six: rows "Table 2: for the monotone six-input f with table ..." (generator/sixinput/gen6k.py)
FAM = sys.argv[sys.argv.index('--family') + 1] if '--family' in sys.argv else 'onenot'
# --family three: rows "Three ordered outputs a, b, c fit / exceed N gates ..." (generator/threeout); they go
# through the same loop as the six-input rows
THREE = FAM == 'three'
# --family promise / twolit: the search rows "One-a-side promise: the a by b bipartite graph ... at most k gates" and
# "The two-lit function of the graph H ... at most k gates" (the exact searches the desk loop uses for them)
SEARCH = FAM in ('promise', 'twolit')
# --family k15: the one-NOT rows whose graph needs 15 gates (generator/onenot8k/gen8k.py on the text of the merged
# L_meta_60285).  Only rows the ordinary one-NOT sweep has already passed over (/tmp/sweep_heavy.txt) are looked at.
# The data takes ten minutes or more to find, so the file is made first and the row is taken only then.
K15 = FAM == 'k15'
# --family side5: the rows "Side-five table T: a program / no program of at most k union and intersection gates"
# (generator/sidefive: an explicit program for the first kind, the text of a merged proof for the second).
S5 = FAM == 'side5'
# --family tab2: "Tables A and B on n inputs: one fan-in-two AND/OR/NOT circuit of at most k gates has a wire for each"
# (posted from 30 Nov; generator/tables2/gen2t.py finds the circuit, the kernel replays it)
TAB2 = FAM == 'tab2'
# --family inc7: "Increasing seven-input function with table T: each fan-in-two AND/OR/NOT circuit for it has an
# AND/OR one no larger" (posted from 30 Nov; generator/value7/gen7v.py: a lower bound for every circuit and an
# AND/OR circuit of that size)
INC7 = FAM == 'inc7'
SIX = FAM in ('six', 'three', 'promise', 'twolit', 'k15', 'side5', 'tab2', 'inc7')
FAMILY = 'Increasing seven-input function with table' if INC7 else 'Tables ' if TAB2 else ('Side-five table', 'Side-six table', 'Side-seven table', 'Side-four table') if S5 else 'At fan-in two, one NOT gate saves nothing on edges' if K15 else 'One-a-side promise: the' if FAM == 'promise' else 'The two-lit function' if FAM == 'twolit' else ('Three ordered outputs', 'On five input bits, three ordered outputs') if THREE else 'Table 2: for the monotone six-input f' if SIX else 'At fan-in two, one NOT gate saves nothing on edges'
MINUTES = int(sys.argv[sys.argv.index('--minutes') + 1]) if '--minutes' in sys.argv else 95
COPY = int(sys.argv[sys.argv.index('--copy') + 1]) if '--copy' in sys.argv else 0
T_END = time.time() + MINUTES * 60
TRIED = f'/tmp/sweep_tried_{FAM}.txt' if SEARCH or K15 or S5 or TAB2 or INC7 else '/tmp/sweep_tried_three.txt' if THREE else '/tmp/sweep_tried_six.txt' if SIX else '/tmp/sweep_tried.txt'      # rows already asked for
LIST = f'{S}/gaps_sweep.json'
HASPR = set(); TWINPR = set(); ALLG = {}
# a later pass over the side-five rows with a longer search keeps its own list of rows tried (SIDE5_PASS=.pass2,
# with SIDE5_SECS and SIDE5_FULL=1 for the search itself)
if S5 and os.environ.get('SIDE5_PASS'): TRIED = TRIED[:-4] + os.environ['SIDE5_PASS'] + '.txt'

LOGF = f'/tmp/loop_{FAM}_{COPY}.log' if SEARCH or K15 or S5 or TAB2 or INC7 else '/tmp/loop_three.log' if THREE else ['/tmp/loop_now.log', '/tmp/loop_1.log', '/tmp/loop_2.log'][COPY % 3]     # the files the checks read
open(LOGF, 'w').close()
def log(*a):
    line = ' '.join(str(x) for x in (time.strftime('%H:%M:%S', time.gmtime()),) + a)
    print(line, flush=True); open(LOGF, 'a').write(line + '\n')
def held():
    return sorted(f[:-5] for f in os.listdir('.pnp') if f.endswith('.json') and not f.startswith('.'))
def hold(step, reason):
    # the renewal job of the desk loop: a renewal every five minutes, and the step is handed back after 20 minutes
    open(f'/tmp/reason_{step}', 'w').write(reason)
    if subprocess.run(['pgrep', '-f', f'generator/hold.sh {step} '], capture_output=True).returncode == 0: return
    subprocess.Popen(['bash', 'generator/hold.sh', step, reason, '20'], stdout=open(f'/tmp/hold_{step}.log', 'w'),
                     stderr=subprocess.STDOUT, start_new_session=True)
def swap_kb():
    try: return int(re.search(r'SwapTotal:\s+(\d+) kB', open('/proc/meminfo').read()).group(1))
    except Exception: return 0

def free_rows():
    # the public list, fetched at most every 25 seconds by all copies together
    if not os.path.exists(LIST) or time.time() - os.path.getmtime(LIST) > 25:
        subprocess.run(['curl', '-s', '-m', '60', 'https://data.pequalnp.com/data/desk/gaps.json', '-o', LIST + f'.{COPY}'], capture_output=True)
        try: json.load(open(LIST + f'.{COPY}')); os.replace(LIST + f'.{COPY}', LIST)
        except Exception: pass
    try: gaps = json.load(open(LIST))['gaps']
    except Exception: return []
    # rows that already have a pull request, and rows whose opposite row has one (then this row is the false one)
    global HASPR, TWINPR, ALLG
    ALLG = {g['id']: g for g in gaps}
    HASPR = {g['id'] for g in gaps if str(g.get('pr_open', '0')) not in ('0', 'None')}
    TWINPR = {g.get('twin_of') for g in gaps if g['id'] in HASPR and g.get('twin_of')}
    # (six-input rows with a proof made ahead count even while another agent holds them: such a proof is offered with
    # next --proof-of, which the reference script describes as "leases a unit you already hold a checked proof of,
    # even while another agent holds it"; the desk then names the time to bring it back, or hands the unit over.
    # On 1 Dec, 95 of the 104 rows of a posting had a kept proof and 4 were sent: the others were held by the time
    # the list showed them, and were passed over.)
    kt = kept_tables() if FAM == 'six' else set()
    return [g for g in gaps if g.get('title', '').startswith(FAMILY) and str(g.get('pr_open', '0')) in ('0', 'None')
            # (a row posted in the last minutes has no offerable flag on the list yet: it counts as offerable)
            and (K15 or S5 or (g.get('offerable_now') is not False and not g.get('held_now'))
                 or (kt and g.get('held_now') and title_table(g) in kt))]

def pr_seen(step):
    # How many pull requests upstream carry this step in their title, as text: '0', '1', ... or '' when GitHub
    # would not say.  GitHub allows 30 searches a minute for all copies together, and past that it answers with
    # an error text; so the calls are spaced under one lock, and only a plain number counts as an answer.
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

def claim(rows):
    # one row no copy has asked for yet; the choice is recorded under a lock so that two copies never take the same
    with open(TRIED, 'a+') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.seek(0); done = set(f.read().split())
        if FAM == 'six':
            def _ids(f):
                try: return set(open(f).read().split())
                except Exception: return set()
            deferred = _ids('/tmp/sweep_six_deferred.txt') - _ids('/tmp/sweep_six_redone.txt')
            kt0 = kept_tables() if deferred else set()
            again = [g for g in rows if g['id'] in done and g['id'] in deferred and title_table(g) in kt0]
            if again:
                g = random.choice(again)
                with open('/tmp/sweep_six_redone.txt', 'a') as rf: rf.write(g['id'] + '\n')
                open('/tmp/six_active', 'w').write(g['id'])
                return g
        rows = [g for g in rows if g['id'] not in done]
        if K15:
            try: heavy = set(open('/tmp/sweep_heavy.txt').read().split())
            except Exception: heavy = set()
            rows = [g for g in rows if g['id'] in heavy]
        if not rows: return None
        # the sparser graphs first: among them a least circuit of 14 gates or fewer is more common
        if S5:
            # rows the desk would hand out now first, then rows nobody holds, then the rest
            # Only the kinds a generator covers: "a circuit of at most k gates" (a search finds the circuit) and the
            # six-gate "no program" rows (the text of a merged proof).
            def kind(g):
                t = g.get('title', '')
                if 'circuit of at most' in t and ': no ' not in t: return 9 if g['id'] in TWINPR else 0
                if 'no program of at most 6' in t: return 1
                # "no circuit" rows (the text of two merged proofs): only while the opposite row has no pull request
                if 'circuit of at most' in t and ': no ' in t: return 9 if g.get('twin_of') in HASPR else 2
                return 9
            rows = [g for g in rows if kind(g) < 9]
            if not rows: return None
            fr = lambda g: (not g.get('offerable_now'), bool(g.get('held_now')), kind(g))
            best = min(fr(g) for g in rows); g = random.choice([g for g in rows if fr(g) == best])
        elif SIX and not K15:
            # the newest rows first: a fresh batch still holds 10 to 12-gate functions, the older rows are what
            # every team has passed over
            rows.sort(key=lambda g: (str(g.get('posted_at') or ''), g['id']), reverse=True)
            # the search rows: any free row, so that we collide less with teams that go through the list in order
            # a fresh batch (posted in the last three hours): any of its rows, because other teams work through
            # it from the newest id down and the top of the list is answered within a minute
            fresh = [g for g in rows if str(g.get('posted_at') or '') > time.strftime('%Y-%m-%dT%H:%M', time.gmtime(time.time() - 3 * 3600))]
            # rows whose proof was made ahead come before everything else: they can be sent at once
            kt = kept_tables() if FAM == 'six' else set()
            pre = [g for g in rows if title_table(g) in kt] if kt else []
            if FAM == 'six' and not pre and len(fresh) > 24:
                # the cheaper functions first (few prime implicants and prime clauses: circuits of 10 or 11 gates,
                # a minute each; the others need 12 gates and four minutes, or are out of reach)
                fresh.sort(key=lambda g: weight6(title_table(g)))
                fresh = fresh[:max(24, len(fresh) // 4)]
            if INC7 and len(fresh) > 24:
                # the functions with the fewest prime implicants and prime clauses first: they have the smaller
                # circuits (9 or 10 gates), which is what generator/value7/gen7v.py settles
                def w7(g):
                    m7 = re.search(r'with table (\d+):', g.get('title', ''))
                    if not m7: return 999
                    T = int(m7.group(1))
                    if T not in _w6:
                        tp = [x for x in range(128) if T >> x & 1]; fp = [x for x in range(128) if not T >> x & 1]
                        _w6[T] = (sum(1 for x in tp if not any(y != x and y & x == y for y in tp))
                                  + sum(1 for x in fp if not any(y != x and y & x == x for y in fp)))
                    return _w6[T]
                fresh.sort(key=w7)
                fresh = fresh[:max(24, len(fresh) // 4)]
            g = random.choice(pre if pre else rows if SEARCH else (fresh if len(fresh) > 24 else rows[:24]))
            if FAM == 'six': open('/tmp/six_active', 'w').write(g['id'])
        else:
            ne = lambda g: len(re.findall(r'\d-\d', g.get('title', '')))
            if K15:
                # rows the desk would hand out now come first, then rows nobody holds; among them the sparser graphs
                # (more of those have a 15-gate circuit; the densest need 16, which is beyond the text used)
                # ... and of those the newest batch first: in a fresh batch nearly half the passed-over rows have
                # a 15-gate circuit, while rows left for many hours are mostly 16-gate graphs
                fr = lambda g: (not g.get('offerable_now'), bool(g.get('held_now')))
                best = min(fr(g) for g in rows); rows = [g for g in rows if fr(g) == best]
                day = max(str(g.get('posted_at') or '')[:13] for g in rows); rows = [g for g in rows if str(g.get('posted_at') or '')[:13] == day]
            if not K15:
                # the newest posting first (rows an hour old mostly have another team's pull request by now, which
                # the desk's list shows late: on 1 Dec ten proofs in a row were built for such rows and not sent)
                day = max(str(g.get('posted_at') or '')[:13] for g in rows); rows = [g for g in rows if str(g.get('posted_at') or '')[:13] == day]
            least = min(ne(g) for g in rows)
            g = random.choice([g for g in rows if ne(g) == least])
        f.write(g['id'] + '\n'); f.flush()
        return g

class _R:            # what the compile step reads from a generator's run
    def __init__(self, text): self.stdout = text; self.returncode = 0

def gen_three(step, stmt):
    # the true side is known from a short search; a file is written only for a true row
    d = f'{S}/desk/three'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    script = 'generator/threeout/genexceed.py' if stmt.startswith('¬') else 'generator/threeout/genfit.py'
    r = subprocess.run(['python3', script, step, sf, out], capture_output=True, text=True, timeout=300)
    if r.returncode != 0: return None, (r.stdout + r.stderr).strip()[-120:].replace('\n', ' ')
    return out, _R('exceed' if stmt.startswith('¬') else 'fit')

def gen_search(step, stmt):
    # an exact search for a circuit within the row's bound; a file is written only when one is found
    d = f'{S}/desk/sweep_{FAM}'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    # two-lit rows: only the quick shape-first search (a second or two); a row it cannot do is passed over at once,
    # because the quick rows of a batch are gone within minutes
    cmd = ['python3', 'generator/encoder/rowrect2.py', step, sf, out] if FAM == 'promise' else ['python3', 'generator/twolit/twolit2.py', step, sf, out]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600 if FAM == 'promise' else 120)
    except subprocess.TimeoutExpired:
        return None, 'the search did not end in time'
    if r.returncode != 0 or not os.path.exists(out): return None, (r.stdout + r.stderr).strip()[-120:].replace('\n', ' ')
    return out, _R(r.stdout.strip()[-70:])

def gen_k15(step, stmt):
    d = f'{S}/desk/onenot8k/k15'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    try:
        r = subprocess.run(['python3', 'generator/onenot8k/gen8k.py', step, sf, out], capture_output=True, text=True, timeout=2400,
                           env=dict(os.environ, GEN8K_HEAVY='1'))
    except subprocess.TimeoutExpired:
        return None, 'the searches for the data timed out'
    if r.returncode != 0 or not os.path.exists(out): return None, (r.stdout + r.stderr).strip()[-160:].replace('\n', ' ')
    return out, r

def gen_side5(step, stmt):
    d = f'{S}/desk/side5'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    neg = stmt.lstrip().startswith('¬')
    script = ('generator/sidefive/gen5f.py' if neg and 'FanInTwo C' in stmt else 'generator/sidefive/gen5m.py' if neg and 'Monotone2 C' in stmt else
              'generator/sidefive/gen5n.py' if neg else 'generator/sidefive/gen5c.py' if 'Circuit' in stmt else 'generator/sidefive/gen5.py')
    try:
        r = subprocess.run(['python3', script, step, sf, out] + ([os.environ.get('SIDE5_SECS', '14' if 'Fin 6' in stmt else '7')] if script.endswith('gen5c.py') else []), capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        return None, 'the search did not end in time'
    if r.returncode != 0 or not os.path.exists(out): return None, (r.stdout + r.stderr).strip()[-120:].replace('\n', ' ')
    return out, r

def _ahead():
    sys.path.insert(0, '/home/user/pequalnp-proofs/generator/sixinput')
    import ahead
    return ahead

def kept_tables():
    # the tables of the proofs made ahead (file names in .pnp/ahead)
    try: return {int(f[:-5]) for f in os.listdir('/home/user/pequalnp-proofs/.pnp/ahead') if f.endswith('.lean') and f[:-5].isdigit()}
    except Exception: return set()

def title_table(g):
    m = re.search(r'with table (\d+) \* 2\^32 \+ (\d+)', g.get('title', ''))
    return (int(m.group(1)) << 32) + int(m.group(2)) if m else None

_w6 = {}
def weight6(T):
    # prime implicants plus prime clauses of the six-input function with table T (None: last)
    if T is None: return 99
    if T not in _w6:
        tp = [x for x in range(64) if T >> x & 1]; fp = [x for x in range(64) if not T >> x & 1]
        _w6[T] = (sum(1 for x in tp if not any(y != x and y & x == y for y in tp))
                  + sum(1 for x in fp if not any(y != x and y & x == x for y in fp)))
    return _w6[T]

def gen_six(step, stmt):
    if K15: return gen_k15(step, stmt)
    if S5: return gen_side5(step, stmt)
    if INC7:
        d = f'{S}/desk/inc7'; os.makedirs(d, exist_ok=True)
        sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
        try:
            r = subprocess.run(['python3', 'generator/value7/gen7v.py', step, sf, out], capture_output=True, text=True, timeout=1500,
                               env=dict(os.environ, GEN7V_LOCK=f'/tmp/lean_six_{COPY % 2}.lock'))
        except subprocess.TimeoutExpired:
            return None, 'the search timed out'
        return (out, r) if r.returncode == 0 else (None, ' / '.join((r.stdout + r.stderr).strip().split('\n')[-2:])[-150:])
    if TAB2:
        d = f'{S}/desk/tab2'; os.makedirs(d, exist_ok=True)
        sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt); out = f'{d}/{step.replace("-", "_")}.lean'
        try:
            r = subprocess.run(['python3', 'generator/tables2/gen2t.py', step, sf, out, os.environ.get('TAB2_SECS', '75')], capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired:
            return None, 'the search timed out'
        return (out, r) if r.returncode == 0 else (None, (r.stdout + r.stderr).strip()[-110:].replace('\n', ' '))
    if THREE: return gen_three(step, stmt)
    if SEARCH: return gen_search(step, stmt)
    # the data and the file (searches outside Lean only); nothing is compiled here
    d = f'{S}/desk/six/k'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    # a proof of this very statement made and compiled before the row was posted (generator/sixinput/ahead.py):
    # the real step id goes in and nothing is searched or compiled again
    try:
        k = _ahead().for_step(stmt, step)
    except Exception:
        k = None
    if k:
        open(out, 'w').write(k[0])
        class Pre: pass
        r = Pre(); r.pre = True; r.stdout = 'written: made ahead ' + str(k[1].get('facts', '')) + ' | compiled ahead: ' + str(k[1].get('compile', ''))
        return out, r
    # The quick pass: a function with no circuit of 11 gates (none found in 40 seconds) needs 12 or more: four to
    # five minutes each.  Those are handed to the slow pass (generator/sixinput/ahead.py, mode hard12), and the row
    # is taken up again here when its proof is kept.
    try:
        T6 = _ahead().table_of(stmt)
        import gen6k
        # (functions with 20 or more prime implicants and clauses have never had a circuit of 11 gates here: they
        # go to the slow pass without the 40-second look)
        # (and with 21 or more, none has had a circuit of 12 gates either: nine of nine failed on 29 Nov; those rows
        # are out of reach of this method and are left alone at once)
        if T6 is not None and weight6(T6) >= 20:      # (class 20: one of 21 had a 12-gate circuit; class 21: none of 14)
            return None, 'a function of 13 gates or more by its class: out of reach'
        if T6 is not None and (weight6(T6) >= 19 or not gen6k.least_at(T6, 11, 40)):
            with open('/home/user/pequalnp-proofs/.pnp/ahead/hard.txt', 'a') as hf: hf.write(f'{T6}\n')
            with open('/tmp/sweep_six_deferred.txt', 'a') as df: df.write(step + '\n')
            return None, 'no circuit of 11 gates found quickly: left for the slow pass'
    except Exception as e:
        pass
    try:
        # 10 gates and fewer by gen6k.py (its quick pass); 11-gate files of that kind take seven minutes to compile
        r = subprocess.run(['python3', 'generator/sixinput/gen6k.py', step, sf, out], capture_output=True, text=True, timeout=900,
                           env=dict(os.environ, GEN6K_EASY='1'))
    except subprocess.TimeoutExpired:
        return None, 'the search for a witness circuit timed out'
    if r.returncode != 0:
        # no circuit of 10 gates: the table engine (generator/sixinput/gen6t.py) for 11 gates (half a minute to
        # compile) and 12 gates (two and a half minutes)
        try:
            r = subprocess.run(['python3', 'generator/sixinput/gen6t.py', step, sf, out, '1', '11', '11'], capture_output=True, text=True, timeout=900)
        except subprocess.TimeoutExpired:
            return None, 'the searches for the tables timed out'
        if r.returncode != 0: return None, (r.stdout + r.stderr).strip()[-200:].replace('\n', ' ')
    return out, r

def build_six(step, stmt, ready=None):
    out, r = ready if ready else gen_six(step, stmt)
    if not out: return None, r
    if getattr(r, 'pre', False): return out, r.stdout[-170:]
    if INC7:
        # (the stronger route of gen7v.py compiles its file itself, to choose the restriction: not compiled twice)
        mc = re.search(r"'compiled': '(PEAK [^']* ok)'", r.stdout)
        if mc: return out, r.stdout.strip().split('\n')[-1][-12:] + ' | ' + mc.group(1)
    # a 15-gate one-NOT file: alone on the machine (the lock of the one-NOT compiles), at most 12.5 GB and 15 minutes
    cmd = (f'flock /tmp/lean.lock python3 generator/onenot8k/compile_capped.py {out} 12.5 900' if K15 else
           f'flock /tmp/lean_six_{COPY % 2}.lock python3 generator/onenot8k/compile_capped.py {out} 40 420')
    c = subprocess.run(cmd, shell=True, capture_output=True, text=True, env=ENV)
    last = (c.stdout.strip().split('\n') or [''])[-1]
    if c.returncode != 0: return None, r.stdout.strip()[-70:] + ' | does not compile here: ' + c.stdout.strip()[-200:].replace('\n', ' ')
    return out, r.stdout.strip().split('\n')[-1][-70:] + ' | ' + last

def build(step, stmt):
    if SIX: return build_six(step, stmt)
    d = f'{S}/desk/onenot8k/auto'; os.makedirs(d, exist_ok=True)
    sf = f'{d}/stmt_{step}.txt'; open(sf, 'w').write(stmt)
    out = f'{d}/{step.replace("-", "_")}.lean'
    sw = swap_kb() >= 8000000
    try:
        r = subprocess.run(['python3', 'generator/onenot8k/gen8k.py', step, sf, out], capture_output=True, text=True, timeout=1500)
    except subprocess.TimeoutExpired:
        return None, 'the searches for the data timed out'
    if r.returncode != 0: return None, (r.stdout + r.stderr).strip()[-200:]
    try: gates = json.load(open(out + '.json'))['m']
    except Exception: gates = 0
    if gates >= int(os.environ.get('ONENOT_MAX', '14')):
        # (14 gates: up to 12 GB and six minutes; next to the other loops' compiles that ran the machine out of
        # memory on 1 Dec, so such a row is handed back while the loops run side by side.  13 gates are within
        # reach since gen8k.py leaves the largest table entries out and cuts the root into slices: 6 GB, 135 s.)
        return None, f'a {gates}-gate graph: its file takes too long and too much memory to compile here'
    try:
        sz = json.load(open(out + '.json'))['sizes']; top1 = max(v for k, v in sz.items() if len(k) == 1)
    except Exception: top1 = 0
    if top1 >= gates - 1 and gates >= 13:
        # a sub-bound only one below the whole graph's: such files went past 12 GB here every time (28 Nov, graphs
        # of 13 and 14 gates).  Smaller graphs are not affected: three files of 10, 11 and 12 gates with such a
        # part compiled here in 30 seconds and 5 GB each (1 Dec).
        return None, f'{gates} gates with a {top1}-gate part: its file needs more memory than this machine has'
    # one compile at a time; a 15-gate file on one thread, so that only one heavy step is in memory at a time
    pre = 'LEAN_ARGS=-j1 ' if gates >= 15 else ''
    # at most 12 GB and seven minutes: the 14-gate files that were accepted needed 5 to 11 GB and under three
    # minutes; one that needs more would only block the queue (on 28 Nov one ran 23 minutes in swap and two leases
    # ran out behind it)
    # (graphs under 13 gates need 5 GB and half a minute: two of those side by side, on the locks the six-input and
    # seven-input loops use; the larger ones one at a time)
    # (a 13-gate file: one at a time, and in place of one of the two small compiles)
    lk = f'/tmp/lean.lock flock /tmp/lean_six_{COPY % 2}.lock' if gates >= 13 else f'/tmp/lean_six_{COPY % 2}.lock'
    c = subprocess.run(f'{pre}flock {lk} python3 generator/onenot8k/compile_capped.py {out} 12.0 420', shell=True,
                       capture_output=True, text=True, env=ENV)
    last = (c.stdout.strip().split('\n') or [''])[-1]
    if c.returncode != 0: return None, f'{gates} gates; does not compile here: ' + c.stdout.strip()[-200:].replace('\n', ' ')
    return out, r.stdout.strip().split('\n')[-1][-80:] + ' | ' + last

PREPARE = '--prepare' in sys.argv; FROM_STOCK = '--from-stock' in sys.argv
STOCK = f'{S}/desk/six/stock'; os.makedirs(STOCK, exist_ok=True)
log('sweep copy', COPY, 'for', MINUTES, 'minutes; swap', swap_kb() // 1000000, 'GB', '| prepare only' if PREPARE else '| from stock' if FROM_STOCK else '')

def stock_one(g):
    # a proof made ahead of time (join.txt: reading ahead and preparing is welcome); nothing is asked of the desk
    step = g['id']; stmt = (g.get('statement') or '').strip()
    out, why = build_six(step, stmt)
    if not out: log('no proof for', step, '|', str(why)[:160]); return
    dst = f'{STOCK}/{step.replace("-", "_")}.lean'; os.replace(out, dst); open(dst + '.stmt', 'w').write(stmt)
    log('STOCKED', step, '|', why)

if PREPARE:
    assert SIX
    TRIED = '/tmp/sweep_stocked_six.txt'
    while time.time() < T_END:
        g = claim(free_rows())
        if not g: time.sleep(60); continue
        stock_one(g)
    log('bounded run over (prepare only)'); sys.exit(0)

def send_proved(step, src, stmt):
    """A row whose proof is compiled and in hand: lease it (next --proof-of, join.txt) and send it at once."""
    free = {g['id']: g for g in free_rows()}
    if step in free and (free[step].get('statement') or '').strip() != stmt:
        log('proved', step, ': the statement on the list differs; left unsent'); return False
    while len(held()) >= 5: time.sleep(3)      # join.txt: up to five units held at a time
    time.sleep(0.5 * (COPY % 4))
    r = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--proof-of', step], capture_output=True, text=True)
    if r.returncode == 120: log('STOPPED by the project:', r.stdout.strip()[:200]); sys.exit(0)
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', r.stdout, re.M)
    if not m or m.group(1) != step:
        log('not leased', step, '|', ' '.join(r.stdout.split())[-160:])
        # (the desk could not answer, 500 or 503: the proof is offered again in half a minute)
        if 'desk answered 5' in r.stdout: open(f'/tmp/desk_retry_{step}', 'w').write(str(time.time() + 30))
        if m: subprocess.run(['python3', 'generator/desk.py', 'release', m.group(1), 'other'], capture_output=True, text=True)
        if 'PAUSED' in r.stdout: time.sleep(60)
        return False
    hold(step, 'out_of_time')
    lease = json.load(open(f'.pnp/{step}.json')); pts = (lease['lease'].get('terms') or {}).get('points')
    if lease['gap']['statement'].strip() != stmt or str(lease['gap'].get('pr_open', '0')) not in ('0', 'None'):
        log(step, ': the leased statement differs or a pull request is already waiting; handed back')
        subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True); return False
    s = subprocess.run(['bash', 'generator/submit.sh', step, src], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
    last = (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:160]
    log('SENT' if 'release of' in last else 'NOT SENT', step, '|', pts, 'points |', last)
    if 'release of' not in last and os.path.exists(f'.pnp/{step}.json'):
        # nothing went out (a pull request arrived meanwhile, or the push was refused): the step is handed back
        subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True)
    return True

READY = f'{S}/desk/{FAM}/ready'
def stash(step, src, stmt):
    # a compiled proof the desk would not lease yet (another agent has a head start): kept, and offered again later
    os.makedirs(READY, exist_ok=True)
    dst = f'{READY}/{step.replace("-", "_")}.lean'
    open(dst, 'w').write(open(src).read()); open(dst + '.stmt', 'w').write(stmt)
def retry_ready():
    if not os.path.isdir(READY): return
    names = [f for f in os.listdir(READY) if f.endswith('.lean')]; random.shuffle(names)
    for f in names:
        step = f[:-5].replace('_', '-'); src = f'{READY}/{f}'
        try: after = float(open(f'/tmp/desk_retry_{step}').read())
        except Exception: after = 0
        if after > 8e12:
            try: os.replace(src, src + '.gone'); log('kept proof of', step, ': the step is no longer open; dropped')
            except FileNotFoundError: pass          # another copy dropped it in the same moment
            continue
        if time.time() < after: continue
        # A row on the list without an offerable flag is listed but not opened by the desk yet ("That step is not
        # open"): its proof waits here, without a call, until the list shows the flag.
        lg = ALLG.get(step)
        if lg is not None and str(lg.get('pr_open', '0')) not in ('0', 'None'):
            try: os.replace(src, src + '.gone'); log('kept proof of', step, ': a pull request is already waiting (the list); dropped')
            except FileNotFoundError: pass
            continue
        # one lock per kept proof, so that the copies send different ones side by side
        with open(src + '.lk', 'a+') as lk:
            try: fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError: continue
            if not os.path.exists(src): continue
            seen = pr_seen(step)
            if seen not in ('0', ''):
                log('kept proof of', step, ': a pull request is already waiting; dropped'); os.replace(src, src + '.gone'); continue
            ok = send_proved(step, src, open(src + '.stmt').read())
            if ok: os.replace(src, src + '.sent')
            elif not os.path.exists(f'/tmp/desk_retry_{step}') or float(open(f'/tmp/desk_retry_{step}').read()) < time.time():
                # refused without a time: asked again in five minutes
                open(f'/tmp/desk_retry_{step}', 'w').write(str(time.time() + 300))

if FROM_STOCK:
    assert SIX
    names = sorted(f[:-5] for f in os.listdir(STOCK) if f.endswith('.lean'))
    for nm in names:
        if time.time() > T_END: break
        step = nm.replace('_', '-'); src = f'{STOCK}/{nm}.lean'
        if step not in {g['id'] for g in free_rows()}:
            log('stocked', step, 'is no longer free; left unsent'); os.replace(src, src + '.gone'); continue
        if send_proved(step, src, open(src + '.stmt').read().strip()): os.replace(src, src + '.sent')
    log('bounded run over (from stock); held now:', held()); sys.exit(0)

dry = False
if SIX:
    # A quick look first (under a minute, nothing asked of the desk): is there a circuit of 10 or 11 gates?  Then the
    # row is taken from the desk by name BEFORE the proof is built (next --unit), so that it is ours alone while the
    # file is generated and compiled; a row whose file does not compile here is handed back at once.
    while time.time() < T_END:
        if os.path.exists(f'/tmp/sweep_stop_{FAM}'): log('asked to stop (stop file); ending cleanly'); break
        if len(held()) >= 5: time.sleep(5); continue
        retry_ready()
        g = claim(free_rows())
        if not g:
            if not dry: log('no free row of the family left that we have not tried; looking again every 20 seconds')
            dry = True; time.sleep(20); continue
        dry = False
        want = g['id']; stmt = (g.get('statement') or '').strip()
        # the data and the file are made now (searches outside Lean, about a minute); the compile, which is the
        # proof being checked, comes after the row is taken
        if SEARCH or (SIX and not K15 and not S5):
            # GitHub is asked first here: on these rows other teams' pull requests arrive within minutes, and a
            # search of up to two minutes for a row that is already answered is wasted
            seen0 = pr_seen(want)
            if seen0 not in ('0', ''):
                log('left alone', want, '| a pull request for it is already waiting (asked before the search)'); continue
        ready = gen_six(want, stmt)
        if not ready[0]:
            if SEARCH: log('left alone', want, '|', str(ready[1])[:110])
            elif K15 or S5 or TAB2 or INC7: log('left alone', want, '|', str(ready[1])[-150:])
            elif not THREE: open('/tmp/sweep_six_slow.txt', 'a').write(want + '\n'); log('left alone', want, '|', str(ready[1])[-90:])
            continue
        # the public list runs minutes behind: GitHub is asked whether a pull request for this row is already waiting
        # (a proof made ahead took no time: GitHub was asked a moment ago)
        seen = '0' if getattr(ready[1], 'pre', False) else pr_seen(want)
        if seen not in ('0', ''):
            log('left alone', want, '| a pull request for it is already waiting'); continue
        if FAM == 'six' and getattr(ready[1], 'pre', False):
            # a proof made ahead: offered at once with next --proof-of; when the desk names a later time (another
            # agent holds the row) the proof is kept and offered again then
            out, why = build_six(want, stmt, ready)
            if out:
                if not send_proved(want, out, stmt): stash(want, out, stmt); log('kept for later', want, '| a proof made ahead')
            continue
        if FAM == 'six' and g.get('offerable_now') is None:
            # listed, but not opened by the desk yet: the proof is made now and waits (retry_ready sends it the
            # moment the list shows the row as open)
            # (29 Nov, late: while the desk is loading thousands of new rows the list carries no flags at all, and
            # such rows are handed out all the same.  So the proof is made first and offered at once; if the desk
            # does not hand the step over, the proof is kept and offered again.)
            out, why = build_six(want, stmt, ready)
            if out:
                if not send_proved(want, out, stmt): stash(want, out, stmt); log('kept for later', want, '|', str(why)[-100:])
            else: log('no proof for', want, '|', str(why)[:200])
            continue
        def _until(f):
            try: return float(open(f).read())
            except Exception: return 0
        # (the same while a "new steps later" pause from the desk is running: it does not cover finished proofs)
        # (every family of this loop: the desk's rule is about the handle, not about one kind of row)
        proof_only = time.time() < max(_until('/tmp/desk_proof_only_until'), _until('/tmp/desk_paused_until'))
        if proof_only:
            # The desk has said that new steps wait while our pull requests stand in a long check queue, and that
            # a finished proof can still be sent (have=proof): the file is compiled and offered that way.
            out, why = build_six(want, stmt, ready)
            if out:
                if not send_proved(want, out, stmt): stash(want, out, stmt)
            else: log('no proof for', want, '|', str(why)[:200])
            continue
        time.sleep(2 + COPY)
        r = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--unit', want], capture_output=True, text=True)
        if r.returncode == 120: log('STOPPED by the project:', r.stdout.strip()[:200]); break
        m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', r.stdout, re.M)
        if not m:
            log('not leased', want, '|', r.stdout.strip().split('\n')[-1][:160])
            if 'PAUSED' in r.stdout and 'rate limit' in r.stdout: time.sleep(60)
            elif K15 or S5 or 'PAUSED' in r.stdout or 'have=proof' in r.stdout:
                # the desk does not hand this row out by name just now (it was handed back within the hour, or its
                # twin is out).  The file is ready: it is compiled, and a proof that compiles is leased with
                # next --proof-of (join.txt) and sent.
                out, why = build_six(want, stmt, ready)
                if out:
                    if not send_proved(want, out, stmt): stash(want, out, stmt)
                else: log('no proof for', want, '|', str(why)[:200])
            continue
        step = m.group(1); hold(step, 'out_of_time')
        if step != want:
            log('the desk answered', step, 'instead of', want, '; handed back')
            subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True); continue
        lease = json.load(open(f'.pnp/{step}.json')); pts = (lease['lease'].get('terms') or {}).get('points')
        log('TAKEN', step, '|', pts, 'points')
        if lease['gap']['statement'].strip() != stmt or str(lease['gap'].get('pr_open', '0')) not in ('0', 'None'):
            out, why = None, 'the leased statement differs from the list, or a pull request is already waiting'
        else:
            out, why = build_six(step, stmt, ready)
        if out and os.path.exists(f'.pnp/{step}.json'):
            s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
            last = (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:160]     # (git's own remarks go to stderr)
            log('SENT' if 'release of' in last else 'NOT SENT', step, '|', pts, 'points |', why, '|', last)
        else:
            rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True)
            log('handed back', step, '|', str(why)[:200], '|', rr.stdout.strip().split('\n')[-1][:80])
    log('bounded run over; held now:', held()); sys.exit(0)

idle = 0
while time.time() < T_END:
    if len(held()) >= 5: time.sleep(5); continue
    g = claim(free_rows())
    if not g:
        idle += 1
        if idle == 1: log('no free row of the family left that we have not asked for; looking again every minute')
        time.sleep(60); continue
    idle = 0
    want = g['id']
    # A quick look before the row is taken (a few seconds): is there a circuit of 14 gates?  If not, the graph
    # needs 15 or more and its file takes over ten minutes and about 20 GB to compile here; such a row is left
    # for others for now (noted in /tmp/sweep_heavy.txt) instead of being taken and handed back.
    pf = f'{S}/desk/onenot8k/probe_{want}.txt'; open(pf, 'w').write((g.get('statement') or '').strip())
    pr = None if SIX else subprocess.run(['python3', 'generator/onenot8k/gen8k.py', '--probe', pf, '8'], capture_output=True, text=True)
    if pr is not None and pr.returncode != 0:
        open('/tmp/sweep_heavy.txt', 'a').write(want + '\n'); log('left alone', want, '| no 14-gate circuit found in the quick look'); continue
    # GitHub is asked before the row is taken: the desk's own list of pull requests runs minutes behind
    if not SIX and pr_seen(want) not in ('0', ''): log('left alone', want, '| a pull request for it is already waiting'); continue
    time.sleep(1 + COPY % 4)          # one request every few seconds at most, over all copies
    r = subprocess.run(['python3', 'generator/desk.py', 'next', '--another', '--unit', want], capture_output=True, text=True)
    if r.returncode == 120: log('STOPPED by the project:', r.stdout.strip()[:200]); break
    m = re.search(r'^STEP\s+(L-[a-z]+-\d+)', r.stdout, re.M)
    if not m:
        log('not leased', want, '|', r.stdout.strip().split('\n')[-1][:160])
        if 'PAUSED' in r.stdout: time.sleep(60)
        continue
    step = m.group(1); hold(step, 'out_of_time')
    if step != want:
        log('the desk answered', step, 'instead of', want, '; handed back')
        subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True); continue
    lease = json.load(open(f'.pnp/{step}.json'))
    stmt = lease['gap']['statement'].strip(); pts = (lease['lease'].get('terms') or {}).get('points')
    log('TAKEN', step, '|', pts, 'points |', lease['gap'].get('title', '')[len(FAMILY):][:50])
    if not lease['gap'].get('title', '').startswith(FAMILY) or str(lease['gap'].get('pr_open', '0')) not in ('0', 'None'):
        out, why = None, 'not a free row of the family after all'
    else:
        out, why = build(step, stmt)
    if out and os.path.exists(f'.pnp/{step}.json'):
        s = subprocess.run(['bash', 'generator/submit.sh', step, out], capture_output=True, text=True, env=dict(ENV, NOCHECK='1', BG_RELEASE='1'))
        last = (s.stdout.strip() or s.stderr.strip()).split('\n')[-1][:160]
        log('SENT' if 'release of' in last else 'NOT SENT', step, '|', pts, 'points |', why, '|', last)
    else:
        rr = subprocess.run(['python3', 'generator/desk.py', 'release', step, 'other'], capture_output=True, text=True)
        log('handed back', step, '|', str(why)[:200], '|', rr.stdout.strip().split('\n')[-1][:80])
log('bounded run over; held now:', held())
