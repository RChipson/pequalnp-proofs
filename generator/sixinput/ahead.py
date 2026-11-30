#!/usr/bin/env python3
"""Six-input "Table 2" rows made ahead of their posting.

The hub posts these rows class by class from the list of the 16,143 monotone six-input functions that are least in
their orbit under input permutations and read all six inputs, in order of table.  The rows of one posting are
answered by other teams within about ten minutes, while one proof here takes three to four minutes (a search for
the witness circuit, then a compile of about 150 seconds).  So the proofs of functions not yet posted are made and
compiled beforehand, under a placeholder step id; when the row is posted, the sweep (generator/onenot8k/sweep.py)
puts the real id in and sends the file once the desk has handed the step over.

Nothing is sent from here and no step is asked for.  The statement of a kept proof is the posted wording with the
function's table put in; the sweep compares it with the posted statement, letter for letter, before using it.

  python3 ahead.py work <worker number> [minutes] [easy|hard|full]
      work through the queue (.pnp/ahead/queue.txt, one table a line).  easy: only functions with a 10-gate circuit
      (half a minute each), the others go to .pnp/ahead/hard.txt; hard: that list, with the long compiles; full: both
  python3 ahead.py have <statement file>            exit 0 and print the kept file when a proof is kept, else exit 1
  python3 ahead.py count
"""
import fcntl, json, os, re, subprocess, sys, time
ROOT = '/home/user/pequalnp-proofs'
DIR = f'{ROOT}/.pnp/ahead'
HOLD = 'L-meta-99999999'          # the placeholder step id
HOLD_ = HOLD.replace('-', '_')
TAB = re.compile(r'Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)')
sys.path.insert(0, f'{ROOT}/generator/sixinput')
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])

def table_of(stmt):
    """The table of a statement of this family, or None.  Every mention of a table in it must be the same one."""
    ts = {(int(a) << 32) + int(b) for a, b in TAB.findall(stmt)}
    return ts.pop() if len(ts) == 1 else None

def wording():
    """The posted wording with @A@ and @B@ where the table goes: taken from a row on the public list."""
    p = f'{DIR}/wording.txt'
    return open(p).read() if os.path.exists(p) else None

def statement(T):
    w = wording()
    return w.replace('@A@', str(T >> 32)).replace('@B@', str(T & 0xffffffff)) if w else None

def kept(stmt):
    """(file text with the placeholder id, facts) when a compiled proof of exactly this statement is kept."""
    T = table_of(stmt)
    if T is None: return None
    try: d = json.load(open(f'{DIR}/{T}.json'))
    except Exception: return None
    if not d.get('ok') or d.get('stmt') != stmt.strip(): return None
    try: return open(f'{DIR}/{T}.lean').read(), d
    except Exception: return None

def for_step(stmt, step):
    """The kept file with the real step id in place of the placeholder, or None."""
    k = kept(stmt)
    if not k: return None
    text = k[0]
    if HOLD in text: return None          # only the underscore form may occur
    return text.replace(HOLD_, step.replace('-', '_')), k[1]

LIST = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad/gaps_sweep.json'
_posted = [0, set()]
def posted():
    """The tables of the rows on the public list (the copy the sweeps keep fresh): a row already posted is
    answered by other teams within minutes, so making its proof now would come too late."""
    if time.time() - _posted[0] > 120:
        try:
            txt = open(LIST).read()
            _posted[1] = {(int(a) << 32) + int(b) for a, b in re.findall(r'six-input f with table (\d+) \* 2\^32 \+ (\d+)', txt)}
        except Exception: pass
        _posted[0] = time.time()
    return _posted[1]

_wt = {}
def weight(T):
    # prime implicants plus prime clauses of the function with table T
    if T not in _wt:
        tp = [x for x in range(64) if T >> x & 1]; fp = [x for x in range(64) if not T >> x & 1]
        _wt[T] = (sum(1 for x in tp if not any(y != x and y & x == y for y in tp))
                  + sum(1 for x in fp if not any(y != x and y & x == x for y in fp)))
    return _wt[T]

def listed_free():
    """The tables of the six-input rows on the public list that have no pull request yet."""
    try: gaps = json.load(open(LIST))['gaps']
    except Exception: return set()
    out = set()
    for g in gaps:
        m = re.match(r'Table 2: for the monotone six-input f with table (\d+) \* 2\^32 \+ (\d+)', g.get('title') or '')
        if m and str(g.get('pr_open', '0')) in ('0', 'None'): out.add((int(m.group(1)) << 32) + int(m.group(2)))
    return out

def claim(hard=False):
    """The next table of the queue that no worker has taken yet.  The slow pass has its own queue: the tables the
    quick pass found no 10-gate circuit for."""
    os.makedirs(DIR, exist_ok=True)
    with open(f'{DIR}/taken_hard.txt' if hard else f'{DIR}/taken.txt', 'a+') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.seek(0); done = set(f.read().split())
        try: q = open(f'{DIR}/hard.txt' if hard else f'{DIR}/queue.txt').read().split()
        except Exception: q = []
        gone = set() if hard else posted()      # (the slow pass works on rows that are listed already)
        if hard:
            # the newest entries first, and only rows still on the list with no pull request
            free = listed_free(); q = list(reversed(q))
            # the cheaper classes first (12-gate circuits were found for 13 of 14 functions with 16 prime
            # implicants and clauses, for 3 of 12 with 19, for 1 of 21 with 20)
            q = sorted((t for t in q if t not in done and int(t) in free), key=lambda t: weight(int(t)))
            q = [t for t in q if weight(int(t)) <= 19]
        for t in q:
            if t not in done:
                if hard and int(t) not in free and len(free) > 0: continue        # (not marked: it may come back)
                f.write(t + '\n'); f.flush()
                if int(t) in gone: continue
                return int(t)
    return None

def busy():
    # the sweep marks the moments it works on posted rows: those come first
    try: return time.time() - os.path.getmtime('/tmp/six_active') < 150
    except Exception: return False

def one(T, w, log, mode='full'):
    """One function: the witness search, the file, the compile.  10-gate functions by gen6k.py (files that compile in
    20 seconds); 11 and 12 gates by the table engine gen6t.py (11 gates: about 40 seconds in all; 12 gates: about
    four minutes).  mode easy stops after 11 gates and reports `later`; mode hard starts at the table engine."""
    stmt = statement(T)
    sf = f'{DIR}/w{w}.stmt'; out = f'{DIR}/w{w}_{HOLD_}.lean'
    open(sf, 'w').write(stmt)
    t0 = time.time(); how = 'gen6k'
    run = lambda cmd, env=None: subprocess.run(cmd, capture_output=True, text=True, timeout=900, cwd=ROOT, env=env)
    try:
        r = None
        if mode not in ('hard', 'hard12'):
            r = run(['python3', f'{ROOT}/generator/sixinput/gen6k.py', HOLD, sf, out], dict(os.environ, GEN6K_EASY='1'))
            if r.returncode != 0 and 'left for the slow pass' not in r.stdout:
                return dict(ok=False, why='not this method: ' + r.stdout.strip()[-100:].replace('\n', ' '))
        if mode == 'easy' and r.returncode != 0:
            # is there a circuit of 11 gates at all?  (asked before the table engine computes its tables, which
            # takes a minute or two and is wasted on a function of 12 gates)
            import gen6k
            if not gen6k.least_at(T, 11, 45): return dict(later=True)
        if r is None or r.returncode != 0:
            how = 'gen6t'
            # (hard12: the quick pass found no circuit of 11 gates, so 12 is the only size tried)
            r = run(['python3', f'{ROOT}/generator/sixinput/gen6t.py', HOLD, sf, out, '1', '12' if mode == 'hard12' else '11', '11' if mode == 'easy' else '12'])
            if r.returncode != 0 and mode == 'easy': return dict(later=True)
    except subprocess.TimeoutExpired:
        return dict(ok=False, why='the searches timed out')
    if r.returncode != 0: return dict(ok=False, why='no circuit of at most 12 gates found: ' + (r.stdout + r.stderr).strip()[-120:].replace('\n', ' '))
    facts = r.stdout.strip().split('\n')[-1][-90:]
    tg = time.time() - t0
    while busy() and mode not in ('hard', 'hard12'): time.sleep(10)
    c = subprocess.run(f'flock /tmp/lean_ahead_{w % 2}.lock python3 {ROOT}/generator/onenot8k/compile_capped.py {out} 12.5 600',
                       shell=True, capture_output=True, text=True, env=ENV, cwd=ROOT)
    last = (c.stdout.strip().split('\n') or [''])[-1]
    if c.returncode != 0: return dict(ok=False, why='does not compile here: ' + last[-120:], how=how, facts=facts)
    text = open(out).read()
    if 'sorry' in text or HOLD in text: return dict(ok=False, why='the file has a hole or the wrong form of the id')
    open(f'{DIR}/{T}.lean', 'w').write(text)
    return dict(ok=True, stmt=stmt, how=how, facts=facts, gen_s=round(tg), compile=last, bytes=len(text.encode()))

def work(w, minutes, mode='full'):
    end = time.time() + 60 * minutes
    lf = open(f'/tmp/ahead_{w}.log', 'a')
    def log(*a):
        lf.write(time.strftime('%H:%M:%S ', time.gmtime()) + ' '.join(str(x) for x in a) + '\n'); lf.flush()
    log('worker', w, 'for', minutes, 'minutes')
    if not wording(): log('no wording file: nothing to do'); return
    while time.time() < end and not os.path.exists('/tmp/ahead_stop'):
        if busy() and mode not in ('hard', 'hard12'): time.sleep(10); continue
        T = claim(hard=(mode in ('hard', 'hard12')))
        if T is None: time.sleep(20); continue
        if os.path.exists(f'{DIR}/{T}.json'): continue
        d = one(T, w, log, mode)
        if d.get('later'):
            with open(f'{DIR}/hard.txt', 'a') as hf: hf.write(f'{T}\n')
            log(hex(T), 'later (no circuit of 10 or 11 gates found quickly)'); continue
        json.dump(d, open(f'{DIR}/{T}.json.new', 'w')); os.replace(f'{DIR}/{T}.json.new', f'{DIR}/{T}.json')
        log(hex(T), 'KEPT' if d['ok'] else 'no', d.get('how', ''), d.get('facts', ''), d.get('compile', d.get('why', '')))
    log('over')

if __name__ == '__main__':
    if sys.argv[1] == 'work':
        work(int(sys.argv[2]), float(sys.argv[3]) if len(sys.argv) > 3 else 95, sys.argv[4] if len(sys.argv) > 4 else 'full')
    elif sys.argv[1] == 'have':
        k = kept(open(sys.argv[2]).read())
        if not k: sys.exit(1)
        print(f'{DIR}/{table_of(open(sys.argv[2]).read())}.lean'); sys.exit(0)
    elif sys.argv[1] == 'count':
        ok = bad = 0
        for f in os.listdir(DIR):
            if f.endswith('.json'):
                if json.load(open(f'{DIR}/{f}')).get('ok'): ok += 1
                else: bad += 1
        print('kept', ok, '| not made', bad)
