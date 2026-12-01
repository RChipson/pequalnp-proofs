#!/usr/bin/env python3
"""Value rows "The 7-input function with table T has an AND/OR/NOT circuit of fan-in two with at most VALUE gates,
and none smaller" (statement: HasCircuitSize 7 f k ∧ ∀ t, HasCircuitSize 7 f t → k ≤ t).

The proof text is that of the merged V_meta_77436__k8 (Hemmurs, pull request 78209, same repository, Apache-2.0),
which does a six-input function this way:

  upper   a circuit of k gates, checked on every input by `decide`;
  lower   a chain of restrictions f = f0, f1, ..., fd, each fixing one input that the function really reads
          (theorem essential_drop of that file: fixing such an input removes at least one gate), down to a small
          function fd whose bound "every circuit has at least m gates" is a SAT refutation of the library formula
          enc2 n (m - 1) (rowFun n fd) rows, replayed by the library's checker (PEqualNP.Library.LRAT.LinkN2;
          certificate packed by the project's notes/data/lrat-link/genrow.py).  Then k = m + d.

This program computes the data: the exact sizes of all restrictions to at most four inputs (SAT), the best chain,
the certificate of its last function and the circuit.  If the chain's bound is below the least size for which a
circuit is found, the method does not settle the row and nothing is written.

For an increasing function (one no input can turn off) a second route comes first (build_native): the proof text of
the merged V_meta_104664__k10 (huangx19, pull request 105781, same repository, Apache-2.0), which is the search of
L_meta_36404 (Ming-Chih Kao, pull request 46159) at seven inputs: over 128 pairs (true point, false point) Lean's
kernel shows that m - 1 two-input gates do not suffice, and an AND/OR circuit of m gates is the witness.  It settles
sizes 7 to 10 (a file of size 10 compiles here in 35 seconds and 4.4 GB; size 11 does not fit in the memory).
From 10 gates on the bound is instead the table engine of the merged V_meta_105762__k11 (jascal, pull request
105956; the seven-input form of L_meta_39269, Ming-Chih Kao), build_table: sizes up to 12 (130 seconds, 7.5 GB).

  python3 gen7v.py <step id> <template file> <out.lean> [seconds]
Prints `VALUE k` and writes the file (exit 0); exit 1: not settled; exit 2: not such a row."""
import itertools, os, re, subprocess, sys, time
from pysat.solvers import Cadical153
HERE = os.path.dirname(os.path.abspath(__file__))
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
TEMPLATE_FILE = 'V_meta_77436__k8'
PAT = re.compile(r'PEqualNP\.MetaComplexity\.HasCircuitSize (\d+) \(fun x : Fin \1 → Bool => \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) @@VALUE@@')

PAT_MONO = re.compile(r'^∀ s : ℕ, PEqualNP\.MetaComplexity\.HasCircuitSize (\d+) \(fun x : Fin \1 → Bool => Nat\.testBit (\d+) \(∑ i : Fin \1, if x i then 2 \^ \(i : ℕ\) else 0\)\) s → '
                      r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.Monotone2 C ∧ C\.size ≤ s ∧ '
                      r'∀ x : Fin \1 → Bool, C\.eval \(List\.ofFn x\) = Nat\.testBit \2 \(∑ i : Fin \1, if x i then 2 \^ \(i : ℕ\) else 0\)$')

def kind_of(tmpl):
    """('value', n, T) for a value row; ('mono', n, T) for a row "Increasing seven-input function with table T: each
    fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger" (the bound "every circuit has at least m gates"
    with an AND/OR circuit of m gates proves it); None otherwise."""
    m = PAT.search(tmpl)
    if m and tmpl.count('@@VALUE@@') == 2: return 'value', int(m.group(1)), int(m.group(2))
    m = PAT_MONO.match(' '.join(tmpl.split()))
    if m: return 'mono', int(m.group(1)), int(m.group(2))
    return None

def ends(kind, step, n, T, k, gates, outw, tmpl):
    """(file name without .lean, namespace, the definition of fn0, the lines after the lower bound)."""
    G = {'and': 'GateOp.and', 'or': 'GateOp.or', 'not': 'GateOp.not'}
    wit = ', '.join(f'Gate.mk {G[op]} [{", ".join(map(str, a))}]' for op, a in gates)
    wdef = f'def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [{wit}] {outw}'
    if kind == 'value':
        name = f'V_{step[2:].replace("-", "_")}__k{k}'; ns = f'PEqualNP.Outside.{name}'
        fn0 = f'def fn0 (x : Fin {n} → Bool) : Bool := ({T} : ℕ).testBit (tableIndex x)'
        tail = [wdef, '',
                # (128 inputs: the kernel evaluates the circuit on each; the elaborator's own `decide` runs out of depth)
                'set_option maxRecDepth 1000000 in',
                f'theorem upper : HasCircuitSize {n} fn0 {k} :=', '  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩', '',
                f'end {ns}', '',
                f'theorem {ns} : ' + str(k).join(tmpl.split('@@VALUE@@')) + ' :=',
                f'  ⟨{ns}.upper, {ns}.lower_0⟩', '']
    else:
        assert all(op in ('and', 'or') for op, _ in gates)
        name = step.replace('-', '_'); ns = f'PEqualNP.Outside.{name}'
        body = f'Nat.testBit {T} (∑ i : Fin {n}, if x i then 2 ^ (i : ℕ) else 0)'
        fn0 = f'def fn0 (x : Fin {n} → Bool) : Bool := {body}'
        tail = [wdef, '',
                'theorem wmono : PEqualNP.MetaComplexity.Monotone2 wit := by', '  simp [wit, PEqualNP.MetaComplexity.Monotone2]', '',
                'set_option maxRecDepth 1000000 in',
                f'theorem weval : ∀ x : Fin {n} → Bool, wit.eval (List.ofFn x) = {body} := by', '  decide +kernel', '',
                f'theorem wsize : wit.size = {k} := rfl', '',
                f'end {ns}', '',
                # every circuit for the function has at least k gates, and here is an AND/OR circuit of k gates
                f'theorem {ns} : {tmpl} := by',
                '  intro s h',
                f'  have hk : {k} ≤ s := {ns}.lower_0 s h',
                f'  refine ⟨{ns}.wit, {ns}.wmono, ?_, {ns}.weval⟩',
                f'  rw [{ns}.wsize]; exact hk', '']
    return name, ns, fn0, tail

def enc2(n, s, T, rows=None):
    """The library formula LinkN.enc2 n s g rows for the function with table T (g r = bit r of T), clause by
    clause in the order of the Lean definition: the project's notes/data/lrat-link/gennot.py with the function
    given by its table.  Returns (number of variables, clauses)."""
    R = 1 << n; A = R + n + s + 2
    g = lambda r: (T >> r) & 1 == 1
    ROWS = list(range(R)) if rows is None else rows
    ix = lambda kd, j, a: (kd * (s + 1) + j) * A + a
    P = lambda v: v + 1
    Q = lambda v: -(v + 1)
    L = lambda v, b: P(v) if b else Q(v)
    bit = lambda r, k: (r >> k) & 1 == 1
    F = []
    for j in range(s): F.append([P(ix(0, j, 0)), P(ix(0, j, 1)), P(ix(0, j, 2)), P(ix(0, j, 3))])
    for sd in (1, 2):
        for j in range(s): F.append([P(ix(sd, j, k)) for k in range(n + j + 1)])
    for sd in (1, 2):
        for j in range(s):
            for r in ROWS:
                for k in range(n + j + 1):
                    if k < n: F.append([Q(ix(sd, j, k)), L(ix(sd + 3, j, r), bit(r, k))])
                    elif k < n + j:
                        F.append([Q(ix(sd, j, k)), Q(ix(sd + 3, j, r)), P(ix(3, k - n, r))])
                        F.append([Q(ix(sd, j, k)), P(ix(sd + 3, j, r)), Q(ix(3, k - n, r))])
                    else: F.append([Q(ix(sd, j, k)), Q(ix(sd + 3, j, r))])
    for j in range(s):
        for r in ROWS:
            o0, o1, o2 = ix(0, j, 0), ix(0, j, 1), ix(0, j, 2)
            w, u1, u2 = ix(3, j, r), ix(4, j, r), ix(5, j, r)
            F += [[Q(o0), Q(w), P(u1)], [Q(o0), Q(w), P(u2)], [Q(o0), P(w), Q(u1), Q(u2)],
                  [Q(o1), P(w), Q(u1)], [Q(o1), P(w), Q(u2)], [Q(o1), Q(w), P(u1), P(u2)],
                  [Q(o2), P(w)], [Q(ix(0, j, 3)), P(w), P(u1)], [Q(ix(0, j, 3)), Q(w), Q(u1)]]
    F.append([P(ix(6, 0, k)) for k in range(n + s + 1)])
    for r in ROWS:
        for k in range(n + s + 1):
            if k < n:
                if bit(r, k) != g(r): F.append([Q(ix(6, 0, k))])
            elif k < n + s: F.append([Q(ix(6, 0, k)), L(ix(3, k - n, r), g(r))])
            elif g(r): F.append([Q(ix(6, 0, k))])
    pad = lambda j: ix(7, j, 0)
    F.append([P(ix(6, 0, n + s - 1)), P(pad(s - 1))])
    for j in range(s):
        F += [[Q(pad(j)), P(ix(0, j, 2))], [Q(pad(j)), P(ix(1, j, n + j))], [Q(pad(j)), P(ix(2, j, n + j))],
              [P(pad(j)), Q(ix(0, j, 2))], [P(pad(j)), Q(ix(1, j, n + j))], [P(pad(j)), Q(ix(2, j, n + j))]]
    for j in range(s - 1): F.append([Q(pad(j + 1)), P(pad(j))])
    for j in range(s):
        for i in range(j):
            F += [[Q(pad(i)), Q(ix(1, j, n + i))], [Q(pad(i)), Q(ix(2, j, n + i))]]
    for j in range(s):
        for k in range(n + j + 1):
            for l in range(k + 1):
                F.append([Q(ix(1, j, k)), Q(ix(2, j, l)), P(pad(j))] + ([P(ix(0, j, 3))] if l == k else []))
    for j in range(s - 1):
        F.append([P(ix(1, i, n + j)) for i in range(j + 1, s)] + [P(ix(2, i, n + j)) for i in range(j + 1, s)] + [P(pad(j))])
    for j in range(s):
        for k in range(n + j + 1): F.append([Q(ix(0, j, 3)), Q(ix(1, j, k)), P(ix(2, j, k))])
    for j in range(s):
        for i in range(j): F.append([Q(ix(0, j, 3)), Q(ix(0, i, 3)), Q(ix(1, j, n + i))])
    for j in range(s - 1):
        base = [P(pad(j)), P(ix(1, j + 1, n + j)), P(ix(2, j + 1, n + j))]
        for a in range(n + j + 1):
            for b in range(a):
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, b))] + base)
            for c in range(n + j + 1):
                for d in range(c):
                    F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, d))] + base)
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j, 1))] + base)
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j + 1, 0))] + base)
    return 10 * (s + 1) * A, F

def circuit_at(n, s, T, secs=None):
    """A circuit of at most s gates (s >= 1) for the table T on n inputs, as (gates, output wire), or None when
    there is none; 'timeout' when the time ran out."""
    nv, F = enc2(n, s, T)
    R = 1 << n; A = R + n + s + 2
    ix = lambda kd, j, a: (kd * (s + 1) + j) * A + a
    if secs is None:
        with Cadical153(bootstrap_with=F) as sol:
            if not sol.solve(): return None
            mod = set(v for v in sol.get_model() if v > 0)
    else:
        # with a time limit (the seven-input search: a circuit of the chain's bound is found in seconds when there
        # is one; showing that there is none can take a minute and settles nothing)
        import threading
        from pysat.solvers import Glucose4
        with Glucose4(bootstrap_with=F) as sol:
            tm = threading.Timer(secs, lambda: sol.interrupt()); tm.start()
            ans = sol.solve_limited(expect_interrupt=True); tm.cancel()
            if ans is None: return 'timeout'
            if not ans: return None
            mod = set(v for v in sol.get_model() if v > 0)
    val = lambda v: (v + 1) in mod
    gates = []; wire = {}                     # padding gates are left out; wire: position in the model -> wire number
    for k in range(n): wire[k] = k
    for j in range(s):
        if val(ix(7, j, 0)): continue          # a padding gate
        op = [o for o in range(4) if val(ix(0, j, o))][0]
        s1 = [k for k in range(n + j + 1) if val(ix(1, j, k))][0]; s2 = [k for k in range(n + j + 1) if val(ix(2, j, k))][0]
        wire[n + j] = n + len(gates)
        if op == 3: gates.append(('not', [wire[s1]]))
        else: gates.append(('and' if op == 0 else 'or', [wire[s1], wire[s2]]))
    out = [k for k in range(n + s + 1) if val(ix(6, 0, k))][0]
    assert out in wire
    return gates, wire[out]

def is_mono(n, T):
    return not any((T >> x) & 1 and not (T >> (x | (1 << j))) & 1 for x in range(1 << n) for j in range(n))

def mono_at(n, k, T, secs):
    """A circuit of exactly k AND and OR gates for the monotone table T: (gates, output wire) in the form of
    circuit_at, None (there is none) or 'timeout'.  A monotone circuit is right everywhere once it is right on the
    least true points and the greatest false points, so only those rows go to the solver: much faster than the
    search over all rows with NOT gates.  The result is replayed on every input."""
    sys.path.insert(0, os.path.join(HERE, '..', 'encoder'))
    import msynth
    f = lambda x: T >> x & 1
    mint = [x for x in range(1 << n) if f(x) and all(not f(x ^ (1 << j)) for j in range(n) if x >> j & 1)]
    maxf = [x for x in range(1 << n) if not f(x) and all(f(x | (1 << j)) for j in range(n) if not x >> j & 1)]
    rows = mint + maxf; R = len(rows)
    incols = [sum(1 << r for r, x in enumerate(rows) if x >> i & 1) for i in range(n)]
    target = sum(1 << r for r, x in enumerate(rows) if f(x))
    res = msynth.search(n, incols, R, [target], k, 'andor', max(1, int(secs)), 0)
    if res is None: return None
    if not isinstance(res, tuple): return 'timeout'
    gates = [(op, [a, b]) for op, a, b in res[0]]; outw = res[1][0]
    if not all(run(gates, outw, n, x) == f(x) for x in range(1 << n)): return 'timeout'
    return gates, outw

def run(gates, outw, n, x):
    w = [(x >> i) & 1 for i in range(n)]
    for op, a in gates:
        w.append(1 - w[a[0]] if op == 'not' else (w[a[0]] & w[a[1]] if op == 'and' else w[a[0]] | w[a[1]]))
    return w[outw]

_size = {}
def size(n, T, cap=12):
    """The least number of gates of an AND/OR/NOT circuit of fan-in two for T on n inputs (all gates counted)."""
    key = (n, T)
    if key in _size: return _size[key]
    R = 1 << n; full = (1 << R) - 1
    assert 0 < T < full, 'a constant function'
    # 0 gates: the function is one of its inputs
    for i in range(n):
        if all(((T >> r) & 1) == ((r >> i) & 1) for r in range(R)): _size[key] = 0; return 0
    for s in range(1, cap + 1):
        if circuit_at(n, s, T) is not None: _size[key] = s; return s
    _size[key] = cap + 1; return cap + 1

def restrict(n, T, i, b):
    """The table of x -> f(insertBit i b x) on n - 1 inputs."""
    out = 0
    for r in range(1 << (n - 1)):
        full = (r & ((1 << i) - 1)) | (b << i) | ((r >> i) << (i + 1))
        out |= ((T >> full) & 1) << r
    return out

def essential_pair(n, T, i):
    for r in range(1 << n):
        if not (r >> i) & 1 and ((T >> r) & 1) != ((T >> (r | (1 << i))) & 1): return r, r | (1 << i)
    return None

def two_values(n, T):
    R = 1 << n
    a = next(r for r in range(R) if not (T >> r) & 1); b = next(r for r in range(R) if (T >> r) & 1)
    return a, b

BASE_MAX_S = 5        # the largest refuted size at the end of a chain (a 4-input file of size 5 packs to 250 KB)
_best = {}
def best(n, T):
    """(bound, cost, plan) for T on n inputs: the largest lower bound this method proves and how.
    plan: ('zero',) | ('base', m) | ('drop', i, b, T')."""
    key = (n, T)
    if key in _best: return _best[key]
    cands = [(0, 0, ('zero',))]                      # every circuit has at least 0 gates
    if n <= 4:
        c = size(n, T)
        if 1 <= c - 1 <= BASE_MAX_S: cands.append((c, 10 ** (c - 1) * (1 << n), ('base', c)))
    if n >= 2:
        for i in range(n):
            if essential_pair(n, T, i) is None: continue
            for b in (0, 1):
                T2 = restrict(n, T, i, b)
                if T2 == 0 or T2 == (1 << (1 << (n - 1))) - 1: continue
                bd, cost, _ = best(n - 1, T2)
                cands.append((bd + 1, cost, ('drop', i, b, T2)))
    r = max(cands, key=lambda c: (c[0], -c[1]))
    _best[key] = r; return r

def template():
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{TEMPLATE_FILE}.lean'],
                       capture_output=True, text=True, check=True).stdout
    a = t.index('def rowVec (n r : Nat)'); b = t.index('def rows : List ℕ := ')
    return t[a:b].rstrip() + '\n'

def base_block(n, s, T, tag, secs):
    """The certificate that enc2 n s (rowFun n fn) rows is unsatisfiable: CaDiCaL's LRAT refutation, packed by the
    project's genrow.py.  Returns the Lean text from `def rows` to the theorem `unsat`, with the function named."""
    work = f'{S}/val/work'; os.makedirs(work, exist_ok=True)
    packer = f'{S}/lrat/genrow.py'
    if not os.path.exists(packer):
        os.makedirs(f'{S}/lrat', exist_ok=True)
        src = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', 'upstream/main:notes/data/lrat-link/genrow.py'], capture_output=True, text=True, check=True).stdout
        assert 'K = 1024 // W' in src
        open(packer, 'w').write(src.replace('K = 1024 // W', 'K = max(1, 60 // W)'))
    cnf, lrat, raw = f'{work}/{tag}.cnf', f'{work}/{tag}.lrat', f'{work}/{tag}.raw.lean'
    nv, F = enc2(n, s, T)
    with open(cnf, 'w') as o:
        o.write(f'p cnf {nv} {len(F)}\n')
        for c in F: o.write(' '.join(map(str, c)) + ' 0\n')
    if os.path.exists(lrat): os.unlink(lrat)
    r = subprocess.run(['cadical', '-q', '-t', str(secs), '--unsat', '--seed=2', '--lrat', '--no-binary', cnf, lrat], capture_output=True, text=True)
    if r.returncode != 20: return None, f'no refutation (cadical exit {r.returncode})'
    rows = ','.join(str(r) for r in range(1 << n))
    g = subprocess.run([sys.executable, packer, cnf, lrat, raw, 'NS', str(n), str(s), rows, 'true', '--not', '--seg', '60000'], capture_output=True, text=True)
    if g.returncode: return None, 'packer failed: ' + g.stderr[-300:]
    txt = open(raw).read()
    i = txt.index('def c_Kw_0'); j = txt.index('theorem lower')
    body = txt[i:j]
    k = body.rindex('theorem unsat'); e = body.index('\n\n', k) if '\n\n' in body[k:] else len(body)
    body = body[:e].rstrip() + '\n'
    return body, g.stdout.strip().split('\n')[-1]

SIX_TEMPLATE = 'L_meta_36404'
def six_block(ns6, T6, c, seed=1, slice_len=6):
    """A lower bound for a six-input function by the search of the merged L_meta_36404 (Ming-Chih Kao, pull request
    46159, same repository, Apache-2.0): a search over 128 pairs (true point, false point), evaluated by Lean's
    kernel, shows that every AND/OR/NOT circuit for the function has more than c - 1 two-input gates.  The text is
    that proof's, in the namespace ns6, up to its theorem `bound`; only the 128 pairs and the depth are this
    function's.  (generator/sixinput/gen6k.py makes the same text for the six-input "Table 2" rows.)"""
    sys.path.insert(0, os.path.join(HERE, '..', 'sixinput'))
    import gen6k
    m = c + 1; n = m - 2; k = m - 3; e = m - 7
    if e < 0: return None
    ps, nnear = gen6k.pairs_for(T6, seed)
    row = lambda j: sum((p >> j & 1) << i for i, (p, q) in enumerate(ps)) | sum((q >> j & 1) << (128 + i) for i, (p, q) in enumerate(ps))
    rows = [row(j) for j in range(6)]
    if len(set(rows)) < 6: return None
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{SIX_TEMPLATE}.lean'],
                       capture_output=True, text=True, check=True).stdout
    a = t.index('def F (x : Fin 6 → Bool)'); head, tail = t[:a], t[a:]
    tail = tail[:tail.index('def wg : List PEqualNP.CircuitLowerBounds.Gate := [')]
    def rep(old, new, count):
        nonlocal tail
        assert tail.count(old) == count, (old, tail.count(old)); tail = tail.replace(old, new)
    rep('searchN 0 7 ', f'searchN 0 {k} ', 2)
    rep('8 < binaryCost gs', f'{n} < binaryCost gs', 2)
    rep('run_of_build t 8 _', f'run_of_build t {n} _', 1)
    rep("ht' hD 7 (inputs.map", f"ht' hD {k} (inputs.map", 1)
    rep('ws.length ≤ 7 + 2', f'ws.length ≤ {k} + 2', 2)
    rep('root 0 7 3 rowsN = false := root_split 0 7 3 rowsN root_goal pr', f'root 0 {k} {e} rowsN = false := root_split 0 {k} {e} rowsN root_goal pr', 1)
    rep('have e : 7 + 2 - rowsN.length = 3 := by decide', f'have e : {k} + 2 - rowsN.length = {e} := by decide', 1)
    w64 = lambda v: [(v >> sft) & (2 ** 64 - 1) for sft in (192, 128, 64, 0)]
    blk = ''
    for j, v in enumerate(rows): blk += f'def r{j} : W := (' + ' ++ '.join(f'0x{x:x}#64' for x in w64(v)) + ' : BitVec 256)\n'
    blk += 'def rows : List W := [r0, r1, r2, r3, r4, r5]\n'
    for j, v in enumerate(rows):
        x = w64(v); blk += f'def n{j} : ℕ := (((0x{x[0]:x} * 2 ^ 64 + 0x{x[1]:x}) * 2 ^ 64 + 0x{x[2]:x}) * 2 ^ 64 + 0x{x[3]:x})\n'
    i0 = tail.index('def r0 : W := '); i1 = tail.index('def rowsN : List ℕ := ')
    tail = tail[:i0] + blk + tail[i1:]
    so = 'set_option maxRecDepth 32000 in\nset_option maxHeartbeats 0 in\n'
    cuts = list(range(0, 40 * slice_len, slice_len)); last = cuts[-1] + slice_len
    ch = f'def kR : List (ℕ × List ℕ) := kidsRoot {e} rowsN\n\n'
    ch += so + f'theorem qr_{last} : anyK (node 0 {k}) (List.drop {last} kR) = false := by\n  decide +kernel\n'
    nxt = last
    for cc in reversed(cuts):
        ch += so + f'theorem cr_{cc} : anyK (node 0 {k}) (List.take {nxt - cc} (List.drop {cc} kR)) = false := by\n  decide +kernel\n'
        ch += f'theorem qr_{cc} : anyK (node 0 {k}) (List.drop {cc} kR) = false :=\n  chainK (node 0 {k}) kR {cc} {nxt - cc} {nxt} rfl cr_{cc} qr_{nxt}\n'
        nxt = cc
    ch += f'theorem pr : anyK (node 0 {k}) kR = false := startK _ _ qr_0\n\n'
    i0 = tail.index('def kR : List (ℕ × List ℕ) := kidsRoot 3 rowsN'); i1 = tail.index('theorem root_goal : ')
    tail = tail[:i0] + ch + tail[i1:]
    T_OLD = '4278124266 * 2 ^ 32 + 4277075656'
    assert tail.count(T_OLD) == 2; tail = tail.replace(T_OLD, f'{T6 >> 32} * 2 ^ 32 + {T6 & 0xffffffff}')
    assert head.startswith('import PEqualNP.Defs\n'); head = head[len('import PEqualNP.Defs\n'):].lstrip('\n')
    text = (head + tail).replace('PEqualNP.Outside.' + SIX_TEMPLATE, ns6).rstrip() + f'\n\nend {ns6}\n'
    return text

def build_six(step, tmpl, n, T, L, secs, log=print, kind='value'):
    """The stronger route for a monotone function whose size is one more than the chain proves: a circuit of L + 1
    gates, a six-input restriction g (one input fixed) with no circuit of L - 1 gates in sight, the bound "at
    least L gates" for g by the search of L_meta_36404, and essential_drop for the last step.  The file is compiled
    here (the search inside Lean decides whether g really needs L gates); the first restriction that compiles is
    kept.  Returns (text, facts) or None."""
    if not is_mono(n, T): log('not monotone: only the chain applies'); return None
    t0 = time.time()
    # the least size with an AND/OR circuit in sight, up to three above the chain's bound (and at most 11: the
    # six-input search is asked for one less, and 10 is the most it does within the checker's time)
    k = None
    for kk in range(max(L + 1, 7), min(L + 4, 12)):
        w = mono_at(n, kk, T, float(os.environ.get('GEN7V_SECS2', '45')))
        if isinstance(w, tuple): k = kk; break
    if k is None: log(f'no AND/OR circuit of up to {min(L + 3, 11)} gates found: not settled'); return None
    gates, outw = w
    L = k - 1            # from here on: the bound asked of the six-input function
    assert all(run(gates, outw, n, x) == (T >> x) & 1 for x in range(1 << n))
    cands = []
    for i in range(n):
        if essential_pair(n, T, i) is None: continue
        for b in (0, 1):
            T2 = restrict(n, T, i, b)
            if T2 == 0 or T2 == (1 << (1 << (n - 1))) - 1: continue
            r = mono_at(n - 1, L - 1, T2, 6)
            if isinstance(r, tuple): continue                    # g has a circuit of L - 1 gates: its bound is too low
            cands.append((0 if r is None else 1, i, b, T2))
    cands.sort()
    if not cands: log(f'every restriction has a circuit of {L - 1} gates: not settled'); return None
    name, ns, fn0, tail = ends(kind, step, n, T, k, gates, outw, tmpl); ns6 = ns + '.Six'
    work = f'{S}/val/work'; os.makedirs(work, exist_ok=True)
    # (two restrictions are tried; when the six-input bound is 10 the compile takes minutes, so only one)
    for tries, (_, i, b, T2) in enumerate(cands[:int(os.environ.get('GEN7V_TRIES', '2' if L <= 9 else '1'))]):
        blk = six_block(ns6, T2, L)
        if blk is None: continue
        x0, x1 = essential_pair(n, T, i); y0, y1 = two_values(n - 1, T2)
        out = ['import PEqualNP.Defs', '',
               f'-- Two merged proofs of this repository (Apache-2.0) are put together here; only the data of this function was',
               f'-- computed anew.  (1) {TEMPLATE_FILE} (Hemmurs, pull request 78209): fixing one input that the function really',
               '-- reads removes at least one gate (essential_drop), and the circuit of the claimed size is checked on every input.',
               f'-- (2) {SIX_TEMPLATE} (Ming-Chih Kao, pull request 46159), in the namespace Six: a search over 128 pairs (true',
               '-- point, false point), evaluated by the kernel, shows that every AND/OR/NOT circuit for the six-input function',
               f'-- left after fixing input {i} has at least {L} two-input gates.', '',
               blk,
               f'namespace {ns}',
               'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity', '',
               fn0,
               f'def fn1 (x : Fin {n - 1} → Bool) : Bool := Nat.testBit ({T2 >> 32} * 2 ^ 32 + {T2 & 0xffffffff}) (tableIndex x)', '',
               template(),
               f'theorem bridge1 : ∀ x : Fin {n - 1} → Bool, fn1 x = Six.F x := by', '  intro x; rfl', '',
               f'theorem lower_1 : ∀ t : ℕ, HasCircuitSize {n - 1} fn1 t → {L} ≤ t := by',
               '  rintro t ⟨C, hfan, hsize, heval⟩',
               '  have hleg : ∀ g ∈ C.gates, Six.legal g := by',
               '    intro g hg',
               '    obtain ⟨hop, hlen⟩ := hfan g hg',
               '    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop',
               '    exact ⟨hop, hlen⟩',
               '  have hb := Six.bound C.gates C.output hleg (fun x => (heval x).trans (bridge1 x))',
               '  have hle : Six.binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _',
               '  have hsz : C.size = C.gates.length := rfl',
               '  omega', '',
               f'theorem lower_0 : ∀ t : ℕ, HasCircuitSize {n} fn0 t → {k} ≤ t :=',
               f'  essential_drop ⟨{i}, by decide⟩ {"true" if b else "false"} fn0 fn1',
               '    (by decide)',
               f'    (rowVec {n} {x0}) (rowVec {n} {x1}) (by decide) (by decide)',
               f'    (rowVec {n - 1} {y0}) (rowVec {n - 1} {y1}) (by decide)',
               f'    {L} lower_1', '',
               ] + tail
        text = '\n'.join(out)
        path = f'{work}/{name}.lean'; open(path, 'w').write(text)
        env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
        # (GEN7V_LOCK: the loops' lock file, so that at most two compiles run side by side on this machine)
        lock = ['flock', os.environ['GEN7V_LOCK']] if os.environ.get('GEN7V_LOCK') else []
        c = subprocess.run(lock + ['python3', '/home/user/pequalnp-proofs/generator/onenot8k/compile_capped.py', path, '12.5', '600'], capture_output=True, text=True, env=env)
        last = (c.stdout.strip().split('\n') or [''])[-1]
        log(f'restriction {i}={b}: {last}')
        if c.returncode == 0:
            return text, dict(k=k, drops=1, base=(6, L), info='six-input search', compiled=last, secs=round(time.time() - t0))
    log('no restriction gave a file that compiles: not settled'); return None

SEVEN_TEMPLATE = 'V_meta_104664__k10'
def pairs7(n, T, seed=1):
    """128 pairs (true point, false point) of the function: every pair at distance 1 first (evenly over the inputs
    when there are more than 128), then pairs at distance 2, then the rest."""
    import random
    f = lambda x: T >> x & 1; N = 1 << n
    tr = [x for x in range(N) if f(x)]; fa = [x for x in range(N) if not f(x)]
    near = [(p, p ^ (1 << j)) for p in tr for j in range(n) if not f(p ^ (1 << j))]
    far = [(p, q) for p in tr for q in fa if bin(p ^ q).count('1') == 2]
    rnd = random.Random(seed); rnd.shuffle(far)
    if len(near) > 128:
        by = {j: [pq for pq in near if pq[0] ^ pq[1] == 1 << j] for j in range(n)}
        for j in by: rnd.shuffle(by[j])
        near = []
        while len(near) < 128:
            for j in range(n):
                if by[j] and len(near) < 128: near.append(by[j].pop())
    ps = (near + far)[:128]
    if len(ps) < 128:
        rest = [(p, q) for p in tr for q in fa if bin(p ^ q).count('1') > 2]; rnd.shuffle(rest); ps = (ps + rest)[:128]
    i = 0
    while len(ps) < 128: ps.append(ps[i]); i += 1
    return ps, len(near)

def seven_block(ns7, T, m, seed=1, slice_len=6, slices=64):
    """A lower bound for a seven-input function by the search of the merged V_meta_104664__k10 (huangx19, pull
    request 105781, same repository, Apache-2.0; the search is that of L_meta_36404, Ming-Chih Kao, pull request
    46159, at seven inputs): over 128 pairs (true point, false point), evaluated by Lean's kernel in slices of the
    root's children, every AND/OR/NOT circuit for the function has more than m - 1 two-input gates.  The text is that
    proof's, in the namespace ns7, up to its theorem `bound`; only the 128 pairs and the depth are this function's."""
    n = m - 1; k = m - 2; e = m - 7
    if e < 0: return None
    ps, nnear = pairs7(7, T, seed)
    row = lambda j: sum((p >> j & 1) << i for i, (p, q) in enumerate(ps)) | sum((q >> j & 1) << (128 + i) for i, (p, q) in enumerate(ps))
    rows = [row(j) for j in range(7)]
    if len(set(rows)) < 7: return None
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{SEVEN_TEMPLATE}.lean'],
                       capture_output=True, text=True, check=True).stdout
    a = t.index('def F (x : Fin 7 → Bool)'); head, tail = t[:a], t[a:]
    tail = tail[:tail.index('theorem tbl : ')]
    def rep(old, new, count):
        nonlocal tail
        assert tail.count(old) == count, (old, tail.count(old)); tail = tail.replace(old, new)
    rep('searchN 0 8 ', f'searchN 0 {k} ', 2)
    rep('9 < binaryCost gs', f'{n} < binaryCost gs', 2)
    rep('run_of_build t 9 _', f'run_of_build t {n} _', 1)
    rep("ht' hD 8 (inputs.map", f"ht' hD {k} (inputs.map", 1)
    rep('ws.length ≤ 8 + 2', f'ws.length ≤ {k} + 2', 2)
    rep('root 0 8 3 rowsN = false := root_split 0 8 3 rowsN root_goal pr', f'root 0 {k} {e} rowsN = false := root_split 0 {k} {e} rowsN root_goal pr', 1)
    rep('have e : 8 + 2 - rowsN.length = 3 := by decide', f'have e : {k} + 2 - rowsN.length = {e} := by decide', 1)
    w64 = lambda v: [(v >> sft) & (2 ** 64 - 1) for sft in (192, 128, 64, 0)]
    blk = ''
    for j, v in enumerate(rows): blk += f'def r{j} : W := (' + ' ++ '.join(f'0x{x:x}#64' for x in w64(v)) + ' : BitVec 256)\n'
    blk += 'def rows : List W := [r0, r1, r2, r3, r4, r5, r6]\n'
    for j, v in enumerate(rows):
        x = w64(v); blk += f'def n{j} : ℕ := (((0x{x[0]:x} * 2 ^ 64 + 0x{x[1]:x}) * 2 ^ 64 + 0x{x[2]:x}) * 2 ^ 64 + 0x{x[3]:x})\n'
    i0 = tail.index('def r0 : W := '); i1 = tail.index('def rowsN : List ℕ := ')
    tail = tail[:i0] + blk + tail[i1:]
    so = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
    cuts = list(range(0, slices * slice_len, slice_len)); last = cuts[-1] + slice_len
    ch = f'def kR : List (ℕ × List ℕ) := kidsRoot {e} rowsN\n\n'
    ch += so + f'theorem qr_{last} : anyK (node 0 {k}) (List.drop {last} kR) = false := by\n  decide +kernel\n'
    nxt = last
    for cc in reversed(cuts):
        ch += so + f'theorem cr_{cc} : anyK (node 0 {k}) (List.take {nxt - cc} (List.drop {cc} kR)) = false := by\n  decide +kernel\n'
        ch += f'theorem qr_{cc} : anyK (node 0 {k}) (List.drop {cc} kR) = false :=\n  chainK (node 0 {k}) kR {cc} {nxt - cc} {nxt} rfl cr_{cc} qr_{nxt}\n'
        nxt = cc
    ch += f'theorem pr : anyK (node 0 {k}) kR = false := startK _ _ qr_0\n\n'
    i0 = tail.index('def kR : List (ℕ × List ℕ) := kidsRoot 3 rowsN'); i1 = tail.index('theorem root_goal : ')
    tail = tail[:i0] + ch + tail[i1:]
    T_OLD = '18446457079683149824 * 2 ^ 64 + 17207128276275822592'
    assert tail.count(T_OLD) == 1; tail = tail.replace(T_OLD, f'{T >> 64} * 2 ^ 64 + {T & (2 ** 64 - 1)}')
    assert head.startswith('import PEqualNP.Defs\n'); head = head[len('import PEqualNP.Defs\n'):].lstrip('\n')
    text = (head + tail).replace('PEqualNP.Outside.' + SEVEN_TEMPLATE, ns7).rstrip() + f'\n\nend {ns7}\n'
    return text

def build_native(step, tmpl, n, T, log=print, kind='value', lo=7, hi=10):
    """The native route for an increasing seven-input function: the least AND/OR circuit in sight (m gates, lo..hi),
    and the bound "at least m two-input gates" by the seven-input search of V_meta_104664__k10.  The file is compiled
    here: if a smaller circuit exists, the search inside Lean finds it and the file is not kept; a smaller circuit is
    then looked for with more time, once, and after that a second sample of pairs is tried, once.
    Returns (text, facts) or None."""
    if n != 7 or not is_mono(n, T): log('not an increasing seven-input function: not the native route'); return None
    t0 = time.time()
    # (measured on 45 merged rows, three searches side by side: a circuit of 10 gates in 0 to 17 seconds, mostly under
    # 2; one of 9 gates in 0 to 20; "none of 8 gates" settled in about 10, "none of 9" never within a minute)
    secs = float(os.environ.get('GEN7V_SECS7', '30')); low = float(os.environ.get('GEN7V_SECS3', '20'))
    def sat(kk, limit):
        # (the solver's preset for instances that have a solution: a circuit of 10 gates in 17 seconds instead of 45)
        keep = os.environ.get('CADICAL_ARGS'); os.environ['CADICAL_ARGS'] = '--sat'
        try: return mono_at(n, kk, T, limit)
        finally:
            if keep is None: os.environ.pop('CADICAL_ARGS', None)
            else: os.environ['CADICAL_ARGS'] = keep
    def descend(w, start, limit):
        for kk in range(start, lo - 1, -1):                 # smaller sizes while one is found
            r = sat(kk, limit)
            if not isinstance(r, tuple): break
            w = r
        return w
    w = sat(hi, secs)
    if not isinstance(w, tuple): log(f'no AND/OR circuit of {hi} gates found: not the native route'); return None
    w = descend(w, hi - 1, low)
    work = f'{S}/val/work'; os.makedirs(work, exist_ok=True)
    env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
    lock = ['flock', os.environ['GEN7V_LOCK']] if os.environ.get('GEN7V_LOCK') else []
    seed = 1; looked = False
    for attempt in range(3):
        gates, outw = w; m = len(gates)
        if m >= int(os.environ.get('GEN7V_TABLE_FROM', '10')):
            # 10 gates and more: the table engine.  Measured here on merged rows: its file compiles in 23 seconds at
            # 8 to 10 gates, 35 at 11, 130 at 12 (7.5 GB); the pair search takes 10 seconds at 8 gates, 13 at 9,
            # 35 to 115 at 10, and does not fit in the memory at 11.
            r = build_table(step, tmpl, n, T, w, log, kind)
            if r: return r
            if m > 10:
                if not looked and m - 1 >= lo:
                    looked = True
                    r = sat(m - 1, 60)
                    if isinstance(r, tuple): w = descend(r, m - 2, low); continue
                break
        assert all(run(gates, outw, n, x) == (T >> x) & 1 for x in range(1 << n))
        name, ns, fn0, tail = ends(kind, step, n, T, m, gates, outw, tmpl); ns7 = ns + '.Seven'
        blk = seven_block(ns7, T, m, seed, int(os.environ.get('GEN7V_SLICE', '6')), int(os.environ.get('GEN7V_SLICES', '64')))
        if blk is None: log('two inputs look alike on the sample'); return None
        out = ['import PEqualNP.Defs', '',
               f'-- The lower bound is the proof text of the merged {SEVEN_TEMPLATE} (huangx19, pull request 105781, same',
               f'-- repository, Apache-2.0), itself the search of L_meta_36404 (Ming-Chih Kao, pull request 46159) at seven',
               '-- inputs, here in the namespace Seven: a search over 128 pairs (true point, false point), evaluated by the',
               f'-- kernel, shows that every AND/OR/NOT circuit for the function has at least {m} two-input gates.  Only the data',
               '-- of this function (the pairs, the depth, the slices and the circuit of the claimed size) was computed anew.', '',
               blk,
               f'namespace {ns}',
               'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity', '',
               fn0, '',
               f'theorem bridge0 : ∀ x : Fin {n} → Bool, fn0 x = Seven.F x := by', '  intro x; rfl', '',
               f'theorem lower_0 : ∀ t : ℕ, HasCircuitSize {n} fn0 t → {m} ≤ t := by',
               '  rintro t ⟨C, hfan, hsize, heval⟩',
               '  have hleg : ∀ g ∈ C.gates, Seven.legal g := by',
               '    intro g hg',
               '    obtain ⟨hop, hlen⟩ := hfan g hg',
               '    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop',
               '    exact ⟨hop, hlen⟩',
               '  have hb := Seven.bound C.gates C.output hleg (fun x => (heval x).trans (bridge0 x))',
               '  have hle : Seven.binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _',
               '  have hsz : C.size = C.gates.length := rfl',
               '  omega', '',
               ] + tail
        text = '\n'.join(out)
        path = f'{work}/{name}.lean'; open(path, 'w').write(text)
        c = subprocess.run(lock + ['python3', '/home/user/pequalnp-proofs/generator/onenot8k/compile_capped.py', path, '12.5', os.environ.get('GEN7V_CSECS', '600')], capture_output=True, text=True, env=env)
        last = (c.stdout.strip().split('\n') or [''])[-1]
        log(f'native search, {m} gates, seed {seed}: {last}')
        if c.returncode == 0:
            return text, dict(k=m, drops=0, base=(7, m), info='seven-input search', compiled=last, secs=round(time.time() - t0))
        try: took = float(last.split()[2])
        except Exception: took = 0
        if ' over' in last or took > 120: break            # too large for this machine (or far too slow): no second try
        if not looked and m - 1 >= lo:
            # the search inside Lean found a derivation: is there a smaller circuit after all?
            looked = True
            r = sat(m - 1, 60)
            if isinstance(r, tuple): w = descend(r, m - 2, low); continue
        if seed == 1: seed = 2; continue                          # or the sample of pairs was too weak: another one
        break
    if len(w[0]) < int(os.environ.get('GEN7V_TABLE_FROM', '10')):
        r = build_table(step, tmpl, n, T, w, log, kind)          # a last try by the other engine
        if r: return r
    log('the native file does not compile: not settled this way'); return None

TAB_TEMPLATE = 'V_meta_105762__k11'
def tab_block(nst, T, m):
    """A lower bound for an increasing seven-input function by the table engine of the merged V_meta_105762__k11
    (jascal, pull request 105956, same repository, Apache-2.0), the seven-input form of L_meta_39269 (Ming-Chih Kao;
    its header names the search engine of L_meta_1673 by Trey Kind and the root of L-meta-15028 by edmoreno): every
    AND/OR/NOT circuit of fan-in two for the function has at least m gates (theorem lowerV).  The text is that
    proof's, in the namespace nst, up to its section `sevenin`; only the data of the function is computed here:

      rows    the 128 inputs; then every pair (x true, x with one input switched off false), grouped by x, a blank
              row after each group; then the same pairs grouped by the false point
      masks   for each input, the rows that go when it is fixed to false, and when it is fixed to true
      root    the bound m in place of the template's 11 (m slices of twelve checks each)
    Returns the text, or None when the method does not apply."""
    n = 7; f = lambda x: T >> x & 1; V = list(range(n))
    tr = [x for x in range(128) if f(x)]
    mint = [x for x in tr if all(not f(x ^ (1 << j)) for j in V if x >> j & 1)]
    if any(bin(x).count('1') < 2 for x in mint): return None        # (a least true point with one input: f_bit's shape)
    pairs = set((x, x ^ (1 << v)) for x in tr for v in V if x >> v & 1 and not f(x ^ (1 << v)))
    xs = sorted(set(x for x, _ in pairs)); ys = sorted(set(y for _, y in pairs))
    rows = [(x, 0, 'f') for x in range(128)]; segsX = []; segsY = []
    for x in xs:
        st = len(rows) - 1 if not segsX else segsX[-1][1]
        for y in ys:
            if (x, y) in pairs: rows.append((x, y, 'p'))
        rows.append((0, 0, 'h')); segsX.append((st, len(rows) - 1))
    for y in ys:
        st = segsX[-1][1] if not segsY else segsY[-1][1]
        for x in xs:
            if (x, y) in pairs: rows.append((x, y, 'p'))
        rows.append((0, 0, 'h')); segsY.append((st, len(rows) - 1))
    NN = len(rows)
    AA = sum(1 << i for i, r in enumerate(rows) if r[2] == 'p')
    HX = sum(1 << e for _, e in segsX); HY = sum(1 << e for _, e in segsY)
    raw = [sum(((r[0] >> v & 1) << i) | ((r[1] >> v & 1) << (NN + i)) for i, r in enumerate(rows)) for v in V]
    TG = sum(1 << i for i, r in enumerate(rows) if (r[2] == 'p') or (r[2] == 'f' and f(r[0])))
    cut = [sum(1 << i for i, r in enumerate(rows) if (r[2] == 'f' and r[0] >> v & 1) or (r[2] == 'p' and (r[0] >> v & 1 or r[1] >> v & 1))) for v in V]
    cut += [sum(1 << i for i, r in enumerate(rows) if r[2] == 'f' or (r[2] == 'p' and not r[1] >> v & 1)) for v in V]
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{TAB_TEMPLATE}.lean'],
                       capture_output=True, text=True, check=True).stdout
    def sub_line(prefix, new, count=1):
        nonlocal t
        lines = t.split('\n'); c = 0
        for i, l in enumerate(lines):
            if l.startswith(prefix): lines[i] = new; c += 1
        assert c == count, (prefix, c)
        t = '\n'.join(lines)
    vals = [AA, HX, HY] + raw + [TG] + cut
    for k, v in enumerate(vals): sub_line(f'def bigNat_{k} : Nat := ', f'def bigNat_{k} : Nat := {hex(v)}')
    sub_line('def NN : Nat := ', f'def NN : Nat := {NN}')
    fmt = lambda L: '[' + ', '.join(f'({a}, {b})' for a, b in L) + ']'
    sub_line('def segsX : List (ℕ × ℕ) := ', 'def segsX : List (ℕ × ℕ) := ' + fmt(segsX))
    sub_line('def segsY : List (ℕ × ℕ) := ', 'def segsY : List (ℕ × ℕ) := ' + fmt(segsY))
    # the root block: the template's, for the bound m
    so = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
    i0 = t.index(so + 'theorem root_0_0 : '); i1 = t.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit')
    old = t[i0:i1]
    masks = re.findall(r'theorem root_0_\d+ : chk \[\] rt 0 10 0 (0x[0-9a-f]+) ([01]) = false := by decide \+kernel', old)
    assert len(masks) == 12 and old.count('theorem root_') == 132, (len(masks), old.count('theorem root_'))
    assert 'lemma iroot : Imp [] 0 11 := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  interval_cases t\n' in old
    blk = ''
    for q in range(m):
        for j, (mk, fl) in enumerate(masks):
            blk += so + f'theorem root_{q}_{j} : chk [] rt 0 {m - 1} {q} {mk} {fl} = false := by decide +kernel\n'
    blk += f'lemma iroot : Imp [] 0 {m} := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  interval_cases t\n'
    ml = '[' + ', '.join(f'({mk}, {fl})' for mk, fl in masks) + ']'
    for q in range(m):
        blk += f'  · refine ⟨{ml}, by decide +kernel, fun p hp => ?_⟩\n'
        blk += '    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp\n'
        blk += '    rcases hp with ' + ' | '.join(['rfl'] * len(masks)) + '\n'
        blk += ''.join(f'    · exact root_{q}_{j}\n' for j in range(len(masks)))
    blk = blk.rstrip('\n') + ')\n'
    assert old.rstrip().endswith('exact root_10_11)'), old.rstrip()[-40:]
    t = t[:i0] + blk + t[i1:]
    # the function as an OR of its least true points, and the same over the rows
    fx = ' || '.join('(' + ' && '.join(f'x {v}' for v in V if x >> v & 1) + ')' for x in mint)
    ef = ' ||| '.join('(' + ' &&& '.join(f'rawP.getD {v} 0' for v in V if x >> v & 1) + ')' for x in mint)
    sub_line('def f (x : Fin 7 → Bool) : Bool := ', f'def f (x : Fin 7 → Bool) : Bool := {fx}')
    sub_line('def EF : ℕ := ', f'def EF : ℕ := {ef}')
    T_OLD = '340282366920917829876233478198903439360'
    # the block ends after lowerV: the circuit of the claimed size and the statement are the caller's
    i0 = t.index('def witness : Circuit :=\n'); i1 = t.index('theorem target_eq : ')
    t = t[:i0] + t[i1:]
    i0 = t.index('theorem upperV : '); i1 = t.index('end sevenin')
    t = t[:i0] + t[i1:]
    t = t[:t.index('end PEqualNP.Outside.' + TAB_TEMPLATE) + len('end PEqualNP.Outside.' + TAB_TEMPLATE)] + '\n'
    assert t.count(T_OLD) == 2, t.count(T_OLD); t = t.replace(T_OLD, str(T))
    def rep(old_, new_, count):
        nonlocal t
        assert t.count(old_) == count, (old_, t.count(old_)); t = t.replace(old_, new_)
    rep('theorem lowerV (t : ℕ) (h : HasCircuitSize 7 target t) : 11 ≤ t := by', f'theorem lowerV (t : ℕ) (h : HasCircuitSize 7 target t) : {m} ≤ t := by', 1)
    rep('  have hge : 11 ≤ gates.length := by', f'  have hge : {m} ≤ gates.length := by', 1)
    assert t.startswith('import PEqualNP.Defs\n'); t = t[len('import PEqualNP.Defs\n'):].lstrip('\n')
    # (the template also names its own structure X by the short form V_meta_105762__k11.X)
    assert nst.startswith('PEqualNP.Outside.')
    t = t.replace('PEqualNP.Outside.' + TAB_TEMPLATE, nst).replace(TAB_TEMPLATE + '.', nst[len('PEqualNP.Outside.'):] + '.')
    return t, dict(NN=NN, pairs=len(pairs))

def build_table(step, tmpl, n, T, w, log=print, kind='value'):
    """The table route for an increasing seven-input function with an AND/OR circuit w of m gates in hand: the bound
    "at least m gates" by tab_block.  The file is compiled here.  Returns (text, facts) or None."""
    t0 = time.time()
    gates, outw = w; m = len(gates)
    assert all(run(gates, outw, n, x) == (T >> x) & 1 for x in range(1 << n))
    name, ns, fn0, tail = ends(kind, step, n, T, m, gates, outw, tmpl); nst = ns + '.Tab'
    r = tab_block(nst, T, m)
    if r is None: log('a least true point with one input: not the table route'); return None
    blk, facts = r
    out = ['import PEqualNP.Defs', '',
           f'-- The lower bound is the proof text of the merged {TAB_TEMPLATE} (jascal, pull request 105956, same repository,',
           '-- Apache-2.0), here in the namespace Tab.  That proof is the seven-input form of L_meta_39269 (Ming-Chih Kao), whose',
           '-- header names its sources: the search engine of L_meta_1673 by Trey Kind and the root of L-meta-15028 by edmoreno.',
           f'-- Its search, run by the kernel, shows that every AND/OR/NOT circuit for the function has at least {m} gates.  Only',
           '-- the data of this function (the rows, the masks, the bound and the circuit of the claimed size) was computed anew.', '',
           blk,
           f'namespace {ns}',
           'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity', '',
           fn0, '',
           f'theorem lower_0 : ∀ t : ℕ, HasCircuitSize {n} fn0 t → {m} ≤ t := fun t h => Tab.lowerV t h', '',
           ] + tail
    text = '\n'.join(out)
    work = f'{S}/val/work'; os.makedirs(work, exist_ok=True)
    path = f'{work}/{name}.lean'; open(path, 'w').write(text)
    env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
    lock = ['flock', os.environ['GEN7V_LOCK']] if os.environ.get('GEN7V_LOCK') else []
    c = subprocess.run(lock + ['python3', '/home/user/pequalnp-proofs/generator/onenot8k/compile_capped.py', path, '12.5', os.environ.get('GEN7V_CSECS', '600')], capture_output=True, text=True, env=env)
    last = (c.stdout.strip().split('\n') or [''])[-1]
    log(f'table search, {m} gates, {facts["NN"]} rows: {last}')
    if c.returncode == 0:
        return text, dict(k=m, drops=0, base=(7, m), info='seven-input table search', compiled=last, secs=round(time.time() - t0))
    return None

def build(step, tmpl, secs=300, log=print):
    kd = kind_of(tmpl)
    if not kd: log('not a row of this family'); return None
    kind, n, T = kd
    if n != 7: log('not seven inputs'); return None
    if kind == 'mono' and not is_mono(n, T): log('not an increasing function'); return None
    if any(essential_pair(n, T, i) is None for i in range(n)): log('the function ignores an input: not this method'); return None
    t0 = time.time()
    bound, cost, _ = best(n, T)
    log(f'chain bound {bound} ({round(time.time() - t0)} s)')
    # an increasing function: the seven-input search first (its file declares no type, so it needs no reader; it
    # settles sizes 7 to 10, where the chain below stops at about 8)
    native_done = False
    if os.environ.get('GEN7V_NATIVE', '1') == '1' and is_mono(n, T):
        native_done = True
        r7 = build_native(step, tmpl, n, T, log, kind, lo=max(7, bound), hi=int(os.environ.get('GEN7V_HI', '12')))
        if r7: return r7
    # the circuit: the bound itself must be reached
    # (a circuit of 7 or 8 gates, when there is one, is found within ten seconds; one of 9 gates took a minute)
    lim = float(os.environ.get('GEN7V_SECS', '20')) * (1 if bound <= 8 or is_mono(n, T) else 4.5)
    gates = (mono_at(n, bound, T, lim) if is_mono(n, T) and bound >= 2 else circuit_at(n, bound, T, lim)) if bound >= 1 else None
    if not isinstance(gates, tuple):
        # the chain's bound is not the size (or no circuit of that size was found in the time): the stronger route
        if os.environ.get('GEN7V_SIX', '1') == '1':
            r6 = build_six(step, tmpl, n, T, bound, secs, log, kind)
            if r6: return r6
        log(f'no circuit of {bound} gates' + (f' found in {int(lim)} seconds' if gates == 'timeout' else ': the chain bound is not the size') + '; not settled'); return None
    gates, outw = gates
    if len(gates) != bound: log('a smaller circuit than the bound?'); return None
    assert all(run(gates, outw, n, x) == (T >> x) & 1 for x in range(1 << n))
    k = bound
    # the chain
    chain = [(n, T)]; plans = []
    while True:
        nn, TT = chain[-1]; pl = best(nn, TT)[2]; plans.append(pl)
        if pl[0] != 'drop': break
        chain.append((nn - 1, pl[3]))
    d = len(chain) - 1; last = plans[-1]; nb, Tb = chain[-1]
    name, ns, fn0, tail = ends(kind, step, n, T, k, gates, outw, tmpl)
    out = ['import PEqualNP.Defs', 'import PEqualNP.Library.LRAT.LinkN2', '',
           f'-- The proof text is that of the merged {TEMPLATE_FILE} (Hemmurs, pull request 78209, same repository, Apache-2.0):',
           '-- a circuit of the claimed size, and for the lower bound a chain of restrictions, each fixing one input the',
           '-- function really reads (essential_drop: that removes at least one gate), down to a small function whose',
           '-- bound is a SAT refutation of the library formula, replayed by the library checker.  Only the data of this',
           '-- function (the circuit, the chain, the certificate) was computed anew.', '',
           f'namespace {ns}',
           'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN', '']
    for j, (nn, TT) in enumerate(chain):
        out.append(fn0 if j == 0 else f'def fn{j} (x : Fin {nn} → Bool) : Bool := ({TT} : ℕ).testBit (tableIndex x)')
    out += ['', template()]
    info = ''
    if last[0] == 'base':
        mb = last[1]
        body, info = base_block(nb, mb - 1, Tb, name, secs)
        if body is None: log('the last function of the chain: ' + info); return None
        body = re.sub(r'^(def c_\w+ : List Nat := \[)', r'set_option maxRecDepth 1000000 in\n\1', body, flags=re.M)
        body = re.sub(r'^(theorem )', r'set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n\1', body, flags=re.M)
        out += [f'def rows : List ℕ := [{",".join(str(r) for r in range(1 << nb))}]', '',
                f'def F : List (List ℕ) := enc2 {nb} {mb - 1} (rowFun {nb} fn{d}) rows', '', body,
                f'theorem lower_{d} : ∀ t : ℕ, HasCircuitSize {nb} fn{d} t → {mb} ≤ t :=',
                f'  size_of_unsat2 {nb} {mb - 1} fn{d} rows (by decide) unsat', '']
    else:
        mb = 0
        out += [f'theorem lower_{d} : ∀ t : ℕ, HasCircuitSize {nb} fn{d} t → 0 ≤ t :=', '  fun t _ => Nat.zero_le t', '']
    bnd = mb
    for j in range(d - 1, -1, -1):
        nn, TT = chain[j]; _, i, b, T2 = plans[j]
        x0, x1 = essential_pair(nn, TT, i); y0, y1 = two_values(nn - 1, T2)
        out += [f'theorem lower_{j} : ∀ t : ℕ, HasCircuitSize {nn} fn{j} t → {bnd + 1} ≤ t :=',
                f'  essential_drop ⟨{i}, by decide⟩ {"true" if b else "false"} fn{j} fn{j + 1}',
                '    (by decide)',
                f'    (rowVec {nn} {x0}) (rowVec {nn} {x1}) (by decide) (by decide)',
                f'    (rowVec {nn - 1} {y0}) (rowVec {nn - 1} {y1}) (by decide)',
                f'    {bnd} lower_{j + 1}', '']
        bnd += 1
    assert bnd == k
    out += tail
    return '\n'.join(out), dict(k=k, drops=d, base=(nb, mb), info=info, secs=round(time.time() - t0))

if __name__ == '__main__':
    step, tf, outp = sys.argv[1:4]
    secs = int(sys.argv[4]) if len(sys.argv) > 4 else 300
    r = build(step, open(tf).read().strip(), secs)
    if not r: sys.exit(1)
    open(outp, 'w').write(r[0]); print('written:', r[1]); print('VALUE', r[1]['k']); sys.exit(0)
