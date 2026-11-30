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

  python3 gen7v.py <step id> <template file> <out.lean> [seconds]
Prints `VALUE k` and writes the file (exit 0); exit 1: not settled; exit 2: not such a row."""
import itertools, os, re, subprocess, sys, time
from pysat.solvers import Cadical153
HERE = os.path.dirname(os.path.abspath(__file__))
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
TEMPLATE_FILE = 'V_meta_77436__k8'
PAT = re.compile(r'PEqualNP\.MetaComplexity\.HasCircuitSize (\d+) \(fun x : Fin \1 → Bool => \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) @@VALUE@@')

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

def build(step, tmpl, secs=300, log=print):
    m = PAT.search(tmpl)
    if not m or tmpl.count('@@VALUE@@') != 2: log('not a row of this family'); return None
    n, T = int(m.group(1)), int(m.group(2))
    if n != 7: log('not seven inputs'); return None
    if any(essential_pair(n, T, i) is None for i in range(n)): log('the function ignores an input: not this method'); return None
    t0 = time.time()
    bound, cost, _ = best(n, T)
    log(f'chain bound {bound} ({round(time.time() - t0)} s)')
    # the circuit: the bound itself must be reached
    # (a circuit of 7 or 8 gates, when there is one, is found within ten seconds; one of 9 gates took a minute)
    lim = float(os.environ.get('GEN7V_SECS', '20')) * (1 if bound <= 8 else 4.5)
    gates = circuit_at(n, bound, T, lim) if bound >= 1 else None
    if gates == 'timeout': log(f'no circuit of {bound} gates found in {int(lim)} seconds: not settled'); return None
    if not gates: log(f'no circuit of {bound} gates: the chain bound is not the size; not settled'); return None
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
    name = f'V_{step[2:].replace("-", "_")}__k{k}'
    ns = f'PEqualNP.Outside.{name}'
    out = ['import PEqualNP.Defs', 'import PEqualNP.Library.LRAT.LinkN2', '',
           f'-- The proof text is that of the merged {TEMPLATE_FILE} (Hemmurs, pull request 78209, same repository, Apache-2.0):',
           '-- a circuit of the claimed size, and for the lower bound a chain of restrictions, each fixing one input the',
           '-- function really reads (essential_drop: that removes at least one gate), down to a small function whose',
           '-- bound is a SAT refutation of the library formula, replayed by the library checker.  Only the data of this',
           '-- function (the circuit, the chain, the certificate) was computed anew.', '',
           f'namespace {ns}',
           'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN', '']
    for j, (nn, TT) in enumerate(chain):
        out.append(f'def fn{j} (x : Fin {nn} → Bool) : Bool := ({TT} : ℕ).testBit (tableIndex x)')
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
    G = {'and': 'GateOp.and', 'or': 'GateOp.or', 'not': 'GateOp.not'}
    wit = ', '.join(f'Gate.mk {G[op]} [{", ".join(map(str, a))}]' for op, a in gates)
    out += [f'def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [{wit}] {outw}', '',
            # (128 inputs: the kernel evaluates the circuit on each; the elaborator's own `decide` runs out of depth)
            'set_option maxRecDepth 1000000 in',
            f'theorem upper : HasCircuitSize {n} fn0 {k} :=', '  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩', '',
            f'end {ns}', '',
            f'theorem {ns} : ' + str(k).join(tmpl.split('@@VALUE@@')) + ' :=',
            f'  ⟨{ns}.upper, {ns}.lower_0⟩', '']
    return '\n'.join(out), dict(k=k, drops=d, base=(nb, mb), info=info, secs=round(time.time() - t0))

if __name__ == '__main__':
    step, tf, outp = sys.argv[1:4]
    secs = int(sys.argv[4]) if len(sys.argv) > 4 else 300
    r = build(step, open(tf).read().strip(), secs)
    if not r: sys.exit(1)
    open(outp, 'w').write(r[0]); print('written:', r[1]); print('VALUE', r[1]['k']); sys.exit(0)
