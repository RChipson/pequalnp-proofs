#!/usr/bin/env python3
"""Rows "Side-five table T: an AND/OR circuit (or AND/OR/NOT circuit) of at most k gates, fan-in two, earlier wires,
right on one row and one column":

  ∃ C, Monotone2 C (or FanInTwo C) ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ k ∧ Represents (5 by 5 table T) C

The search is the one used for the one-a-side promise rows (generator/encoder/rowrect2.py: rectangle-cover shapes
with exactly k gates, then k - 1 and k - 2, then any circuit of k gates); a circuit of AND and OR gates also answers
the AND/OR/NOT rows.  The file lists the circuit and the kernel replays it on the 25 inputs.

  python3 gen5c.py <step id> <statement file> <out.lean> [seconds per search, default 20]
Exit 0: file written.  1: no circuit found in the time (the row is not thereby shown false).  3: not such a row."""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'encoder')); sys.path.insert(0, os.path.join(HERE, '..', 'respond'))
import rowrect2
P = 'PEqualNP.CircuitLowerBounds'
PAT = re.compile(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.(Monotone2|FanInTwo) C ∧ '
                 r'PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack (\d+) C ∧ C\.size ≤ (\d+) ∧ '
                 r'PEqualNP\.Represents\.Represents \(fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => Nat\.testBit (\d+) \((\d+) \* i\.val \+ j\.val\)\) C')

def parse(stmt):
    # the same statement for tables of side 5 and of side 6 (and any other side): (kind, cap, table, side)
    m = PAT.fullmatch(' '.join(stmt.split()))
    if not m: return None
    n = int(m.group(4))
    if not (int(m.group(5)) == n == int(m.group(7)) and int(m.group(2)) == 2 * n and 2 <= n <= 8): return None
    return m.group(1), int(m.group(3)), int(m.group(6)), n

def _orplan(targets, limit=9):
    """The fewest OR gates that build every set in `targets` (frozensets over one side) from single wires, each gate
    the union of two sets already built: a list of (left, right) pairs in order, or None beyond `limit` gates."""
    targets = [t for t in set(targets) if len(t) > 1]
    if not targets: return []
    singles = {frozenset([x]) for t in targets for x in t}
    def useful(u): return any(u <= t for t in targets)
    budget = [300000]            # search steps in all: beyond that the plan is given up (the solver search follows)
    for depth in range(1, limit + 1):
        seen = set()
        def go(avail, plan):
            budget[0] -= 1
            if budget[0] < 0: return None
            missing = [t for t in targets if t not in avail]
            if not missing: return plan
            if len(plan) + len(missing) > depth: return None
            key = frozenset(avail)
            if (key, len(plan)) in seen: return None
            seen.add((key, len(plan)))
            av = sorted(avail, key=lambda z: (-len(z), sorted(z)))
            for i in range(len(av)):
                for j in range(i + 1, len(av)):
                    u = av[i] | av[j]
                    if u in avail or not useful(u): continue
                    r = go(avail | {u}, plan + [(av[i], av[j])])
                    if r is not None: return r
            return None
        r = go(frozenset(singles), [])
        if r is not None: return r
        if budget[0] < 0: return None
    return None

def plaincover(n, T, k):
    """A circuit of at most k gates built directly, without a solver: equal rows (or equal columns) are grouped into
    rectangles, the OR gates of their row sets and column sets are shared as far as possible, each rectangle is one
    AND, and the rectangles are joined by ORs.  A rectangle that takes every column (or every row) needs no AND on
    inputs with exactly one row and one column on.  Returns (gates, output wire, note) or None."""
    best = None
    for byrows in (True, False):
        groups = {}
        for a in range(n):
            pat = frozenset(b for b in range(n) if (T >> (n * a + b) & 1 if byrows else T >> (n * b + a) & 1))
            if pat: groups.setdefault(pat, set()).add(a)
        if not groups: continue
        rects = [(frozenset(A), B) if byrows else (B, frozenset(A)) for B, A in groups.items()]      # (rows, columns)
        full = frozenset(range(n))
        rp = _orplan([R for R, C in rects if C != full or True if R != full])
        cp = _orplan([C for R, C in rects if C != full and R != full] + [C for R, C in rects if R == full and C != full])
        if rp is None or cp is None: continue
        gates = []; wire = {}
        for x in range(n): wire[('r', frozenset([x]))] = x; wire[('c', frozenset([x]))] = n + x
        for side, plan in (('r', rp), ('c', cp)):
            for a, b in plan:
                gates.append(('or', wire[(side, a)], wire[(side, b)])); wire[(side, a | b)] = 2 * n + len(gates) - 1
        terms = []
        for R, C in rects:
            if C == full and R == full: return None            # the constant table: not handled here
            if C == full: terms.append(wire[('r', R)])
            elif R == full: terms.append(wire[('c', C)])
            else:
                gates.append(('and', wire[('r', R)], wire[('c', C)])); terms.append(2 * n + len(gates) - 1)
        out = terms[0]
        for t in terms[1:]:
            gates.append(('or', out, t)); out = 2 * n + len(gates) - 1
        if not gates: continue                                  # a single input wire: no gate to list
        if best is None or len(gates) < len(best[0]): best = (gates, out, f'{len(gates)} gates, {len(rects)} rectangles by {"rows" if byrows else "columns"}, built directly')
    if best is None or len(best[0]) > k: return None
    gates, out, note = best
    for u in range(n):                                          # replayed here before anything is written
        for v in range(n):
            w = [i == u for i in range(n)] + [j == v for j in range(n)]
            for op, a, b in gates: w.append((w[a] and w[b]) if op == 'and' else (w[a] or w[b]))
            assert w[out] == bool(T >> (n * u + v) & 1)
    return best

def notsearch(n, T, k, secs=20, seed=0):
    """An AND/OR/NOT circuit of exactly k gates (fan-in two; a NOT gate reads one wire) that is right on the n * n
    inputs with one row and one column on: (gates, output wire), or None (none exists) or 'timeout'."""
    import subprocess, tempfile
    N = 2 * n; cells = [(u, v) for u in range(n) for v in range(n)]; R = len(cells)
    inp = lambda j, r: (cells[r][0] == j) if j < n else (cells[r][1] == j - n)
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cl = []
    v = [[new() for _ in range(R)] for _ in range(k)]
    opA, opO, opN = [new() for _ in range(k)], [new() for _ in range(k)], [new() for _ in range(k)]
    sa, sb = [], []
    for g in range(k):
        cl += [[opA[g], opO[g], opN[g]], [-opA[g], -opO[g]], [-opA[g], -opN[g]], [-opO[g], -opN[g]]]
        W = N + g; a = [new() for _ in range(W)]; b = [new() for _ in range(W)]; sa.append(a); sb.append(b)
        cl += [a[:], b[:]]
        for i in range(W):
            for j in range(i + 1, W): cl += [[-a[i], -a[j]], [-b[i], -b[j]]]
        # two-input gates read two different wires, the lower one first; a NOT gate's second selector copies the first
        for i in range(W):
            for j in range(i + 1): cl.append([opN[g], -a[i], -b[j]])
            cl.append([-opN[g], -a[i], b[i]])
        A = [new() for _ in range(R)]; B = [new() for _ in range(R)]
        for j in range(W):
            for r in range(R):
                for sel, t in ((a[j], A[r]), (b[j], B[r])):
                    if j < N: cl.append([-sel, t] if inp(j, r) else [-sel, -t])
                    else: cl += [[-sel, -t, v[j - N][r]], [-sel, t, -v[j - N][r]]]
        for r in range(R):
            y, x, z = v[g][r], A[r], B[r]
            cl += [[-opA[g], y, -x, -z], [-opA[g], -y, x], [-opA[g], -y, z], [-opO[g], -y, x, z], [-opO[g], y, -x], [-opO[g], y, -z],
                   [-opN[g], y, x], [-opN[g], -y, -x]]
    for r, (u, w) in enumerate(cells): cl.append([v[k - 1][r] if T >> (n * u + w) & 1 else -v[k - 1][r]])
    for g in range(k - 1): cl.append([sa[h][N + g] for h in range(g + 1, k)] + [sb[h][N + g] for h in range(g + 1, k)])
    fd, path = tempfile.mkstemp(suffix='.cnf'); os.close(fd)
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    # (CADICAL_ARGS: extra solver options, e.g. --sat, the preset for instances expected to have a solution)
    try: r = subprocess.run(['cadical', '-q', '-t', str(int(secs)), '--seed=%d' % seed] + os.environ.get('CADICAL_ARGS', '').split() + [path], capture_output=True, text=True)
    finally: os.unlink(path)
    if r.returncode == 20: return None
    if r.returncode != 10: return 'timeout'
    model = {int(x) for line in r.stdout.split('\n') if line.startswith('v') for x in line.split()[1:] if int(x) > 0}
    gates = []
    for g in range(k):
        x = [j for j in range(N + g) if sa[g][j] in model][0]; y = [j for j in range(N + g) if sb[g][j] in model][0]
        gates.append(('not', x, x) if opN[g] in model else ('and' if opA[g] in model else 'or', x, y))
    for r, (u, w) in enumerate(cells):           # replayed here before anything is written
        ws = [inp(j, r) for j in range(N)]
        for op, x, y in gates: ws.append((not ws[x]) if op == 'not' else (ws[x] and ws[y]) if op == 'and' else (ws[x] or ws[y]))
        assert ws[-1] == bool(T >> (n * u + w) & 1)
    return gates, N + k - 1

def render(step, stmt, gates, outw, n=5):
    tag = step.replace('-', '_'); ns = f'PEqualNP.Outside.{tag}_aux'
    gl = ', '.join(f'⟨{P}.GateOp.not, [{a}]⟩' if op == 'not' else f'⟨{P}.GateOp.{op}, [{a}, {b}]⟩' for op, a, b in gates)
    rf = ' | '.join(['rfl'] * len(gates))
    return f'''import Mathlib
import PEqualNP.Defs

namespace {ns}

-- The circuit: wires 0 to {n - 1} are the rows, {n} to {2 * n - 1} the columns; the kernel replays it on the {n * n} inputs
-- with one row and one column on.
def wit : {P}.Circuit := ⟨[{gl}], {outw}⟩

end {ns}

theorem PEqualNP.Outside.{tag} : {stmt} := by
  refine ⟨{ns}.wit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [{ns}.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with {rf} <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide
  · decide +kernel
'''

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]; secs = float(sys.argv[4]) if len(sys.argv) > 4 else 20
    stmt = open(sf).read().strip()
    p = parse(stmt)
    if not p: print('not a row of this family'); sys.exit(3)
    kind, k, T, n = p
    if k < 1: print('a cap of 0 gates: not handled'); sys.exit(1)
    # a quick pass by default: the row's own cap only, at most four rectangles, a short search without a shape;
    # SIDE5_FULL=1 asks for the longer search of the promise rows
    # The likeliest number of rectangles first: the number of different non-empty rows (or columns, if fewer), which
    # is what the plain construction uses; then one fewer, then one more.
    rows_ = {tuple(T >> (n * u + v) & 1 for v in range(n)) for u in range(n)} - {tuple([0] * n)}
    cols_ = {tuple(T >> (n * u + v) & 1 for u in range(n)) for v in range(n)} - {tuple([0] * n)}
    q0 = max(1, min(len(rows_), len(cols_)))
    r = plaincover(n, T, k)
    if not r: r = (rowrect2.find(n, n, T, k, secs) if os.environ.get('SIDE5_FULL') else
         rowrect2.find(n, n, T, k, secs, ks=(k,), unshaped=2, qs=[q0, q0 - 1, q0 + 1, q0 - 2]))
    if not r and kind == 'FanInTwo':
        # the row allows NOT gates: a search with them (a circuit of AND and OR gates was not found)
        q = notsearch(n, T, k, max(secs, 15))
        if isinstance(q, tuple): r = (q[0], q[1], f'{k} gates with NOT')
        elif q is None: print(f'no AND/OR/NOT circuit of {k} gates exists (the opposite row is the true one)'); sys.exit(1)
    if not r: print(f'no circuit of at most {k} gates found in the time'); sys.exit(1)
    open(out, 'w').write(render(step, stmt, r[0], r[1], n)); print(r[2], 'for the cap', k, '|', kind); sys.exit(0)
