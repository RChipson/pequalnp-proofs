#!/usr/bin/env python3
"""Value rows "On one active row and one active column, table T needs exactly VALUE AND/OR/NOT gates of fan-in at
most two":

  (∃ C, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ V ∧ Represents (5 by 5 table T) C) ∧
  (∀ C, FanInTwo C → NestedCover.ReadsBack 10 C → Represents (5 by 5 table T) C → V ≤ C.size)

The proof text is that of the merged V_meta_123633__k9 (Caliko06, pull request 133204, same repository,
Apache-2.0): a circuit of V gates replayed by the kernel, and for the lower bound a search, run by the kernel, over
all pairs (true cell, false cell) of the table, which finds no circuit of V - 1 gates (NOT gates counted).  Only
the data of the table changes; this program computes it:

  pairs     every (true cell, false cell); the rows are the true cells of the pairs, then the false cells
  inputs    the ten input wires (five row marks, five column marks) read off those rows, as numbers
  circuit   a circuit with the fewest gates the solver finds (V gates)
  cap       V - 1 in the search and in the root list

Whether V - 1 gates really do not suffice is decided by Lean when the file is compiled: if a smaller circuit
exists the search finds it and the file does not compile.

  python3 gen5w.py <step id> <template file> <out.lean> <value_max> [seconds per solver call, default 60]
Prints `VALUE V` and writes the file (exit 0); exit 1: no circuit found; exit 3: not such a row."""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gen5c
TOP = int(os.environ.get('GEN5W_TOP', '9'))
TEMPLATE = 'V_meta_123633__k9'; T_OLD = '9673793'; C_OLD = 8; V_OLD = 9
G = 'PEqualNP.CircuitLowerBounds.GateOp.'

PAT = re.compile(r'\(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ '
                 r'PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack 10 C ∧ C\.size ≤ @@VALUE@@ ∧ '
                 r'PEqualNP\.Represents\.Represents \(fun \(i : Fin 5\) \(j : Fin 5\) => Nat\.testBit (\d+) \(5 \* i\.val \+ j\.val\)\) C\) ∧ '
                 r'\(∀ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C → '
                 r'PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack 10 C → '
                 r'PEqualNP\.Represents\.Represents \(fun \(i : Fin 5\) \(j : Fin 5\) => Nat\.testBit \1 \(5 \* i\.val \+ j\.val\)\) C → '
                 r'@@VALUE@@ ≤ C\.size\)')

def parse(tmpl):
    m = PAT.fullmatch(' '.join(tmpl.split()))
    return int(m.group(1)) if m else None

def template():
    return subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{TEMPLATE}.lean'],
                          capture_output=True, text=True, check=True).stdout

def big(v):
    # (a numeral of more than 20 digits is refused: 64-bit words joined by shifts, as in the template)
    words = []
    while True:
        words.append(v & (2 ** 64 - 1)); v >>= 64
        if v == 0: break
    words.reverse(); e = hex(words[0])
    for w in words[1:]: e = f'Nat.lor (Nat.shiftLeft ({e}) 64) {hex(w)}'
    return e

def circuit(T, vmax, secs=60, log=print):
    """(gates, output wire) with the fewest gates found: from vmax down while the solver finds one."""
    # (measured on the first tables, four searches side by side: a circuit of 9 gates in 27 to 48 seconds, one of
    # 10 gates in 105; the solver's preset for instances that have a solution halves the time)
    best = None
    keep = os.environ.get('CADICAL_ARGS'); os.environ['CADICAL_ARGS'] = '--sat'
    try:
        # (a value of 10 does not compile here: the search with cap 9 went past 12 GB in five minutes.  So the
        # search for a circuit starts at 9 gates; a table with no circuit of 9 gates in the time is left alone.)
        for k in range(min(vmax, TOP), 1, -1):
            q = gen5c.notsearch(5, T, k, secs * 2.5 if best is None else secs * 1.5)
            if isinstance(q, tuple): best = q; continue
            break
    finally:
        if keep is None: os.environ.pop('CADICAL_ARGS', None)
        else: os.environ['CADICAL_ARGS'] = keep
    return best

def render(step, tmpl, T, gates, outw):
    V = len(gates); c = V - 1
    name = f'V_{step[2:].replace("-", "_")}__k{V}'
    cells = [(u, v) for u in range(5) for v in range(5)]
    tr = [x for x in cells if T >> (5 * x[0] + x[1]) & 1]; fa = [x for x in cells if x not in tr]
    if not tr or not fa: return None
    pairs = [(a, b) for a in tr for b in fa]; P = len(pairs)
    rows = [a for a, _ in pairs] + [b for _, b in pairs]
    inp = lambda i, cell: (cell[0] == i) if i < 5 else (cell[1] == i - 5)
    beh = [sum(1 << r for r, cell in enumerate(rows) if inp(i, cell)) for i in range(10)]
    if len(set(beh)) < 10 or 0 in beh or (2 ** (2 * P) - 1) in beh: return None
    M60 = 2 ** P - 1; M2 = 2 ** (2 * P) - 1
    vals = [M60, 2 ** P, M2, M2 ^ M60] + beh
    t = template()
    def sub_line(prefix, new, count=1):
        nonlocal t
        lines = t.split('\n'); n = 0
        for i, l in enumerate(lines):
            if l.startswith(prefix): lines[i] = new; n += 1
        assert n == count, (prefix, n)
        t = '\n'.join(lines)
    for k, v in enumerate(vals): sub_line(f'def bigNat_{k} : Nat := ', f'def bigNat_{k} : Nat := {big(v)}')
    sub_line('def P : ℕ := ', f'def P : ℕ := {P}')
    sub_line('def rows2P : List (Fin 5 × Fin 5) := ', 'def rows2P : List (Fin 5 × Fin 5) := [' + ','.join(f'({a},{b})' for a, b in rows) + ']')
    # the circuit of the claimed size
    gl = ', '.join(f'⟨{G}not, [{a}]⟩' if op == 'not' else f'⟨{G}{op}, [{a}, {b}]⟩' for op, a, b in gates)
    sub_line('def wit : PEqualNP.CircuitLowerBounds.Circuit := ', f'def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[{gl}], {outw}⟩')
    old = '  rcases hg with ' + ' | '.join(['rfl'] * V_OLD) + ' <;> simp'
    assert t.count(old) == 1; t = t.replace(old, '  rcases hg with ' + ' | '.join(['rfl'] * V) + ' <;> simp')
    # the posted statement, with the value, as the final theorem
    i0 = t.index(f'theorem PEqualNP.Outside.{TEMPLATE} : '); i1 = t.index(' :=\n  ⟨⟨PEqualNP.Outside.', i0)
    stmt = str(V).join(tmpl.strip().split('@@VALUE@@'))
    t = t[:i0] + f'theorem PEqualNP.Outside.{TEMPLATE} : (\n{stmt}\n)' + t[i1:]
    # the cap of the search (V - 1) and the size (V); each place of the template is named, with its count
    def rep(old, new, count):
        nonlocal t
        assert t.count(old) == count, (old, t.count(old)); t = t.replace(old, new)
    rep(f'({C_OLD} + 1)', f'({c} + 1)', 3)
    rep(f'Nat.beq l.length {C_OLD} then', f'Nat.beq l.length {c} then', 1)
    rep(f'nopt {C_OLD} l', f'nopt {c} l', 17)
    rep(f'live bopP uopP M60 {C_OLD} l.toFinset', f'live bopP uopP M60 {c} l.toFinset', 2)
    rep(f'nopt_complete {C_OLD} l', f'nopt_complete {c} l', 1)
    rep(f'(hs : C.size ≤ {C_OLD})', f'(hs : C.size ≤ {c})', 1)
    rep(f'l.length ≤ {C_OLD} + 1', f'l.length ≤ {c} + 1', 1)
    rep(f'  C.size ≤ {C_OLD} ∧\n', f'  C.size ≤ {c} ∧\n', 1)
    rep(f'theorem wit_size : wit.size ≤ {V_OLD} := by', f'theorem wit_size : wit.size ≤ {V} := by', 1)
    assert t.count(T_OLD) >= 4; t = t.replace(T_OLD, str(T))
    t = t.replace(TEMPLATE, name)
    note = ('-- The proof text is that of the merged ' + TEMPLATE + ' (Caliko06, pull request 133204, same repository,\n'
            '-- Apache-2.0); only the data of this table (the pairs of cells, the ten input words, the cap of the search\n'
            '-- and the circuit of the claimed size) was computed anew.\n')
    t = t.replace('import PEqualNP.Defs\n', 'import PEqualNP.Defs\n\n' + note, 1)
    return t, dict(k=V, table=T, pairs=P)

def build(step, tmpl, vmax, secs=60, log=print):
    T = parse(tmpl)
    if T is None: return 3, 'not a row of this family'
    q = circuit(T, vmax, secs, log)
    if q is None: return 1, f'no circuit of {min(vmax, TOP)} gates found in the time'
    r = render(step, tmpl, T, q[0], q[1])
    if r is None: return 1, 'a constant table, or two inputs alike on the cells'
    return 0, r

if __name__ == '__main__':
    step, tf, out, vmax = sys.argv[1:5]; secs = int(sys.argv[5]) if len(sys.argv) > 5 else 60
    code, r = build(step, open(tf).read(), int(vmax), secs)
    if code: print(r); sys.exit(code)
    open(out, 'w').write(r[0]); print('written:', r[1]); print('VALUE', r[1]['k']); sys.exit(0)
