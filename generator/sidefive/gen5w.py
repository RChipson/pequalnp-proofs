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
    # The pairs with both cells in one row or one column first, then the others; GEN5W_PAIRS caps their number (the
    # merged V_meta_123890__k10 of the same engine keeps 128 of 156 that way and its search stays small).
    allp = [(a, b) for a in tr for b in fa]
    near = [p for p in allp if p[0][0] == p[1][0] or p[0][1] == p[1][1]]; far = [p for p in allp if p not in near]
    pairs = (near + far)[:max(len(near), int(os.environ.get('GEN5W_PAIRS', '128')))]
    # (every cell must stay among the rows: the ten inputs are told apart by them)
    for cell in tr + fa:
        if not any(cell in p for p in pairs): pairs.append(next(p for p in allp if cell in p))
    P = len(pairs)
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

NO_PAT = re.compile(r'¬ \(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ '
                    r'PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack 10 C ∧ C\.size ≤ (\d+) ∧ '
                    r'PEqualNP\.Represents\.Represents \(fun \(i : Fin 5\) \(j : Fin 5\) => Nat\.testBit (\d+) \(5 \* i\.val \+ j\.val\)\) C\)')

def render_no(step, stmt):
    """The row "Side-five table T: no AND/OR/NOT circuit of at most k gates ...", by the same text: its theorem
    no_smaller is that statement, with the cap k.  (text, facts), or None when the statement is not of this form.
    Whether a circuit of k gates exists is decided by Lean: if one does, the file does not compile."""
    m = NO_PAT.fullmatch(' '.join(stmt.split()))
    if not m: return None
    k, T = int(m.group(1)), int(m.group(2))
    V = k + 1
    dummy = ('(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ '
             'C.size ≤ @@VALUE@@ ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit %d (5 * i.val + j.val)) C) ∧ True' % T)
    r = render('L-meta-0', dummy, T, [('or', 0, 1)] * V, 0)
    if r is None: return None
    t, facts = r
    vname = f'V_meta_0__k{V}'; name = step.replace('-', '_')
    i0 = t.index('def wit : PEqualNP.CircuitLowerBounds.Circuit := '); i1 = t.index('theorem no_smaller : ', i0)
    t = t[:i0] + t[i1:]
    i0 = t.index(f'end PEqualNP.Outside.{vname}')
    t = t[:i0] + f'end PEqualNP.Outside.{vname}\n\ntheorem PEqualNP.Outside.{vname} : (\n{stmt.strip()}\n) :=\n  PEqualNP.Outside.{vname}.no_smaller\n'
    t = t.replace(vname, name)
    t = t.replace('and the circuit of the claimed size) was computed anew.', 'of this row) was computed anew; the row is its theorem no_smaller.')
    return t, dict(cap=k, table=T, pairs=facts['pairs'])

TEMPLATE_B = 'V_meta_123890__k10'; TB_OLD = '16096385'; CB_OLD = 9
def render_b(step, tmpl, T, gates, outw):
    """The same data in the proof text of the merged V_meta_123890__k10 (aenkod, pull request 133210, same
    repository, Apache-2.0): the same kind of search with a first level of the root list expanded, which stays
    small at a cap of 9 (a value of 10), where the text of V_meta_123633__k9 runs out of memory here."""
    V = len(gates); c = V - 1
    name = f'V_{step[2:].replace("-", "_")}__k{V}'
    cells = [(u, v) for u in range(5) for v in range(5)]
    tr = [x for x in cells if T >> (5 * x[0] + x[1]) & 1]; fa = [x for x in cells if x not in tr]
    if not tr or not fa: return None
    allp = [(a, b) for a in tr for b in fa]
    near = [p for p in allp if p[0][0] == p[1][0] or p[0][1] == p[1][1]]; far = [p for p in allp if p not in near]
    pairs = (near + far)[:max(len(near), int(os.environ.get('GEN5W_PAIRS', '128')))]
    for cell in tr + fa:
        if not any(cell in p for p in pairs): pairs.append(next(p for p in allp if cell in p))
    P = len(pairs)
    rows = [a for a, _ in pairs] + [b for _, b in pairs]
    inp = lambda i, cell: (cell[0] == i) if i < 5 else (cell[1] == i - 5)
    beh = [sum(1 << r for r, cell in enumerate(rows) if inp(i, cell)) for i in range(10)]
    if len(set(beh)) < 10 or 0 in beh or (2 ** (2 * P) - 1) in beh: return None
    M60 = 2 ** P - 1; M2 = 2 ** (2 * P) - 1
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{TEMPLATE_B}.lean'],
                       capture_output=True, text=True, check=True).stdout
    def sub_line(prefix, new, count=1):
        nonlocal t
        lines = t.split('\n'); n = 0
        for i, l in enumerate(lines):
            if l.startswith(prefix): lines[i] = new; n += 1
        assert n == count, (prefix, n)
        t = '\n'.join(lines)
    sub_line('def P : ℕ := ', f'def P : ℕ := {P}')
    # (numerals of more than 20 digits are written as 64-bit words joined by shifts)
    sub_line('def M60 : ℕ := ', f'def M60 : ℕ := {big(M60)}')
    sub_line('def P60 : ℕ := ', f'def P60 : ℕ := {big(2 ** P)}')
    sub_line('def M2 : ℕ := ', f'def M2 : ℕ := {big(M2)}')
    sub_line('def NGOAL : ℕ := ', f'def NGOAL : ℕ := {big(M2 ^ M60)}')
    sub_line('def rows2P : List (Fin 5 × Fin 5) := ', 'def rows2P : List (Fin 5 × Fin 5) := [' + ','.join(f'({a},{b})' for a, b in rows) + ']')
    sub_line('def INP2P : List ℕ := ', 'def INP2P : List ℕ := [' + ', '.join(big(v) for v in beh) + ']')
    i0 = t.index('def wit_circuit : Circuit :=\n'); i1 = t.index('\n\ntheorem wit_gates', i0)
    gl = ', '.join(f'⟨.not, [{a}]⟩' if op == 'not' else f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in gates)
    t = t[:i0] + f'def wit_circuit : Circuit :=\n  ⟨[{gl}], {outw}⟩' + t[i1:]
    old = '  rcases hg with ' + ' | '.join(['rfl'] * (CB_OLD + 1)) + ' <;> exact ⟨by simp, by simp⟩'
    assert t.count(old) == 1; t = t.replace(old, '  rcases hg with ' + ' | '.join(['rfl'] * V) + ' <;> exact ⟨by simp, by simp⟩')
    i0 = t.index(f'theorem PEqualNP.Outside.{TEMPLATE_B} : '); i1 = t.index(' :=\n  ⟨⟨PEqualNP.Outside.', i0)
    stmt = str(V).join(tmpl.strip().split('@@VALUE@@'))
    t = t[:i0] + f'theorem PEqualNP.Outside.{TEMPLATE_B} : (\n{stmt}\n)' + t[i1:]
    # the expanded root list checked in slices of N (the template has two: 130 and the rest; smaller slices keep
    # each kernel evaluation, and with it the memory, small)
    N = int(os.environ.get('GEN5W_SLICE', '30')); m = int(os.environ.get('GEN5W_SLICES', '14'))
    i0 = t.index('set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in noncomputable def p0_w : ')
    i1 = t.index('lemma roots_ok : ROOTS.all', i0)
    so = 'set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in '
    F = f'(fun c => !nopt {CB_OLD - 1} c)'
    blk = ''
    for i in range(m):
        prev = '()' if i == 0 else f'p{i - 1}_w.1'
        blk += so + f'noncomputable def p{i}_w : {{_u : Unit // ((R1.drop {i * N}).take {N}).all {F} = true}} := ⟨{prev}, by decide +kernel⟩\n'
        blk += f'lemma p{i} : ((R1.drop {i * N}).take {N}).all {F} = true := p{i}_w.2\n'
    blk += so + f'noncomputable def p{m}_w : {{_u : Unit // (R1.drop {m * N}).all {F} = true}} := ⟨p{m - 1}_w.1, by decide +kernel⟩\n'
    blk += f'lemma tail_{m} : (R1.drop {m * N}).all {F} = true := p{m}_w.2\n'
    for i in range(m - 1, 0, -1):
        blk += f'lemma tail_{i} : (R1.drop {i * N}).all {F} = true := all_next R1 {F} {i * N} {N} p{i} tail_{i + 1}\n'
    blk += f'lemma leaf_ok : R1.all {F} = true := all_first R1 {F} {N} (by simpa using p0) tail_1\n'
    t = t[:i0] + blk + t[i1:]
    def rep(old, new, least=1):
        nonlocal t
        assert t.count(old) >= least, (old, t.count(old)); t = t.replace(old, new)
    o = CB_OLD
    rep(f'({o} + 1)', f'({c} + 1)', 3)
    rep(f'Nat.beq l.length {o} then', f'Nat.beq l.length {c} then')
    rep(f'expand {o - 1} ROOTS', f'expand {c - 1} ROOTS')
    rep(f'nopt {o - 1} c', f'nopt {c - 1} c', 5)
    rep(f'expand_refute {o - 2} ROOTS', f'expand_refute {c - 2} ROOTS')
    rep(f'nopt {o} l', f'nopt {c} l')
    rep(f'M60 {o} l.toFinset', f'M60 {c} l.toFinset', 2)
    rep(f'nopt_complete {o} l', f'nopt_complete {c} l')
    rep(f'(hs : C.size ≤ {o})', f'(hs : C.size ≤ {c})')
    rep(f'l.length ≤ {o} + 1', f'l.length ≤ {c} + 1')
    rep(f'have hno : ¬ C.size ≤ {o} := fun hs', f'have hno : ¬ C.size ≤ {c} := fun hs')
    assert t.count(TB_OLD) >= 3; t = t.replace(TB_OLD, str(T))
    t = t.replace(TEMPLATE_B, name)
    note = ('-- The proof text is that of the merged ' + TEMPLATE_B + ' (aenkod, pull request 133210, same repository,\n'
            '-- Apache-2.0); only the data of this table (the pairs of cells, the ten input words, the cap of the search\n'
            '-- and the circuit of the claimed size) was computed anew.\n')
    t = t.replace('import PEqualNP.Defs\n', 'import PEqualNP.Defs\n\n' + note, 1)
    return t, dict(k=V, table=T, pairs=P, text='B')

def build(step, tmpl, vmax, secs=60, log=print):
    T = parse(tmpl)
    if T is None: return 3, 'not a row of this family'
    q = circuit(T, vmax, secs, log)
    if q is None: return 1, f'no circuit of {min(vmax, TOP)} gates found in the time'
    # (GEN5W_TEXT=B, or a value of 10 and more: the text of V_meta_123890__k10)
    useb = os.environ.get('GEN5W_TEXT') == 'B' or len(q[0]) >= 10
    r = (render_b if useb else render)(step, tmpl, T, q[0], q[1])
    if r is None: return 1, 'a constant table, or two inputs alike on the cells'
    return 0, r

if __name__ == '__main__':
    if sys.argv[1] == '--no':
        # python3 gen5w.py --no <step id> <statement file> <out.lean>: a "no circuit of at most k gates" row
        r = render_no(sys.argv[2], open(sys.argv[3]).read())
        if r is None: print('not a row of this family'); sys.exit(3)
        open(sys.argv[4], 'w').write(r[0]); print('written (no circuit; the search of V_meta_123633__k9):', r[1]); sys.exit(0)
    step, tf, out, vmax = sys.argv[1:5]; secs = int(sys.argv[5]) if len(sys.argv) > 5 else 60
    code, r = build(step, open(tf).read(), int(vmax), secs)
    if code: print(r); sys.exit(code)
    open(out, 'w').write(r[0]); print('written:', r[1]); print('VALUE', r[1]['k']); sys.exit(0)
