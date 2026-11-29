#!/usr/bin/env python3
"""Rows "Side-five table T: a program of at most k union and intersection gates over free one-sided sets".

The statement asks for a list of at most k gates (X, Y, intersection?) that reaches the set of cells of the 5 by 5
table T, starting from the sets "all cells whose row is in a" and "all cells whose column is in a" (free, any a).
A SAT search looks for such a program with exactly k gates; the file lists the gates, shows step by step that every
operand is available, and checks on all 25 cells that the last gate is the table (one kernel evaluation).

  python3 gen5.py <step id> <statement file> <out.lean> [seconds]
Exit 0: file written.  1: no program of k gates (the opposite row is the true one).  3: not such a row."""
import os, re, subprocess, sys, tempfile

def parse(stmt):
    if stmt.lstrip().startswith('¬'): return None
    m = re.search(r'gs\.length ≤ (\d+) ∧\s*\{p : Fin 5 × Fin 5 \| Nat\.testBit (\d+) \(5 \* p\.1\.val \+ p\.2\.val\) = true\} ∈', stmt)
    if not m or 'A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}' not in stmt: return None
    if '{t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}' not in stmt: return None
    return int(m.group(2)), int(m.group(1))

def search(T, k, secs=60, seed=0):
    """A program of exactly k gates, or None (no program) or 'timeout'.  A gate is (op, left, right); an operand is
    ('row', mask), ('col', mask) or ('gate', index)."""
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cl = []; cells = [(i, j) for i in range(5) for j in range(5)]
    v = [[new() for _ in cells] for _ in range(k)]; op = [new() for _ in range(k)]
    sel = []; sub = []
    for g in range(k):
        sel.append([]); sub.append([])
        o = []
        for s in range(2):
            tR, tC = new(), new(); tP = [new() for _ in range(g)]; sb = [new() for _ in range(5)]
            sel[g].append((tR, tC, tP)); sub[g].append(sb)
            alts = [tR, tC] + tP
            cl.append(alts[:])
            for a in range(len(alts)):
                for b in range(a + 1, len(alts)): cl.append([-alts[a], -alts[b]])
            ov = [new() for _ in cells]; o.append(ov)
            for c, (i, j) in enumerate(cells):
                for t, x in ((tR, sb[i]), (tC, sb[j])) + tuple((tP[h], v[h][c]) for h in range(g)):
                    cl.append([-t, -ov[c], x]); cl.append([-t, ov[c], -x])
        for c in range(25):
            y, p, q, a = v[g][c], o[0][c], o[1][c], op[g]
            cl += [[-a, y, -p, -q], [-a, -y, p], [-a, -y, q], [a, -y, p, q], [a, y, -p], [a, y, -q]]
    for c, (i, j) in enumerate(cells):
        cl.append([v[k - 1][c] if T >> (5 * i + j) & 1 else -v[k - 1][c]])
    fd, path = tempfile.mkstemp(suffix='.cnf'); os.close(fd)
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    try:
        r = subprocess.run(['cadical', '-q', '-t', str(int(secs)), '--seed=%d' % seed, path], capture_output=True, text=True)
    finally:
        os.unlink(path)
    if r.returncode == 20: return None
    if r.returncode != 10: return 'timeout'
    model = set()
    for line in r.stdout.split('\n'):
        if line.startswith('v'):
            for x in line.split()[1:]:
                if int(x) > 0: model.add(int(x))
    prog = []
    for g in range(k):
        ops = []
        for s in range(2):
            tR, tC, tP = sel[g][s]; mask = sum(1 << b for b in range(5) if sub[g][s][b] in model)
            if tR in model: ops.append(('row', mask))
            elif tC in model: ops.append(('col', mask))
            else: ops.append(('gate', [h for h in range(g) if tP[h] in model][0]))
        prog.append((op[g] in model, ops[0], ops[1]))
    return prog

def run(T, prog):
    cells = [(i, j) for i in range(5) for j in range(5)]; vals = []
    def val(o):
        if o[0] == 'row': return {c for c in cells if o[1] >> c[0] & 1}
        if o[0] == 'col': return {c for c in cells if o[1] >> c[1] & 1}
        return vals[o[1]]
    for a, x, y in prog: vals.append(val(x) & val(y) if a else val(x) | val(y))
    return vals[-1] == {c for c in cells if T >> (5 * c[0] + c[1]) & 1}

def render(step, stmt, T, prog):
    nm = step.replace('-', '_'); k = len(prog)
    def term(o): return f'rowS {o[1]}' if o[0] == 'row' else f'colS {o[1]}' if o[0] == 'col' else f's{o[1]}'
    t = f'''import PEqualNP.Defs

namespace PEqualNP.Outside.{nm}

-- The free sets are written with a five-bit mask: the cells whose row (or column) is in the set of the mask's bits.
abbrev Cells := Set (Fin 5 × Fin 5)
def rowS (m : ℕ) : Cells := {{p | p.1 ∈ ({{x : Fin 5 | Nat.testBit m x.val = true}} : Set (Fin 5))}}
def colS (m : ℕ) : Cells := {{p | p.2 ∈ ({{x : Fin 5 | Nat.testBit m x.val = true}} : Set (Fin 5))}}
def Base : Set Cells := {{t | (∃ a : Set (Fin 5), t = {{p | p.1 ∈ a}}) ∨ (∃ a : Set (Fin 5), t = {{p | p.2 ∈ a}})}}
def step (A : Set Cells) (g : Cells × Cells × Bool) : Set Cells :=
  A ∪ {{z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}}
theorem rowBase (m : ℕ) : rowS m ∈ Base := Or.inl ⟨_, rfl⟩
theorem colBase (m : ℕ) : colS m ∈ Base := Or.inr ⟨_, rfl⟩
theorem keep {{A : Set Cells}} {{g : Cells × Cells × Bool}} {{x : Cells}} (h : x ∈ A) : x ∈ step A g := Or.inl h
theorem mkAnd {{A : Set Cells}} {{X Y : Cells}} (hX : X ∈ A) (hY : Y ∈ A) : X ∩ Y ∈ step A (X, Y, true) :=
  Or.inr ⟨hX, hY, by simp⟩
theorem mkOr {{A : Set Cells}} {{X Y : Cells}} (hX : X ∈ A) (hY : Y ∈ A) : X ∪ Y ∈ step A (X, Y, false) :=
  Or.inr ⟨hX, hY, by simp⟩

-- The program: {k} gates.
'''
    for g, (a, x, y) in enumerate(prog):
        t += f'def s{g} : Cells := {term(x)} {"∩" if a else "∪"} {term(y)}\n'
    for g in range(k + 1):
        prev = 'Base' if g == 0 else f'step A{g - 1} ({term(prog[g - 1][1])}, {term(prog[g - 1][2])}, {"true" if prog[g - 1][0] else "false"})'
        t += f'def A{g} : Set Cells := {prev}\n'
    def mem(o, level):
        # a proof that the operand is in A<level>
        if o[0] == 'row': e, born = f'(rowBase {o[1]})', 0
        elif o[0] == 'col': e, born = f'(colBase {o[1]})', 0
        else: e, born = f'm{o[1]}', o[1] + 1
        for _ in range(level - born): e = f'(keep {e})'
        return e
    for g, (a, x, y) in enumerate(prog):
        t += f'theorem m{g} : s{g} ∈ A{g + 1} := {"mkAnd" if a else "mkOr"} {mem(x, g)} {mem(y, g)}\n'
    defs = ', '.join(f's{g}' for g in range(k))
    t += f'''
-- The last gate is the table: checked on all 25 cells.
theorem table_eq : {{p : Fin 5 × Fin 5 | Nat.testBit {T} (5 * p.1.val + p.2.val) = true}} = s{k - 1} := by
  ext ⟨i, j⟩
  simp only [{defs}, rowS, colS, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  revert i j
  decide +kernel

theorem main : {{p : Fin 5 × Fin 5 | Nat.testBit {T} (5 * p.1.val + p.2.val) = true}} ∈ A{k} := table_eq ▸ m{k - 1}

end PEqualNP.Outside.{nm}

open PEqualNP.Outside.{nm} in
theorem PEqualNP.Outside.{nm} : {stmt} :=
  ⟨[{', '.join(f'({term(x)}, {term(y)}, {"true" if a else "false"})' for a, x, y in prog)}], by decide, main⟩
'''
    return t

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]; secs = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    stmt = open(sf).read().strip()
    p = parse(stmt)
    if not p: print('not a row of this family'); sys.exit(3)
    T, k = p
    prog = search(T, k, secs)
    if not isinstance(prog, list): print('no program of', k, 'gates:', 'none exists' if prog is None else 'search out of time'); sys.exit(1)
    assert run(T, prog)
    open(out, 'w').write(render(step, stmt, T, prog)); print('written', k, 'gates'); sys.exit(0)
