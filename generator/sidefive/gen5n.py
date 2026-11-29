#!/usr/bin/env python3
"""Rows "Side-five table T: no program of at most 6 union and intersection gates over free one-sided sets".

The proof text is that of the merged L_meta_61251 (same repository, Apache-2.0).  Its argument: a program of six
gates uses at most seven free sets, so at most three of them are row sets or at most three are column sets; with
three row sets every row gets three bits, and if for every such labelling two rows k, l have bits(k) below bits(l)
while row k has a cell that row l lacks, the table cannot be reached (the same for columns).  Only the data of the
table changes: the rows and columns used, and the two "row k is not inside row l" relations; Lean checks them.

  python3 gen5n.py <step id> <statement file> <out.lean>
Exit 0: file written.  1: the argument does not apply to this table.  3: not such a row."""
import itertools, re, subprocess, sys
TEMPLATE_ID = 'L_meta_61251'

def parse(stmt):
    s = stmt.strip()
    if not s.startswith('¬'): return None
    m = re.search(r'gs\.length ≤ (\d+) ∧\s*\{p : Fin 5 × Fin 5 \| Nat\.testBit (\d+) \(5 \* p\.1\.val \+ p\.2\.val\) = true\} ∈', s)
    if not m or 'A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}' not in s: return None
    if '{t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}' not in s: return None
    return int(m.group(2)), int(m.group(1))

def picks(lines):
    """The smallest choice of lines (rows, as sets of positions) such that every labelling with three bits has two
    chosen lines k, l with label(k) inside label(l) and line k not inside line l; (indices, relation as a number)."""
    for n in (3, 4, 5):
        for R in itertools.combinations(range(5), n):
            bad = [[lines[R[k]] & ~lines[R[l]] != 0 for l in range(n)] for k in range(n)]
            pairs = [(k, l) for k in range(n) for l in range(n) if bad[k][l]]
            if all(any(v[k] & ~v[l] == 0 for k, l in pairs) for v in itertools.product(range(8), repeat=n)):
                return list(R), sum(1 << (n * k + l) for k, l in pairs)
    return None

def build(step, stmt):
    p = parse(stmt)
    if not p: return 3, 'not a row of this family'
    T, cap = p
    if cap != 6: return 1, f'cap {cap}: the text used here is for six gates'
    rows = [sum(1 << j for j in range(5) if T >> (5 * i + j) & 1) for i in range(5)]
    cols = [sum(1 << i for i in range(5) if T >> (5 * i + j) & 1) for j in range(5)]
    pr, pc = picks(rows), picks(cols)
    if not pr or not pc: return 1, 'the three-bit argument does not apply to this table'
    (R, br), (C, bc) = pr, pc; nr, nc = len(R), len(C)
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{TEMPLATE_ID}.lean'],
                       capture_output=True, text=True, check=True).stdout
    i0 = t.index('def rr : Fin '); i1 = t.index(f'end PEqualNP.Outside.{TEMPLATE_ID}')
    so = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n'
    blk = f'def rr : Fin {nr} → Fin 5 := ![{", ".join(map(str, R))}]\n'
    blk += f'def cc : Fin {nc} → Fin 5 := ![{", ".join(map(str, C))}]\n'
    blk += f'def br (k l : Fin {nr}) : Bool := Nat.testBit {br} ({nr} * k.val + l.val)\n'
    blk += f'def bc (k l : Fin {nc}) : Bool := Nat.testBit {bc} ({nc} * k.val + l.val)\n\n'
    blk += so + f'lemma rowPicks : Picks {nr} br := by\n  unfold Picks\n  decide +kernel\n\n'
    blk += so + f'lemma colPicks : Picks {nc} bc := by\n  unfold Picks\n  decide +kernel\n\n'
    blk += f'lemma rowBits : ∀ k l : Fin {nr}, br k l = true → ∃ j : Fin 5,\n'
    blk += f'    Nat.testBit {T} (5 * (rr k).val + j.val) = true ∧ ¬ Nat.testBit {T} (5 * (rr l).val + j.val) = true := by\n  decide +kernel\n\n'
    blk += f'lemma colBits : ∀ k l : Fin {nc}, bc k l = true → ∃ i : Fin 5,\n'
    blk += f'    Nat.testBit {T} (5 * i.val + (cc k).val) = true ∧ ¬ Nat.testBit {T} (5 * i.val + (cc l).val) = true := by\n  decide +kernel\n\n'
    nm = step.replace('-', '_')
    tail = f'end PEqualNP.Outside.{nm}\n\nopen PEqualNP.Outside.{nm} in\ntheorem PEqualNP.Outside.{nm} : {stmt.strip()} := by\n'
    tail += f'  rintro ⟨gs, hlen, hmem⟩\n  exact impossible gs hlen _ hmem {nr} {nc} br bc rowPicks colPicks rr cc rowBits colBits\n'
    head = t[:i0].replace(TEMPLATE_ID, nm)
    hdr = (f'-- The proof text is that of the merged {TEMPLATE_ID} (same repository, Apache-2.0).  Only the data of this table\n'
           '-- was computed anew: the rows and columns used and the two relations "line k is not inside line l".\n\n')
    head = head.replace(f'namespace PEqualNP.Outside.{nm}\n', hdr + f'namespace PEqualNP.Outside.{nm}\n', 1)
    return 0, head + blk + tail

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]
    code, r = build(step, open(sf).read())
    if code: print(r); sys.exit(code)
    open(out, 'w').write(r); print('written (six-gate exclusion)'); sys.exit(0)
