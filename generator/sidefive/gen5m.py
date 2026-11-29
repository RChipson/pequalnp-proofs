#!/usr/bin/env python3
"""Rows "Side-five table T: no AND/OR circuit of at most k gates, fan-in two, earlier wires, right on one row and one
column":   ¬ (∃ C, Monotone2 C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ k ∧ Represents (5 by 5 table T) C)

The proof text is that of the merged L_meta_62179 (same repository, Apache-2.0): an exhaustive search for a
circuit, run by the kernel on 256 sample inputs, 128 where the table is true and 128 where it is false.  Only the
data changes: the table, the cell of each sample, the ten input words read off those cells, and the cap.
A solver is asked first whether a circuit exists at all; a file is written only when it says no.

  python3 gen5m.py <step id> <statement file> <out.lean> [seconds for the solver, default 60]
Exit 0: file written.  1: a circuit exists, or the solver ran out of time.  3: not such a row."""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'encoder'))
import gen5x, msynth
TEMPLATE_ID = 'L_meta_62179'

def big(v):
    words = []
    while True:
        words.append(v & (2 ** 64 - 1)); v >>= 64
        if v == 0: break
    words.reverse(); e = hex(words[0])
    for w in words[1:]: e = f'Nat.lor (Nat.shiftLeft ({e}) 64) {hex(w)}'
    return e

def exists(T, k, secs):
    """True: an AND/OR circuit of k gates is right on the 25 inputs; False: none; None: not settled in the time."""
    cells = [(u, v) for u in range(5) for v in range(5)]
    incols = [sum(1 << r for r, (u, v) in enumerate(cells) if u == i) for i in range(5)] + [sum(1 << r for r, (u, v) in enumerate(cells) if v == i) for i in range(5)]
    target = sum(1 << r for r, (u, v) in enumerate(cells) if T >> (5 * u + v) & 1)
    r = msynth.search(10, incols, 25, [target], k, 'andor', secs, 0)
    return True if isinstance(r, tuple) else False if r is None else None

def build(step, stmt, secs=60):
    p = gen5x.parse(stmt)
    if not p or p[0] != 'Monotone2': return 3, 'not a row of this family'
    _, k, T = p
    if k < 1: return 1, 'a cap of 0 gates: not handled'
    cells = [(u, v) for u in range(5) for v in range(5)]
    tr = [c for c in cells if T >> (5 * c[0] + c[1]) & 1]; fa = [c for c in cells if c not in tr]
    if not tr or not fa: return 1, 'a constant table'
    e = exists(T, k, secs)
    if e is not False: return 1, 'a circuit of %d gates exists' % k if e else 'the solver did not settle the row in the time'
    # 128 pairs (true cell, false cell): every pair when there are at most 128, each cell as evenly as possible
    pairs = [(t, f) for t in tr for f in fa]
    if len(pairs) > 128:
        # more pairs than places: each true cell in turn, the false cells stepping along, so that every cell appears
        pairs = [(tr[i % len(tr)], fa[(i + i // len(tr)) % len(fa)]) for i in range(128)]
        if {t for t, _ in pairs} != set(tr) or {f for _, f in pairs} != set(fa): return 1, 'the pairs do not cover every cell'
    pairs = [pairs[i % len(pairs)] for i in range(128)]
    sample = [t for t, _ in pairs] + [f for _, f in pairs]          # samples 0..127 true, 128..255 false
    words = [sum(1 << s for s, c in enumerate(sample) if c[0] == i) for i in range(5)] + [sum(1 << s for s, c in enumerate(sample) if c[1] == i) for i in range(5)]
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{TEMPLATE_ID}.lean'],
                       capture_output=True, text=True, check=True).stdout
    lines = t.split('\n')
    def sub(prefix, new, count=1):
        n = 0
        for i, l in enumerate(lines):
            if l.startswith(prefix): lines[i] = new; n += 1
        assert n == count, (prefix, n)
    for i, w in enumerate(words): sub(f'def bigNat_{i + 2} : Nat := ', f'def bigNat_{i + 2} : Nat := {big(w)}')
    sub('def cellU : List ℕ := ', 'def cellU : List ℕ := [' + ', '.join(str(c[0]) for c in sample) + ']')
    sub('def cellV : List ℕ := ', 'def cellV : List ℕ := [' + ', '.join(str(c[1]) for c in sample) + ']')
    sub('def graph : Fin 5 → Fin 5 → Bool := ', f'def graph : Fin 5 → Fin 5 → Bool := (fun (i : Fin 5) (j : Fin 5) => Nat.testBit {T} (5 * i.val + j.val))')
    sub('    (rootsN (', f'    (rootsN ({k - 1} + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by')
    sub('theorem kids_ok : (allKids ', f'theorem kids_ok : (allKids {k - 1} (inputs.map BitVec.toNat)).all (dead {k - 1}) = true := by')
    sub('theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph ', f'theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph {k} :=')
    sub('  no_rep ', f'  no_rep {k} (refute {k - 1} inputs (by decide) roots_ok kids_ok target rfl)')
    t = '\n'.join(lines)
    i0 = t.index(f'theorem PEqualNP.Outside.{TEMPLATE_ID} : '); i1 = t.index(' := by\n  rintro ⟨C, hm, -, hs, hr⟩', i0)
    t = t[:i0] + f'theorem PEqualNP.Outside.{TEMPLATE_ID} : ' + stmt.strip() + t[i1:]
    nm = step.replace('-', '_'); t = t.replace(TEMPLATE_ID, nm)
    hdr = (f'-- The proof text is that of the merged {TEMPLATE_ID} (same repository, Apache-2.0).  Only the data of this table\n'
           '-- was computed anew: the cell of each of the 256 samples, the ten input words and the cap.\n\n')
    t = t.replace(f'namespace PEqualNP.Outside.{nm}\n', hdr + f'namespace PEqualNP.Outside.{nm}\n', 1)
    return 0, t

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]; secs = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    code, r = build(step, open(sf).read(), secs)
    if code: print(r); sys.exit(code)
    open(out, 'w').write(r); print('written (no AND/OR circuit; kernel search)'); sys.exit(0)
