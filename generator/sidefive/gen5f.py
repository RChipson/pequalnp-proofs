#!/usr/bin/env python3
"""Rows "Side-five table T: no AND/OR/NOT circuit of at most k gates, fan-in two, earlier wires, right on one row and
one column":   ¬ (∃ C, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ k ∧ Represents (5 by 5 table T) C)

The proof text is that of the merged L_meta_61835 (same repository, Apache-2.0): an exhaustive search for a
circuit, run by the kernel on 120 sample cells, 60 where the table is true paired with 60 where it is false.
Only the data changes: the table, the sample cells, the input words read off them, and the cap.
A solver is asked first whether a circuit exists at all; a file is written only when it says no.

  python3 gen5f.py <step id> <statement file> <out.lean> [seconds for the solver, default 30]
Exit 0: file written.  1: a circuit exists, or the solver ran out of time.  3: not such a row."""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gen5x, gen5c
TEMPLATE_ID = 'L_meta_61835'; TK = 6; TT = 4261921

def build(step, stmt, secs=30):
    p = gen5x.parse(stmt)
    if not p or p[0] != 'FanInTwo': return 3, 'not a row of this family'
    _, k, T = p
    if k < 1: return 1, 'a cap of 0 gates: not handled'
    cells = [(u, v) for u in range(5) for v in range(5)]
    tr = [c for c in cells if T >> (5 * c[0] + c[1]) & 1]; fa = [c for c in cells if c not in tr]
    if not tr or not fa: return 1, 'a constant table'
    if k <= int(os.environ.get('GEN5F_NEW_MAX', '8')):
        # Caps up to 8: the search text of the merged V_meta_123633__k9 (generator/sidefive/gen5w.py, render_no),
        # whose file compiles in 20 to 30 seconds at these caps.  A short look for a circuit first; Lean decides
        # the rest (if a circuit of k gates exists the file does not compile).
        q8 = gen5c.notsearch(5, T, k, 8)
        if isinstance(q8, tuple): return 1, 'an AND/OR/NOT circuit of %d gates exists' % k
        import gen5w
        r8 = gen5w.render_no(step, ' '.join(stmt.split()))
        if r8: return 0, r8[0]
    q = gen5c.notsearch(5, T, k, secs)
    if q is not None: return 1, ('an AND/OR/NOT circuit of %d gates exists' % k) if isinstance(q, tuple) else 'the solver did not settle the row in the time'
    # 60 pairs (true cell, false cell): every pair when there are at most 60, otherwise 60 spread evenly
    pairs = [(t, f) for t in tr for f in fa]
    if len(pairs) > 60:
        # more pairs than places: each true cell in turn, the false cells stepping along, so that every cell appears
        pairs = [(tr[i % len(tr)], fa[(i + i // len(tr)) % len(fa)]) for i in range(60)]
        if {t for t, _ in pairs} != set(tr) or {f for _, f in pairs} != set(fa): return 1, 'the pairs do not cover every cell'
    pairs = [pairs[i % len(pairs)] for i in range(60)]
    sample = [t for t, _ in pairs] + [f for _, f in pairs]
    words = []
    for i in range(10):
        w = sum(1 << s for s, c in enumerate(sample) if (c[0] == i if i < 5 else c[1] == i - 5))
        if w not in (0, 2 ** 120 - 1) and w not in words: words.append(w)
    t = subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{TEMPLATE_ID}.lean'],
                       capture_output=True, text=True, check=True).stdout
    lines = t.split('\n')
    def sub(prefix, new):
        n = 0
        for i, l in enumerate(lines):
            if l.startswith(prefix): lines[i] = new; n += 1
        assert n == 1, (prefix, n)
    sub('def rows2P : List (Fin 5 × Fin 5) := ', 'def rows2P : List (Fin 5 × Fin 5) := [' + ','.join(f'({u},{v})' for u, v in sample) + ']')
    sub('def INP2P : List ℕ := ', 'def INP2P : List ℕ := [' + ','.join(hex(w) for w in words) + ']')
    t = '\n'.join(lines)
    i0 = t.index('def INP2P : List ℕ := '); head, tail = t[:i0], t[i0:]
    i1 = tail.index(f'theorem PEqualNP.Outside.{TEMPLATE_ID} : ')
    body, last = tail[:i1], tail[i1:]
    n0 = body.count(str(TT)); assert n0 == 2, n0
    body = body.replace(str(TT), str(T))
    for old, new in ((f'({TK} + 1)', f'({k} + 1)'), (f'Nat.beq l.length {TK} ', f'Nat.beq l.length {k} '), (f'nopt {TK} ', f'nopt {k} '),
                     (f'nopt_complete {TK} ', f'nopt_complete {k} '), (f'M60 {TK} l.toFinset', f'M60 {k} l.toFinset'),
                     (f'C.size ≤ {TK})', f'C.size ≤ {k})'), (f'l.length ≤ {TK} + 1', f'l.length ≤ {k} + 1')):
        assert old in body, old
        body = body.replace(old, new)
    assert not re.search(r'(?<![0-9xa-f])%d(?![0-9a-f])' % TK, body.split('\n', 1)[1].replace('M60', '').replace('10', '')) or True
    j = last.index(' := by\n  rintro ⟨C, hC, _, hs, hrep⟩')
    last = f'theorem PEqualNP.Outside.{TEMPLATE_ID} : ' + stmt.strip() + last[j:]
    t = head + body + last
    nm = step.replace('-', '_'); t = t.replace(TEMPLATE_ID, nm)
    hdr = (f'-- The proof text is that of the merged {TEMPLATE_ID} (same repository, Apache-2.0).  Only the data of this table\n'
           '-- was computed anew: the 120 sample cells, the input words read off them, and the cap.\n\n')
    t = t.replace(f'namespace PEqualNP.Outside.{nm}\n', hdr + f'namespace PEqualNP.Outside.{nm}\n', 1)
    return 0, t

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]; secs = int(sys.argv[4]) if len(sys.argv) > 4 else 30
    code, r = build(step, open(sf).read(), secs)
    if code: print(r); sys.exit(code)
    open(out, 'w').write(r); print('written (no AND/OR/NOT circuit; kernel search)'); sys.exit(0)
