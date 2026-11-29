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

def render(step, stmt, gates, outw, n=5):
    tag = step.replace('-', '_'); ns = f'PEqualNP.Outside.{tag}_aux'
    gl = ', '.join(f'⟨{P}.GateOp.{op}, [{a}, {b}]⟩' for op, a, b in gates)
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
    r = rowrect2.find(n, n, T, k, secs) if os.environ.get('SIDE5_FULL') else rowrect2.find(n, n, T, k, secs, ks=(k,), qmax=5 if n > 5 else 4, unshaped=2)
    if not r: print(f'no circuit of at most {k} gates found in the time'); sys.exit(1)
    open(out, 'w').write(render(step, stmt, r[0], r[1], n)); print(r[2], 'for the cap', k, '|', kind); sys.exit(0)
