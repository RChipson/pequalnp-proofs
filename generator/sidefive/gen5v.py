#!/usr/bin/env python3
"""Value rows "On one active row and one active column, table T needs exactly VALUE AND/OR/NOT gates of fan-in at
most two":

  (∃ C, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ V ∧ Represents (5 by 5 table T) C) ∧
  (∀ C, FanInTwo C → NestedCover.ReadsBack 10 C → Represents (5 by 5 table T) C → V ≤ C.size)

The two halves are the two side-five rows this folder already answers, put into one file:

  Up   a circuit of V gates, replayed by the kernel on the 25 inputs (gen5c.py: its search with NOT gates);
  Lo   no circuit of at most V - 1 gates (gen5f.py: the proof text of the merged L_meta_61835, an exhaustive search
       run by the kernel on sample cells; only the data is this table's).

V is the least number of gates for which the solver finds a circuit; the solver must also say that V - 1 gates do
not suffice before anything is written (and Lean's own search then proves it).

Not used by any loop yet (1 Dec): on the first posted table (17311015, bound 9) the solver finds a circuit of 9
gates in 48 seconds and refutes 7 gates in 6, but does not settle 8 gates in 150; and the search text of
L_meta_61835 was written for a cap of 6.  The program is kept for tables whose sizes are small enough.

  python3 gen5v.py <step id> <template file> <out.lean> <value_max> [seconds per solver call, default 30]
Prints `VALUE V` and writes the file (exit 0); exit 1: not settled; exit 3: not such a row."""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gen5c, gen5f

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

REP = 'PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit %d (5 * i.val + j.val)) C'
HEADC = 'C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ %d ∧ '

def value(T, vmax, secs=30, log=print):
    """(V, gates, output wire): the least V up to vmax with a circuit of V gates, when the solver also says that
    V - 1 gates do not suffice; None when it does not settle that in the time."""
    best = None
    for k in range(vmax, 0, -1):
        q = gen5c.notsearch(5, T, k, secs)
        if isinstance(q, tuple): best = (k, q[0], q[1]); continue
        if q is None: break                      # no circuit of k gates: the least size is k + 1
        log(f'the solver did not settle {k} gates in the time'); return None
    if best is None: log(f'no circuit of {vmax} gates found'); return None
    if best[0] == 1: log('a single gate: not handled'); return None
    return best

def build(step, tmpl, vmax, secs=30, log=print):
    T = parse(tmpl)
    if T is None: return 3, 'not a row of this family'
    v = value(T, vmax, secs, log)
    if v is None: return 1, 'not settled'
    V, gates, outw = v
    name = f'V_{step[2:].replace("-", "_")}__k{V}'
    up_stmt = '∃ ' + HEADC % V + REP % T
    lo_stmt = '¬ (∃ ' + HEADC % (V - 1) + REP % T + ')'
    up = gen5c.render(name + '.Up', up_stmt, gates, outw, 5)
    code, lo = gen5f.build(name + '.Lo', lo_stmt, secs)
    if code: return 1, 'the lower half was not written: ' + str(lo)[:120]
    def split(t):
        lines = t.split('\n'); imps = [l for l in lines if l.startswith('import ')]
        return imps, '\n'.join(l for l in lines if not l.startswith('import ')).strip('\n')
    iu, bu = split(up); il, bl = split(lo)
    imps = []
    for l in iu + il:
        if l not in imps: imps.append(l)
    stmt = str(V).join(tmpl.strip().split('@@VALUE@@'))
    text = '\n'.join(imps) + '\n\n' + (
        '-- Two parts, each the text this repository already holds for the matching side-five row; only the data of this\n'
        '-- table was computed anew.  Up: a circuit of the claimed size, replayed by the kernel on the 25 inputs with one\n'
        '-- row and one column on.  Lo: no circuit with one gate less, by the proof text of the merged L_meta_61835 (same\n'
        '-- repository, Apache-2.0): an exhaustive search run by the kernel on sample cells.\n\n')
    text += bu + '\n\n' + bl + '\n\n'
    text += f'theorem PEqualNP.Outside.{name} : (\n{stmt}\n) := by\n'
    text += f'  refine ⟨PEqualNP.Outside.{name}.Up, ?_⟩\n  intro C h1 h2 h3\n  by_contra hlt\n'
    text += f'  exact PEqualNP.Outside.{name}.Lo ⟨C, h1, h2, by omega, h3⟩\n'
    return 0, (text, dict(k=V, table=T))

if __name__ == '__main__':
    step, tf, out, vmax = sys.argv[1:5]; secs = int(sys.argv[5]) if len(sys.argv) > 5 else 30
    code, r = build(step, open(tf).read(), int(vmax), secs)
    if code: print(r); sys.exit(code)
    open(out, 'w').write(r[0]); print('written:', r[1]); print('VALUE', r[1]['k']); sys.exit(0)
