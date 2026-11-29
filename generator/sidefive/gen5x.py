#!/usr/bin/env python3
"""Rows "Side-five table T: no AND/OR circuit (or AND/OR/NOT circuit) of at most k gates, fan-in two, earlier wires,
right on one row and one column":

  ¬ (∃ C, Monotone2 C (or FanInTwo C) ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ k ∧ Represents (5 by 5 table T) C)

Shown from the stronger fact that no AND/OR/NOT circuit of at most k gates represents the table at all (the two
extra conditions are dropped; an AND/OR circuit is an AND/OR/NOT circuit).  That fact is a solver certificate replayed
by the project's checker, made by generator/lratfloor/mkfloor.py (PromiseN.repN_lower_mask 5 5 T k).

  python3 gen5x.py <step id> <statement file> <out.lean> [seconds for the solver, default 120]
Exit 0: file written.  1: a circuit with NOT gates exists at this cap, or the solver ran out of time.  3: not such a row."""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
PAT = re.compile(r'¬ \(∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.(Monotone2|FanInTwo) C ∧ '
                 r'PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack 10 C ∧ C\.size ≤ (\d+) ∧ '
                 r'PEqualNP\.Represents\.Represents \(fun \(i : Fin 5\) \(j : Fin 5\) => Nat\.testBit (\d+) \(5 \* i\.val \+ j\.val\)\) C\)')

def parse(stmt):
    m = PAT.fullmatch(' '.join(stmt.split()))
    return (m.group(1), int(m.group(2)), int(m.group(3))) if m else None

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]; secs = sys.argv[4] if len(sys.argv) > 4 else '120'
    stmt = open(sf).read().strip()
    p = parse(stmt)
    if not p: print('not a row of this family'); sys.exit(3)
    kind, k, T = p
    tag = step.replace('-', '_'); ns = f'PEqualNP.Outside.{tag}_aux'
    if kind == 'Monotone2':
        # AND/OR only: the library's own formula for circuits without NOT (generator/sidefive/mkmono.py)
        import mkmono
        code, info = mkmono.mkmono(step, T, k, out, secs)
        if code: print(info); sys.exit(1)
        t = open(out).read()
        t += ('\n-- The row follows: its circuit is an AND/OR circuit of at most %d gates that represents the table.\n'
              'theorem PEqualNP.Outside.%s : %s := by\n  rintro ⟨C, hC, -, hs, hr⟩\n  exact %s.floor ⟨C, hC, hs, hr⟩\n' % (k, tag, stmt, ns))
        open(out, 'w').write(t); print('written: no AND/OR circuit of', k, 'gates |', info[-90:]); sys.exit(0)
    old = (f'¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ {k} ∧ '
           f'PEqualNP.Represents.Represents (fun u v : Fin 5 => ({T} : ℕ).testBit (5 * u.val + v.val)) C')
    sf2 = sf + '.floor'; open(sf2, 'w').write(old)
    r = subprocess.run([sys.executable, os.path.join(HERE, '..', 'lratfloor', 'mkfloor.py'), step, sf2, out, secs], capture_output=True, text=True)
    if r.returncode != 0 or not os.path.exists(out):
        print((r.stdout + r.stderr).strip()[-160:].replace('\n', ' ')); sys.exit(1)
    t = open(out).read()
    head = f'theorem PEqualNP.Outside.{tag} : {old} :=\n'
    assert t.count(head) == 1
    t = t.replace(head, f'theorem {ns}.floor : {old} :=\n')
    t += ('\n-- The row follows: its circuit is an AND/OR/NOT circuit of at most %d gates that represents the table.\n'
          'theorem PEqualNP.Outside.%s : %s := by\n  rintro ⟨C, hC, -, hs, hr⟩\n  exact %s.floor ⟨C, hC, hs, hr⟩\n' % (k, tag, stmt, ns))
    open(out, 'w').write(t); print('written: no AND/OR/NOT circuit of', k, 'gates |', r.stdout.strip().split('\n')[-1][-90:]); sys.exit(0)
