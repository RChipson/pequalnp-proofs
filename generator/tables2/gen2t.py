#!/usr/bin/env python3
"""Rows "Tables A and B on n inputs: one fan-in-two AND/OR/NOT circuit of at most k gates has a wire for each":

  ∃ C, FanInTwo C ∧ C.size ≤ k ∧ (∀ k g, C.gates[k]? = some g → ∀ a ∈ g.inputs, a < n + k) ∧
    ∃ i j, i < n + C.size ∧ j < n + C.size ∧ (∀ x, (C.wires (List.ofFn x)).getD i false = A.testBit (tableIndex x)) ∧ (the same for j and B)

A circuit with two such wires is looked for with a SAT solver (exactly k gates: spare gates may repeat an earlier
one, so "at most k" loses nothing); it is replayed here on every input before the file is written, and in the
file the kernel replays it again.  Only the true side is covered: when no circuit is found, nothing is written.

  python3 gen2t.py <step id> <statement file> <out.lean> [seconds]
Exit 0: file written.  1: no circuit found in the time (or none exists).  2: not a row of this family."""
import os, re, sys, threading, time
from pysat.solvers import Glucose4
PAT = re.compile(r'^∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ '
                 r'\(∀ \(k : ℕ\) \(g : PEqualNP\.CircuitLowerBounds\.Gate\), C\.gates\[k\]\? = some g → ∀ a ∈ g\.inputs, a < (\d+) \+ k\) ∧ '
                 r'∃ i j : ℕ, i < \2 \+ C\.size ∧ j < \2 \+ C\.size ∧ '
                 r'\(∀ x : Fin \2 → Bool, \(C\.wires \(List\.ofFn x\)\)\.getD i false = \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) ∧ '
                 r'\(∀ x : Fin \2 → Bool, \(C\.wires \(List\.ofFn x\)\)\.getD j false = \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\)$')

def parse(stmt):
    m = PAT.match(' '.join(stmt.split()))
    return tuple(int(x) for x in m.groups()) if m else None      # (k, n, A, B)

def search(n, G, tabs, secs=60, seed=0):
    """Gates and one wire per table: ([(op, a, b)], [wire, ...]) with exactly G gates; None (none exists);
    'timeout'."""
    R = 1 << n; nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cl = []
    inp = lambda j, r: (r >> j) & 1 == 1
    v = [[new() for _ in range(R)] for _ in range(G)]
    opA, opO, opN = [new() for _ in range(G)], [new() for _ in range(G)], [new() for _ in range(G)]
    sa, sb = [], []
    for g in range(G):
        cl += [[opA[g], opO[g], opN[g]], [-opA[g], -opO[g]], [-opA[g], -opN[g]], [-opO[g], -opN[g]]]
        W = n + g; a = [new() for _ in range(W)]; b = [new() for _ in range(W)]; sa.append(a); sb.append(b)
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
                    if j < n: cl.append([-sel, t] if inp(j, r) else [-sel, -t])
                    else: cl += [[-sel, -t, v[j - n][r]], [-sel, t, -v[j - n][r]]]
        for r in range(R):
            x = v[g][r]
            cl += [[-opA[g], -x, A[r]], [-opA[g], -x, B[r]], [-opA[g], x, -A[r], -B[r]],
                   [-opO[g], x, -A[r]], [-opO[g], x, -B[r]], [-opO[g], -x, A[r], B[r]],
                   [-opN[g], x, A[r]], [-opN[g], -x, -A[r]]]
    outs = []
    for T in tabs:
        o = [new() for _ in range(n + G)]; outs.append(o); cl.append(o[:])
        for j in range(n + G):
            for r in range(R):
                t = (T >> r) & 1 == 1
                if j < n:
                    if inp(j, r) != t: cl.append([-o[j]]); break
                else: cl.append([-o[j], v[j - n][r] if t else -v[j - n][r]])
    with Glucose4(bootstrap_with=cl) as sol:
        tm = threading.Timer(secs, lambda: sol.interrupt()); tm.start()
        ans = sol.solve_limited(expect_interrupt=True); tm.cancel()
        if ans is None: return 'timeout'
        if not ans: return None
        mod = set(x for x in sol.get_model() if x > 0)
    gates = []
    for g in range(G):
        a = [j for j in range(n + g) if sa[g][j] in mod][0]; b = [j for j in range(n + g) if sb[g][j] in mod][0]
        gates.append(('not', a, a) if opN[g] in mod else ('and' if opA[g] in mod else 'or', a, b))
    wires = [[j for j in range(n + G) if o[j] in mod][0] for o in outs]
    return gates, wires

def run(gates, n, x):
    w = [(x >> i) & 1 for i in range(n)]
    for op, a, b in gates: w.append(1 - w[a] if op == 'not' else (w[a] & w[b] if op == 'and' else w[a] | w[b]))
    return w

P = 'PEqualNP.CircuitLowerBounds'
def render(step, stmt, n, k, gates, wi, wj):
    tag = step.replace('-', '_'); ns = f'PEqualNP.Outside.{tag}_aux'
    gl = ', '.join(f'⟨{P}.GateOp.not, [{a}]⟩' if op == 'not' else f'⟨{P}.GateOp.{op}, [{a}, {b}]⟩' for op, a, b in gates)
    rf = ' | '.join(['rfl'] * len(gates))
    G = len(gates)
    return f'''import Mathlib
import PEqualNP.Defs

namespace {ns}

-- The circuit: wires 0 to {n - 1} are the inputs, wire {n} + g is gate g; wire {wi} has the first table and wire {wj}
-- the second.  The kernel replays it on all {1 << n} inputs.
def wit : {P}.Circuit := ⟨[{gl}], {wi}⟩

-- every gate reads earlier wires only (stated over the gate positions, so that it can be computed)
theorem back : ∀ k, k < {G} → ∀ a ∈ (wit.gates.getD k ⟨{P}.GateOp.and, []⟩).inputs, a < {n} + k := by
  decide +kernel

end {ns}

theorem PEqualNP.Outside.{tag} : {stmt} := by
  refine ⟨{ns}.wit, ?_, ?_, ?_, {wi}, {wj}, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [{ns}.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with {rf} <;> simp
  · decide
  · intro k g hk a ha
    obtain ⟨hlt, hg⟩ := List.getElem?_eq_some_iff.mp hk
    have hlt' : k < {G} := hlt
    have h := {ns}.back k hlt' a
    rw [List.getD_eq_getElem?_getD, hk] at h
    exact h ha
  · decide
  · decide
  · decide +kernel
  · decide +kernel
'''

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]; secs = float(sys.argv[4]) if len(sys.argv) > 4 else 90
    stmt = open(sf).read().strip()
    p = parse(stmt)
    if not p: print('not a row of this family'); sys.exit(2)
    k, n, A, B = p
    r = search(n, k, [A, B], secs)
    if r is None: print(f'no circuit of {k} gates has both wires: the row is false'); sys.exit(1)
    if r == 'timeout': print(f'no circuit of {k} gates found in {int(secs)} seconds'); sys.exit(1)
    gates, (wi, wj) = r
    for x in range(1 << n):
        w = run(gates, n, x)
        assert w[wi] == (A >> x) & 1 and w[wj] == (B >> x) & 1
    assert all(a < n + g and b < n + g for g, (op, a, b) in enumerate(gates))
    open(out, 'w').write(render(step, stmt, n, k, gates, wi, wj))
    print(f'written: {k} gates, wires {wi} and {wj}'); sys.exit(0)
