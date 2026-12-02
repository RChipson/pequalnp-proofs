"""Six-by-six tables on one active row and one active column: exact gate counts of 12 and 13 (value units).

The lower-bound engine is not ours: it is the text of the merged proof V_meta_125209__k12 (Erik Byrwa, pull request
138564 upstream), itself built on the engine of V_meta_124620__k12 (bose317, pull request 135471, credited there as
Apache 2).  Its idea, in plain words: a circuit of at most c gates reads some set of inputs; for each such set a
small sub-grid of the table is kept and every other row and column is deleted.  Each deleted input that the circuit
reads costs it a gate, so what is left has to compute the sub-grid with correspondingly fewer gates, and the kernel
refutes that small problem by search.

This generator supplies, for another table: the pair list and the twelve input words (generator/six/gen6v.py), for
every set of inputs a sub-grid for which a SAT solver finds no circuit of the reduced size (the kernel then checks
that claim by the engine's own search, so nothing rests on the solver), the grouping of the kernel checks from
kernel timings, and a circuit of the least size found by SAT."""
import itertools, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen6v
ENGINE2 = os.path.join(HERE, 'engine_125209.txt')       # the merged file, as it stands upstream
T2 = '13346512992'
HB2 = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'

def split2():
    s = open(ENGINE2).read()
    a0 = s.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity'); a1 = s.index('def rows2P')
    b0 = s.index('def oneRow'); b1 = s.index('def INP2P'); c1 = s.index('def plans')
    d0 = s.index('def plan (l'); d1 = s.index(HB2 + 'theorem group0')
    e0 = s.index('theorem roots_no_live'); e1 = s.index('end CircP')
    return s[a0:a1], s[b0:b1], s[b1:c1], s[d0:d1], s[e0:e1]

# ---- small problems: is there a circuit of at most k gates for the table on a sub-grid, over given inputs? ----

_small = {}
def small_circuit(T, R, C, inputs, k, budget=200000):
    """True: a circuit of at most k AND/OR/NOT gates over the given inputs (rows i, columns 6 + j, all inside the
    sub-grid R x C) is right on the cells of the sub-grid; False: none; None: the solver gave up."""
    key = (T, tuple(R), tuple(C), tuple(inputs), k)
    if key in _small: return _small[key]
    from pysat.solvers import Cadical153
    cells = [(u, v) for u in R for v in C]; n = len(cells); N = len(inputs)
    val = lambda j, r: (cells[r][0] == inputs[j]) if inputs[j] < 6 else (cells[r][1] == inputs[j] - 6)
    tgt = [bool(T >> (6 * u + v) & 1) for u, v in cells]
    # zero gates: the output is one of the inputs
    if any(all(val(j, r) == tgt[r] for r in range(n)) for j in range(N)): _small[key] = True; return True
    if k == 0 or N == 0: _small[key] = False; return False
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cl = []; v = [[new() for _ in range(n)] for _ in range(k)]
    opA, opO, opN = [new() for _ in range(k)], [new() for _ in range(k)], [new() for _ in range(k)]
    out = [new() for _ in range(k)]                      # which gate is the output (any gate: at most k gates)
    cl.append(out[:])
    for g in range(k):
        cl += [[opA[g], opO[g], opN[g]], [-opA[g], -opO[g]], [-opA[g], -opN[g]], [-opO[g], -opN[g]]]
        W = N + g; a = [new() for _ in range(W)]; b = [new() for _ in range(W)]
        cl += [a[:], b[:]]
        for i in range(W):
            for j in range(i + 1, W): cl += [[-a[i], -a[j]], [-b[i], -b[j]]]
        A = [new() for _ in range(n)]; B = [new() for _ in range(n)]
        for j in range(W):
            for r in range(n):
                for sel, t in ((a[j], A[r]), (b[j], B[r])):
                    if j < N: cl.append([-sel, t] if val(j, r) else [-sel, -t])
                    else: cl += [[-sel, -t, v[j - N][r]], [-sel, t, -v[j - N][r]]]
        for r in range(n):
            y, x, z = v[g][r], A[r], B[r]
            cl += [[-opA[g], y, -x, -z], [-opA[g], -y, x], [-opA[g], -y, z], [-opO[g], -y, x, z], [-opO[g], y, -x], [-opO[g], y, -z],
                   [-opN[g], y, x], [-opN[g], -y, -x]]
            cl.append([-out[g], y] if tgt[r] else [-out[g], -y])
    with Cadical153(bootstrap_with=cl) as sv:
        sv.conf_budget(budget); res = sv.solve_limited()
    _small[key] = res
    return res

def find_plan(T, U, cap, maxk=6, maxside=4):
    """For a set U of inputs: a sub-grid (rows R, columns C) such that, with every other row and column deleted, no
    circuit of cap - (number of deleted inputs in U) gates over the inputs of U that are left is right on it.
    The one with the smallest reduced size is returned as (R, C, reduced size), or None."""
    US = set(U); best = None; cand = []
    for nr in range(1, maxside + 1):
        for R in itertools.combinations(range(6), nr):
            for nc in range(1, maxside + 1):
                for C in itertools.combinations(range(6), nc):
                    vals = {T >> (6 * u + v) & 1 for u in R for v in C}
                    if len(vals) < 2: continue
                    kept = set(R) | {6 + j for j in C}; lost = len(US - kept); k = cap - lost
                    if k < 0 or k > maxk: continue
                    cand.append((k, nr * nc, R, C))
    for k, _, R, C in sorted(cand):
        inputs = sorted(US & (set(R) | {6 + j for j in C}))
        if small_circuit(T, R, C, inputs, k) is False: return R, C, k
    return None

def plans_for(T, cap, log=print):
    """(plans, sets without a plan): one plan (key, mask, p, q) for each set of inputs a circuit could read."""
    P, rows, consts = gen6v.data(T); sets = gen6v.input_sets(T, cap); plans = []; none = []
    for U in sets:
        pl = find_plan(T, U, cap)
        if pl is None: none.append(U); continue
        R, C, k = pl; kept = set(R) | {6 + j for j in C}
        key = sum(1 << i for i in U); mask = sum(1 << i for i in range(12) if i not in kept)
        p = next(r for r in range(P) if rows[r][0] in R and rows[r][1] in C)                  # a pair whose true cell is kept
        q = P + next(r for r in range(P) if rows[P + r][0] in R and rows[P + r][1] in C)      # one whose false cell is kept
        plans.append((key, mask, p, q, k, len(R), len(C)))
    return plans, none, sets

def head2(name, T, cap, plans, nt=True):
    """The file up to and including checkRoot (everything before the kernel checks of the roots)."""
    A, B, R, D, E = split2(); P, rows, consts = gen6v.data(T)
    assert A.count('def P : ℕ := 299') == 1 and A.count('def NT : Bool := true') == 1
    A = A.replace('def P : ℕ := 299', 'def P : ℕ := %d' % P).replace('def NT : Bool := true', 'def NT : Bool := %s' % ('true' if nt else 'false'))
    R = re.sub(r'\b11\b', str(cap), R); assert R.count(T2) == 1; R = R.replace(T2, str(T))
    out = 'import PEqualNP.Defs\nimport PEqualNP.Defs.MetaComplexityLgpMono\nimport PEqualNP.Defs.NestedCoverCircuit\nimport PEqualNP.Defs.Represents\n\n'
    out += '/-! %s.  The lower-bound engine is the text of the merged proof V_meta_125209__k12 (Erik Byrwa, pull request\n138564), built on the engine of V_meta_124620__k12 (bose317, pull request 135471, Apache 2).  New here: the pair list\nand the input words of this table, the sub-grid chosen for each set of inputs, the grouping of the checks, and the\ncircuit. -/\n\n' % name
    out += 'namespace PEqualNP.Outside.%s\n\ntheorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial\n\n' % name
    out += ''.join('def bigNat_%d : Nat := %s\n' % (i, gen6v.big(c)) for i, c in enumerate(consts)) + '\n'
    out += A + 'def rows2P : List (Fin 6 × Fin 6) := [' + ','.join('(%d,%d)' % c for c in rows) + ']\n' + B + R
    out += 'def plans : List (ℕ × ℕ × ℕ × ℕ) := [\n' + ',\n'.join('  (%d,%d,%d,%d)' % p[:4] for p in plans) + ']\n' + D
    return out

def time_text(name, T, cap, plans, logfile):
    """A Lean file that evaluates, in the kernel, checkRoot on every root and writes the time each one takes."""
    return head2(name, T, cap, plans) + '''
open Lean Elab Meta Term in
partial def natVal? (env : Environment) (e : Expr) : Option Nat :=
  match Kernel.whnf env {} e with
  | .ok v =>
    match v with
    | .lit (.natVal n) => some n
    | _ =>
      if v.isConstOf ``Nat.zero then some 0
      else if v.isAppOfArity ``Nat.succ 1 then (natVal? env v.appArg!).map (· + 1)
      else if v.isAppOfArity ``OfNat.ofNat 3 then natVal? env (v.getArg! 1)
      else none
  | .error _ => none

open Lean Elab Meta Term in
partial def natList? (env : Environment) (e : Expr) : Option (List Nat) :=
  match Kernel.whnf env {} e with
  | .ok v =>
    if v.isAppOfArity ``List.nil 1 then some []
    else if v.isAppOfArity ``List.cons 3 then
      match natVal? env (v.getArg! 1), natList? env (v.getArg! 2) with
      | some a, some t => some (a :: t)
      | _, _ => none
    else none
  | .error _ => none

open Lean Elab Meta Term in
partial def listList? (env : Environment) (e : Expr) : Option (List (List Nat)) :=
  match Kernel.whnf env {} e with
  | .ok v =>
    if v.isAppOfArity ``List.nil 1 then some []
    else if v.isAppOfArity ``List.cons 3 then
      match natList? env (v.getArg! 1), listList? env (v.getArg! 2) with
      | some a, some t => some (a :: t)
      | _, _ => none
    else none
  | .error _ => none

def lit (l : List Nat) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

set_option maxHeartbeats 0 in
open Lean Elab Meta Term in
#eval show TermElabM Unit from do
  let h ← IO.FS.Handle.mk "%s" .write
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "ROOTS" with
    | .ok x => pure x
    | .error e => throwError e
  let e ← instantiateMVars (← elabTerm stx none)
  let roots ← match listList? env e with
    | some l => pure l
    | none => throwError "the kernel could not list the roots"
  h.putStrLn s!"ROOTS {roots.length}"
  h.flush
  let mut i := 0
  for l in roots do
    let stx ← match Parser.runParserCategory env `term s!"checkRoot {lit l}" with
      | .ok x => pure x
      | .error e => throwError e
    let e ← instantiateMVars (← elabTerm stx (some (mkConst ``Bool)))
    let t0 ← IO.monoMsNow
    let r ← IO.lazyPure (fun _ => Kernel.whnf env {} e)
    let t1 ← IO.monoMsNow
    let ok := match r with
      | .ok v => v.isConstOf ``Bool.true
      | .error _ => false
    h.putStrLn s!"ITEM {i} {t1 - t0} {ok} {l.length}"
    h.flush
    i := i + 1
  h.putStrLn "DONE"
  h.flush
end CircP
end PEqualNP.Outside.%s
''' % (logfile, name)

def render2(name, T, V, plans, times, gates, outw, stmt, budget=20000):
    """The whole file: engine, data, plans, the checks of the roots in groups, the circuit, the unit's statement."""
    A, B, R, D, E = split2(); cap = V - 1; NS = 'PEqualNP.Outside.' + name
    out = [head2(name, T, cap, plans).rstrip('\n') + '\n']
    # groups of consecutive roots, each a kernel check of at most about budget milliseconds
    n = len(times); groups = []; i = 0
    while i < n:
        m = 0; tot = 0
        while i + m < n and (m == 0 or tot + times[i + m] <= budget) and m < 40: tot += times[i + m]; m += 1
        groups.append((i, m)); i += m
    for (i0, m) in groups:
        out.append(HB2 + 'theorem group%d : ((ROOTS.drop %d).take %d).all checkRoot = true := by decide +kernel' % (i0, i0, m))
    out.append(HB2 + 'theorem group%d : (ROOTS.drop %d).all checkRoot = true := by decide +kernel' % (n, n))
    body = []
    for j, (i0, m) in enumerate(groups):
        body.append('  apply all_first ROOTS checkRoot %d group0' % m if j == 0 else '  apply all_next ROOTS checkRoot %d %d group%d' % (i0, m, i0))
    out.append('theorem roots_checked : ROOTS.all checkRoot = true := by\n' + '\n'.join(body) + '\n  exact group%d\n' % n)
    E = re.sub(r'\b11\b', str(cap), E); assert E.count(T2) == 1
    out.append(E.replace(T2, str(T)).rstrip('\n') + '\n\nend CircP\n')
    gl = ', '.join('⟨%s%s, [%s]⟩' % (gen6v.GATE, op, str(x) if op == 'not' else '%d, %d' % (x, y)) for op, x, y in gates)
    nots = sum(1 for g in gates if g[0] == 'not'); REP = '(fun (i : Fin 6) (j : Fin 6) => Nat.testBit %d (6 * i.val + j.val))' % T
    out.append('def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[%s], %d⟩\n' % (gl, outw))
    out.append('''theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with %s <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_nots : PEqualNP.NotBracket.notCount wit ≤ %d := by
  decide +kernel

theorem wit_size : wit.size ≤ %d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents %s wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ %d ∧
  PEqualNP.Represents.Represents %s C) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact %s.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [%s.NT]⟩) hs hrep

end %s
''' % (' | '.join(['rfl'] * len(gates)), nots, V, REP, cap, REP, NS, NS, NS))
    m = re.search(r'notCount C ≤ (\d+)', stmt)
    if m: assert nots <= int(m.group(1)), 'the circuit has more NOT gates than the unit allows'
    up = ('⟨%s.wit, %s.wit_basis, %s.wit_back, %s%s.wit_size, %s.wit_rep⟩' % (NS, NS, NS, ('%s.wit_nots.trans (by decide), ' % NS) if m else '', NS, NS))
    low = ('fun C h1 h2 _ h3' if m else 'fun C h1 h2 h3') + ' => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => %s.no_smaller ⟨C, h1, h2, h, h3⟩)' % NS
    out.append('theorem %s : (\n%s\n) :=\n  ⟨%s,\n    %s⟩\n' % (NS, stmt.strip(), up, low))
    return '\n'.join(out)

def build(step, tmpl, vmax, work, log=print, time_secs=1500):
    """(text, V, facts) for a value unit of the family, or (None, None, why)."""
    m = re.search(r'Nat\.testBit (\d+) \(6 \* i\.val \+ j\.val\)', tmpl)
    if not m or '@@VALUE@@' not in tmpl or 'ReadsBack 12 C' not in tmpl: return None, None, 'not a row of this family'
    T = int(m.group(1)); mn = re.search(r'notCount C ≤ (\d+)', tmpl); maxnot = int(mn.group(1)) if mn else None
    ones, zeros = gen6v.cells_of(T)
    if not ones or not zeros: return None, None, 'a constant table'
    os.makedirs(work, exist_ok=True); name0 = 'V_time_' + step.replace('-', '_'); t0 = time.time()
    nproc = int(os.environ.get('GEN6V_NPROC', '2')); bound = [min(1, maxnot) if maxnot is not None else 1]
    # 1. and 2. together, for k = 9, 10, ...: a sub-grid is looked for, for every set of inputs, that rules out k
    # gates on that set.  The sets left without one are the only ones a circuit of k gates could read: SAT looks
    # for it there.  The first k with a circuit is the value; the sub-grids found for k - 1 are the plan.
    hit = None; prev = None
    for k in range(9, min(13, vmax) + 1):
        plans, none, sets = plans_for(T, k)
        log('at', k, 'gates:', len(plans), 'of', len(sets), 'sets of inputs are ruled out by a sub-grid |', int(time.time() - t0), 's')
        if none:
            hit = gen6v.sat_pool(T, k, none, bound, work, name0, 8, nproc) or gen6v.sat_pool(T, k, none, bound, work, name0, 60, nproc)
            if hit: break
        prev = (plans, none, sets)
    if hit is None: return None, None, 'no circuit of at most %d gates found (%d s)' % (min(13, vmax), int(time.time() - t0))
    if prev is None: return None, None, 'a circuit of 9 gates already: below the range prepared here'
    gates = hit[0]; V = len(gates); cap = V - 1; plans, none, sets = prev
    log('a circuit of', V, 'gates by SAT (inputs %s) after' % hit[1], int(time.time() - t0), 's |', len(none), 'sets of inputs at', cap, 'gates are left to the direct check')
    # 3. the kernel's own check of every root, timed
    name = step.replace('L-', 'V_').replace('-', '_') + '__k%d' % V
    lf = f'{work}/{name0}.log'; pf = f'{work}/{name0}.lean'
    open(pf, 'w').write(time_text(name0, T, cap, plans, lf))
    if os.path.exists(lf): os.remove(lf)
    tail = gen6v.lean_run(pf, time_secs)
    txt = open(lf).read() if os.path.exists(lf) else ''
    items = re.findall(r'^ITEM (\d+) (\d+) (\w+) (\d+)$', txt, re.M)
    if 'DONE' not in txt: return None, None, 'the timing run did not finish (%d roots done, %d s): %s' % (len(items), int(time.time() - t0), str(tail)[-120:])
    bad = [int(i) for i, ms, ok, ln in items if ok != 'true']
    if bad: return None, None, 'the check fails on %d of %d roots: a circuit of %d gates may exist' % (len(bad), len(items), cap)
    times = [int(ms) for i, ms, ok, ln in items]
    log('value', V, '| checks of', len(times), 'roots take', sum(times) // 1000, 's in the kernel, the longest', max(times) // 1000, 's |', int(time.time() - t0), 's')
    nots = sum(1 for g in gates if g[0] == 'not')
    text = render2(name, T, V, plans, times, gates, 11 + V, tmpl.replace('@@VALUE@@', str(V)))
    return text, V, dict(T=T, value=V, nots=nots, plans=len(plans), roots=len(times), kernel_s=sum(times) // 1000, bytes=len(text), plan_s=int(time.time() - t0))

if __name__ == '__main__' and sys.argv[1:2] == ['build']:
    import json
    step, tf, vmax, work, out = sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], sys.argv[6]
    text, V, facts = build(step, open(tf).read(), vmax, work, log=lambda *a: print(time.strftime('%H:%M:%S', time.gmtime()), *a, flush=True))
    if text is None: print('NO:', facts); sys.exit(1)
    open(out.replace('@@', str(V)), 'w').write(text); print('written:', json.dumps(facts)); sys.exit(0)
