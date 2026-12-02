"""Six-by-six tables on one active row and one active column: exact gate counts (value units).

The lower-bound engine is not ours.  It is the text of the merged proof V_meta_125205__k11 (Erik Byrwa, pull request
138498 upstream), which builds on the engine of V_meta_124620__k12 (bose317, pull request 135471, credited in those
files as Apache 2): every pair (true cell, false cell) is a row; a circuit of at most c gates gives a "live" set of
input behaviours from which the goal behaviour is built in c steps using every wire; the roots (sets of inputs) are
refuted by the kernel, heavy ones after one or two expansions.  This generator supplies, for another table: the pair
list and the twelve input words, the tree of kernel checks (sized from running times measured with the same
definitions), and a circuit of the least size found by a SAT search."""
import os, re, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__))
ENGINE = os.path.join(HERE, 'engine_125205.txt')        # the merged file, as it stands upstream
NAME0 = 'V_meta_125205__k11'

def cells_of(T):
    val = lambda c: T >> (6 * c[0] + c[1]) & 1
    allc = [(i, j) for i in range(6) for j in range(6)]
    return [c for c in allc if val(c)], [c for c in allc if not val(c)]

def pairs_of(T):
    """Every (true cell, false cell), in the order of the merged file: first the pairs in one row or one column."""
    ones, zeros = cells_of(T)
    near = sorted((a, b) for a in ones for b in zeros if a[0] == b[0] or a[1] == b[1])
    far = sorted((a, b) for a in ones for b in zeros if a[0] != b[0] and a[1] != b[1])
    return near + far

def big(v):
    limbs = []
    while True:
        limbs.append(v & (2 ** 64 - 1)); v >>= 64
        if not v: break
    s = '(0x%x)' % limbs[-1]
    if len(limbs) == 1: return '0x%x' % limbs[-1]
    for i, l in enumerate(reversed(limbs[:-1])):
        s = 'Nat.lor (Nat.shiftLeft %s 64) 0x%x' % (s if i == 0 else '(' + s + ')', l)
    return s

def data(T):
    pr = pairs_of(T); P = len(pr); rows = [a for a, b in pr] + [b for a, b in pr]
    words = []
    for i in range(12):
        w = 0
        for r, c in enumerate(rows):
            if (c[0] == i) if i < 6 else (c[1] == i - 6): w |= 1 << r
        words.append(w)
    consts = [2 ** P - 1, 2 ** P, 2 ** (2 * P) - 1, (2 ** (2 * P) - 1) ^ (2 ** P - 1)] + words
    return P, rows, consts
if __name__ == '__main__' and sys.argv[1:2] == ['selftest']:
    s = open(ENGINE).read(); T = 11797180649
    P, rows, consts = data(T)
    m = re.search(r'def rows2P : List \(Fin 6 × Fin 6\) := \[(.*?)\]\n', s, re.S)
    theirs = [tuple(map(int, x)) for x in re.findall(r'\((\d),(\d)\)', m.group(1))]
    print('P', P, 'rows equal', rows == theirs)
    for i, c in enumerate(consts):
        line = re.search(r'^def bigNat_%d : Nat := (.*)$' % i, s, re.M).group(1)
        print(i, line == big(c), end='; ')
        if line != big(c): print('\n', line[:150], '\n', big(c)[:150])

def witness(T, k, maxnot=None, secs=120, seed=0, use=None):
    """An AND/OR/NOT circuit of exactly k gates (fan-in two; a NOT gate reads one wire; at most maxnot NOT gates when
    that is given) right on the 36 inputs with one row and one column on: (gates, output wire), None (none exists) or
    'timeout'.  The encoding is the one of generator/sidefive/gen5c.py, with the bound on NOT gates added."""
    n = 6; N = 12; cells = [(u, v) for u in range(n) for v in range(n)]; R = len(cells)
    inp = lambda j, r: (cells[r][0] == j) if j < n else (cells[r][1] == j - n)
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cl = []
    v = [[new() for _ in range(R)] for _ in range(k)]
    opA, opO, opN = [new() for _ in range(k)], [new() for _ in range(k)], [new() for _ in range(k)]
    sa, sb = [], []
    for g in range(k):
        cl += [[opA[g], opO[g], opN[g]], [-opA[g], -opO[g]], [-opA[g], -opN[g]], [-opO[g], -opN[g]]]
        W = N + g; a = [new() for _ in range(W)]; b = [new() for _ in range(W)]; sa.append(a); sb.append(b)
        cl += [a[:], b[:]]
        for i in range(W):
            for j in range(i + 1, W): cl += [[-a[i], -a[j]], [-b[i], -b[j]]]
        for i in range(W):
            for j in range(i + 1): cl.append([opN[g], -a[i], -b[j]])
            cl.append([-opN[g], -a[i], b[i]])
        A = [new() for _ in range(R)]; B = [new() for _ in range(R)]
        for j in range(W):
            for r in range(R):
                for sel, t in ((a[j], A[r]), (b[j], B[r])):
                    if j < N: cl.append([-sel, t] if inp(j, r) else [-sel, -t])
                    else: cl += [[-sel, -t, v[j - N][r]], [-sel, t, -v[j - N][r]]]
        for r in range(R):
            y, x, z = v[g][r], A[r], B[r]
            cl += [[-opA[g], y, -x, -z], [-opA[g], -y, x], [-opA[g], -y, z], [-opO[g], -y, x, z], [-opO[g], y, -x], [-opO[g], y, -z],
                   [-opN[g], y, x], [-opN[g], -y, -x]]
    for r, (u, w) in enumerate(cells): cl.append([v[k - 1][r] if T >> (n * u + w) & 1 else -v[k - 1][r]])
    for g in range(k - 1): cl.append([sa[h][N + g] for h in range(g + 1, k)] + [sb[h][N + g] for h in range(g + 1, k)])
    if use is not None:
        # exactly these inputs are read: each of them at least once, the others never
        for j in range(N):
            if j in use: cl.append([sa[h][j] for h in range(k)] + [sb[h][j] for h in range(k)])
            else: cl += [[-sa[h][j]] for h in range(k)] + [[-sb[h][j]] for h in range(k)]
    if maxnot is not None:
        if maxnot == 0: cl += [[-x] for x in opN]
        else:
            from pysat.card import CardEnc
            e = CardEnc.atmost(lits=opN, bound=maxnot, top_id=nv[0]); cl += e.clauses; nv[0] = max(nv[0], e.nv)
    fd, path = tempfile.mkstemp(suffix='.cnf'); os.close(fd)
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    try: r = subprocess.run(['cadical', '-q', '-t', str(int(secs)), '--seed=%d' % seed] + os.environ.get('CADICAL_ARGS', '').split() + [path], capture_output=True, text=True)
    finally: os.unlink(path)
    if r.returncode == 20: return None
    if r.returncode != 10: return 'timeout'
    model = {int(x) for line in r.stdout.split('\n') if line.startswith('v') for x in line.split()[1:] if int(x) > 0}
    gates = []
    for g in range(k):
        x = [j for j in range(N + g) if sa[g][j] in model][0]; y = [j for j in range(N + g) if sb[g][j] in model][0]
        gates.append(('not', x, x) if opN[g] in model else ('and' if opA[g] in model else 'or', x, y))
    for r, (u, w) in enumerate(cells):           # replayed here before anything is written
        ws = [inp(j, r) for j in range(N)]
        for op, x, y in gates: ws.append((not ws[x]) if op == 'not' else (ws[x] and ws[y]) if op == 'and' else (ws[x] or ws[y]))
        assert ws[-1] == bool(T >> (n * u + w) & 1)
    assert maxnot is None or sum(1 for g in gates if g[0] == 'not') <= maxnot
    return gates, N + k - 1

HB = 'set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in\n'
RD = 'set_option maxRecDepth 100000 in\n'
T0 = '11797180649'

def split_engine():
    s = open(ENGINE).read()
    a0 = s.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity'); a1 = s.index('def rows2P')
    b0 = s.index('def oneRow'); b1 = s.index('def INP2P')
    c0 = s.index('theorem all_step'); c1 = s.index(HB + 'theorem rk0_0')
    d0 = s.index('lemma roots_ok'); d1 = s.index('end CircP')
    return s[a0:a1], s[b0:b1], s[b1:c0], s[c0:c1], s[d0:d1]

def head_text(name, T, cap, nt=True):
    """The file up to and including the definition of ROOTS and the data lemmas (everything before the checks)."""
    A, B, R, C, D = split_engine(); P, rows, consts = data(T)
    assert A.count('def P : ℕ := 323') == 1 and A.count('def NT : Bool := true') == 1
    A = A.replace('def P : ℕ := 323', 'def P : ℕ := %d' % P).replace('def NT : Bool := true', 'def NT : Bool := %s' % ('true' if nt else 'false'))
    R = re.sub(r'\b10\b', str(cap), R); assert R.count(T0) == 1; R = R.replace(T0, str(T))
    out = 'import PEqualNP.Defs\n\nnamespace PEqualNP.Outside.%s\n' % name
    out += ''.join('def bigNat_%d : Nat := %s\n' % (i, big(c)) for i, c in enumerate(consts)) + '\n'
    out += A + 'def rows2P : List (Fin 6 × Fin 6) := [' + ','.join('(%d,%d)' % c for c in rows) + ']\n' + B + R
    return out

def plan_text(name, T, cap, thr, logfile, top, nt=True):
    """A Lean file that times, in the kernel, the engine's search on every root with cap gates, and expands a root
    that takes longer than thr milliseconds (and so on below it).  The plan of the checks is written to logfile."""
    A, B, R, C, D = split_engine(); P, rows, consts = data(T)
    A = A.replace('def P : ℕ := 323', 'def P : ℕ := %d' % P).replace('def NT : Bool := true', 'def NT : Bool := %s' % ('true' if nt else 'false'))
    R = R[:R.index('def okRoot')] + '''def okRootC (c : ℕ) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (c + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (c + 1)) l) M60 &&
    (if NT && Nat.beq l.length c then disjPair l else true)
def ROOTSC (c : ℕ) : List (List ℕ) := INP2P.sublists.filter (okRootC c)
'''
    # (the circuit section is left out: only the definitions the checks use are needed here)
    assert A.rstrip().endswith('section CircP') or 'section CircP' in A
    A = A[:A.index('section CircP')]
    out = 'import PEqualNP.Defs\n\nnamespace PEqualNP.Outside.%s\n' % name
    out += ''.join('def bigNat_%d : Nat := %s\n' % (i, big(c)) for i, c in enumerate(consts)) + '\n' + A + R
    return out + '''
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
def evalB (s : String) : TermElabM (Bool × Nat) := do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term s with
    | .ok x => pure x
    | .error e => throwError e
  let e ← instantiateMVars (← elabTerm stx (some (mkConst ``Bool)))
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure (fun _ => Kernel.whnf env {} e)
  let t1 ← IO.monoMsNow
  match r with
  | .ok v => pure (v.isConstOf ``Bool.true, t1 - t0)
  | .error _ => throwError "the kernel could not evaluate the term"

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

open Lean Elab Meta Term in
def listsOf (s : String) : TermElabM (List (List Nat)) := do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term s with
    | .ok x => pure x
    | .error e => throwError e
  let e ← instantiateMVars (← elabTerm stx none)
  match listList? env e with
  | some l => pure l
  | none => throwError "the kernel could not list the lists"

def lit (l : List Nat) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

/-- where the search says yes: follow it down to the goal, writing each list of words on the way; the number of
gates used below this list -/
open Lean Elab Meta Term in
partial def descendL (h : IO.FS.Handle) (goal cap : Nat) (ws : List Nat) : TermElabM (Option Nat) := do
  h.putStrLn s!"WIT {cap} {ws}"
  h.flush
  if ws == [goal] then return some 0
  if cap < 2 then return some 1
  let kids ← listsOf s!"(expand {cap - 1} [{lit ws}])"
  for kid in kids do
    let ok ← if kid == [goal] then pure true else (do
      let (b, _) ← evalB s!"nopt {cap - 1} {lit kid}"
      pure b)
    if ok then
      match ← descendL h goal (cap - 1) kid with
      | some g => return some (g + 1)
      | none => pure ()
  return none

/-- one list: every item timed (in the given order); a circuit read off if the search succeeds on one (its size is
returned); else the heavy items expanded in the same way -/
open Lean Elab Meta Term in
partial def planL (h : IO.FS.Handle) (goal cap : Nat) (path : String) (lists : Array (List Nat)) (order : Array Nat)
    (thr : Nat) : TermElabM (Option Nat × Array Nat) := do
  h.putStrLn s!"LIST {path} {cap} {lists.size} 0"
  h.flush
  let mut times : Array Nat := Array.replicate lists.size 0
  let mut heavy : Array Nat := #[]
  for i in order do
    let l := lists[i]!
    let (ok, ms) ← evalB s!"nopt {cap} {lit l}"
    h.putStrLn s!"ITEM {path} {i} {ms} {ok} false"
    h.flush
    times := times.set! i ms
    if ok then
      h.putStrLn s!"FOUND {path} {i}"
      match ← descendL h goal cap l with
      | some g => return (some g, times)
      | none => throwError "the search says a circuit exists but the descent found none"
    if ms > thr && cap ≥ 2 && l != [goal] then heavy := heavy.push i
  for i in heavy do
    let kids ← listsOf s!"(expand {cap - 1} [{lit lists[i]!}])"
    let ka := kids.toArray
    let (r, _) ← planL h goal (cap - 1) s!"{path}.{i}" ka (Array.range ka.size) thr
    if r.isSome then return (r, times)
  return (none, times)

set_option maxHeartbeats 0 in
open Lean Elab Meta Term in
#eval show TermElabM Unit from do
  let h ← IO.FS.Handle.mk "%s" .write
  let gl ← listsOf "[[M60]]"
  let goal := (gl.headD []).headD 0
  let mut c := %d
  let mut prev : List (List Nat × Nat) := []
  repeat
    h.putStrLn s!"ROUND {c}"
    h.flush
    let roots := (← listsOf s!"(ROOTSC {c})").toArray
    -- the sets that were hardest to refute one gate lower come first, then the larger sets
    let key := fun (i : Nat) => ((prev.lookup roots[i]!).getD 0, (roots[i]!).length)
    let order := (Array.range roots.size).qsort (fun a b =>
      (key a).1 > (key b).1 || ((key a).1 == (key b).1 && (key a).2 > (key b).2))
    for i in order do
      h.putStrLn s!"ROOT {c} {i} {roots[i]!}"
    h.flush
    let (r, times) ← planL h goal c "R" roots order %d
    match r with
    | some g =>
      h.putStrLn s!"SIZE {g}"
      h.putStrLn "DONE"
      break
    | none =>
      h.putStrLn s!"ROUNDOK {c}"
      if c ≥ %d then
        h.putStrLn "STOPPED"
        break
      prev := (List.range roots.size).map (fun i => (roots[i]!, times[i]!))
      c := c + 1
  h.flush
end PEqualNP.Outside.%s
''' % (logfile, cap, thr, top, name)

def read_plan(text):
    """From the planner's log: (plan of the last round the search failed on, its cap, the chain of the circuit found
    one round later, the size of that circuit, state) with state 'done', 'first' (a circuit already in the first
    round), 'none' (no circuit up to the top) or 'cut' (the run did not finish)."""
    rounds = {}; ok = set(); cap = None; cur = []; chain = []; size = None; state = 'cut'; first = None
    for line in text.split('\n'):
        w = line.split()
        if w[:1] == ['ROUND']:
            cap = int(w[1]); rounds[cap] = {}; cur = []
            if first is None: first = cap
        elif w[:1] == ['LIST']: rounds[cap][w[1]] = dict(cap=int(w[2]), n=int(w[3]), byi={})
        elif w[:1] == ['ITEM']: rounds[cap][w[1]]['byi'][int(w[2])] = (int(w[3]), w[4] == 'true', w[5] == 'true')
        elif w[:1] == ['ROUNDOK']: ok.add(int(w[1]))
        elif w[:1] == ['WIT']: cur.append((int(w[1]), [int(x) for x in re.findall(r'\d+', line.split(None, 2)[2])]))
        elif w[:1] == ['SIZE']: chain = cur; size = int(w[1])
        elif w[:1] == ['DONE']: state = 'done'
        elif w[:1] == ['STOPPED']: state = 'none'
    if state != 'done': return None, cap, [], None, state
    if cap == first or (cap - 1) not in ok: return None, cap, chain, size, 'first'
    plan = rounds[cap - 1]
    for p, node in plan.items():
        assert sorted(node['byi']) == list(range(node['n'])), ('the plan is not complete at', p)
        node['items'] = [node['byi'][i] for i in range(node['n'])]
    return plan, cap - 1, chain, size, 'done'

def emit(plan, path, expr, out, counter, budget, maxchunk=40):
    """The kernel checks for one list of the plan (the lemmas go to out); the name of the lemma for the whole list."""
    node = plan[path]; cap = node['cap']; name = 'rk%d' % counter[0]; counter[0] += 1
    pred = '(fun l => !nopt %d l)' % cap; steps = []; items = node['items']; n = node['n']; i = j = 0
    while i < n:
        assert not items[i][1], 'the search succeeds on an item: a circuit of this size may exist'
        child = '%s.%d' % (path, i); one = '((%s.drop %d).take 1)' % (expr, i)
        if child in plan:
            out.append(HB + 'theorem %s_%d_g : %s.all (fun ws => !(ws == [M60])) = true := by decide +kernel' % (name, j, one))
            sub = emit(plan, child, '(expand %d %s)' % (cap - 1, one), out, counter, budget, maxchunk)
            out.append(RD + 'theorem %s_%d : %s.all %s = true :=\n  expand_refute %d %s %s_%d_g %s' % (name, j, one, pred, cap - 2, one, name, j, sub))
            steps.append((i, 1, '%s_%d' % (name, j))); i += 1; j += 1; continue
        m = 0; tot = 0
        while i + m < n and ('%s.%d' % (path, i + m)) not in plan and (m == 0 or tot + items[i + m][0] <= budget) and m < maxchunk:
            tot += items[i + m][0]; m += 1
        out.append(HB + 'theorem %s_%d : ((%s.drop %d).take %d).all %s = true := by decide +kernel' % (name, j, expr, i, m, pred))
        steps.append((i, m, '%s_%d' % (name, j))); i += m; j += 1
    out.append(HB + 'theorem %s_end : (%s.drop %d).isEmpty = true := by decide +kernel' % (name, expr, n))
    body = '(all_nil_of (%s.drop %d) %s %s_end)' % (expr, n, pred, name)
    for i0, m, nm in reversed(steps): body = '(all_step %s %s %d %d %s %s)' % (expr, pred, i0, m, nm, body)
    out.append(RD + 'theorem %s : %s.all %s = true :=\n  %s' % (name, expr, pred, body))
    return name

GATE = 'PEqualNP.CircuitLowerBounds.GateOp.'
def render(name, T, V, plan, gates, outw, stmt, budget=1500, nt=True):
    """The whole file: engine, data, checks for cap V - 1, the circuit of V gates, and the unit's own statement."""
    A, B, R, C, D = split_engine(); cap = V - 1; NS = 'PEqualNP.Outside.' + name
    out = ['/-! %s.  The lower-bound engine is the text of the merged proof V_meta_125205__k11 (Erik Byrwa, pull request\n138498), which builds on the engine of V_meta_124620__k12 (bose317, pull request 135471, Apache 2).  New here: the pair\nlist and the input words of this table, the tree of kernel checks, and the circuit. -/\n' + head_text(name, T, cap, nt) + C.rstrip('\n')]
    out[0] = out[0].replace('/-! ', 'import PEqualNP.Defs\n\n/-! ', 1).replace('-/\nimport PEqualNP.Defs\n\n', '-/\n', 1)
    lem = []; top = emit(plan, 'R', 'ROOTS', lem, [0], budget); assert top == 'rk0'
    out += lem
    D = re.sub(r'\b10\b', str(cap), D); assert D.count(T0) == 1; out.append(D.replace(T0, str(T)).rstrip('\n') + '\n\nend CircP')
    gl = ', '.join('⟨%s%s, [%s]⟩' % (GATE, op, str(x) if op == 'not' else '%d, %d' % (x, y)) for op, x, y in gates)
    nots = sum(1 for g in gates if g[0] == 'not'); REP = '(fun (i : Fin 6) (j : Fin 6) => Nat.testBit %d (6 * i.val + j.val))' % T
    out.append('def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[%s], %d⟩' % (gl, outw))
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
    # the unit's own statement: with or without a bound on the NOT gates
    m = re.search(r'notCount C ≤ (\d+)', stmt)
    if m: assert nots <= int(m.group(1)), 'the circuit has more NOT gates than the unit allows'
    up = ('⟨%s.wit, %s.wit_basis, %s.wit_back, %s%s.wit_size, %s.wit_rep⟩' % (NS, NS, NS, ('%s.wit_nots.trans (by decide), ' % NS) if m else '', NS, NS))
    low = ('fun C h1 h2 _ h3' if m else 'fun C h1 h2 h3') + ' => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => %s.no_smaller ⟨C, h1, h2, h, h3⟩)' % NS
    out.append('theorem %s : (\n%s\n) :=\n  ⟨%s,\n    %s⟩\n' % (NS, stmt.strip(), up, low))
    return '\n'.join(out)

def circuit_from_chain(T, chain):
    """The circuit behind a descent of the engine's search: chain is the lists of words, the set of inputs first."""
    P, rows, consts = data(T); M60, M2 = consts[0], consts[2]; words = consts[4:]
    cur = set(chain[0][1]); wire = {w: words.index(w) for w in cur}; gates = []
    def step(z, gone):
        for a in sorted(cur):
            if (M2 ^ a) == z and gone <= {a}: return ('not', a, a)
        for a in sorted(cur):
            for b in sorted(cur):
                if a < b and gone <= {a, b}:
                    if a & b == z: return ('and', a, b)
                    if a | b == z: return ('or', a, b)
        return None
    for cap, L in chain[1:]:
        K = set(L); new = [z for z in K if z not in cur]
        assert len(new) == 1, 'a step of the descent does not add exactly one word'
        g = step(new[0], cur - K); assert g, 'a step of the descent is not a gate'
        gates.append((g[0], wire[g[1]], wire[g[2]])); wire[new[0]] = 11 + len(gates); cur = K
    if cur != {M60}:
        g = step(M60, set(cur)); assert g, 'the last list does not give the goal in one gate'
        gates.append((g[0], wire[g[1]], wire[g[2]])); wire[M60] = 11 + len(gates)
    for u in range(6):                                  # replayed on the 36 inputs before anything is written
        for v in range(6):
            ws = [(u == j) if j < 6 else (v == j - 6) for j in range(12)]
            for op, x, y in gates: ws.append((not ws[x]) if op == 'not' else (ws[x] and ws[y]) if op == 'and' else (ws[x] or ws[y]))
            assert ws[wire[M60]] == bool(T >> (6 * u + v) & 1), 'the circuit read off is wrong'
    assert wire[M60] == 11 + len(gates)
    return gates, 11 + len(gates)

def lean_run(path, secs):
    env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
    try: r = subprocess.run(['lake', 'env', 'lean', path], cwd='/home/user/pequalnp-proofs/lean', capture_output=True, text=True, timeout=secs, env=env)
    except subprocess.TimeoutExpired: return 'timeout'
    return (r.stdout + r.stderr)[-600:]

def input_sets(T, c, nt=True):
    """The sets of inputs a circuit of at most c gates can read (the engine's roots, without its last condition):
    at most c + 1 inputs; every (true cell, false cell) pair is told apart by one of them, and when there are
    c + 1 of them (no gate to spare) by one that is on at the true cell."""
    ones, zeros = cells_of(T); out = []
    for m in range(1, 4096):
        U = [i for i in range(12) if m >> i & 1]; s = len(U)
        if s > c + 1: continue
        US = set(U); tight = (s == c + 1) or not nt
        ok = True
        for (i, j) in ones:
            for (i2, j2) in zeros:
                if tight: sep = (i != i2 and i in US) or (j != j2 and (6 + j) in US)
                else: sep = (i != i2 and (i in US or i2 in US)) or (j != j2 and ((6 + j) in US or (6 + j2) in US))
                if not sep: ok = False; break
            if not ok: break
        if ok: out.append(U)
    # (the circuits found so far read nine or ten inputs: the smaller sets are tried first)
    return sorted(out, key=lambda U: (len(U), U))

def sat_pool(T, k, sets, bounds, work, tag, secs, nproc=3, deadline=None):
    """One SAT search for each set of inputs and each bound on NOT gates, nproc at a time: the first circuit found."""
    import json
    jobs = [(U, b) for b in bounds for U in sets]; running = []; found = None
    try:
        while (jobs or running) and found is None:
            while jobs and len(running) < nproc:
                U, b = jobs.pop(0); of = f'{work}/{tag}.sat{k}_{len(jobs)}'
                if os.path.exists(of): os.remove(of)
                pr = subprocess.Popen([sys.executable, os.path.abspath(__file__), 'witness', str(T), str(k), str(b), of, str(secs), ','.join(map(str, U))],
                                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=dict(os.environ, CADICAL_ARGS='--sat'))
                running.append((pr, of))
            time.sleep(0.5)
            for pr, of in list(running):
                if pr.poll() is None: continue
                running.remove((pr, of))
                try: q = json.load(open(of))
                except Exception: q = None
                if os.path.exists(of): os.remove(of)
                if q and q.get('gates') and found is None: found = ([tuple(g) for g in q['gates']], q.get('use'))
            if deadline and time.time() > deadline: break
    finally:
        for pr, of in running:
            if pr.poll() is None: pr.kill()
    return found

def build(step, tmpl, vmax, work, log=print, thr=3000, budget=5000, plan_secs=1500, top=11, sat_secs=10):
    """(text, V, facts) for a value unit of the family whose value is at most top, or (None, None, why).
    (The engine text used here refutes ten gates in a few minutes; eleven gates is beyond it in the time we have.)"""
    m = re.search(r'Nat\.testBit (\d+) \(6 \* i\.val \+ j\.val\)', tmpl)
    if not m or '@@VALUE@@' not in tmpl or 'ReadsBack 12 C' not in tmpl: return None, None, 'not a row of this family'
    T = int(m.group(1)); mn = re.search(r'notCount C ≤ (\d+)', tmpl); maxnot = int(mn.group(1)) if mn else None
    ones, zeros = cells_of(T)
    if not ones or not zeros: return None, None, 'a constant table'
    os.makedirs(work, exist_ok=True); name0 = 'V_plan_' + step.replace('-', '_'); t0 = time.time()
    # 1. a circuit of top gates by SAT: one short search for each set of inputs it could read
    k = min(top, vmax); bounds = [b for b in (1, 2) if maxnot is None or b <= maxnot] or [0]
    sets = input_sets(T, k)
    # (with the right set of inputs the search answers in a few seconds: a quick pass over every set, then a longer
    # one; the bound on NOT gates is the unit's own, or one)
    nproc = int(os.environ.get('GEN6V_NPROC', '2'))
    hit = sat_pool(T, k, sets, bounds[:1], work, name0, 3, nproc)
    if hit is None: hit = sat_pool(T, k, sets, bounds[:1], work, name0, sat_secs, nproc)
    if hit is None: return None, None, 'no circuit of %d gates in the short searches over %d sets of inputs (%d s): the value is probably larger' % (k, len(sets), int(time.time() - t0))
    gates = hit[0]; log('a circuit of', k, 'gates by SAT (inputs %s) after' % hit[1], int(time.time() - t0), 's')
    # 2. the engine from a low cap up to one gate below: every round must fail (that last round is the plan of the
    #    checks); if the search succeeds on the way, the smaller circuit is read off it
    c0 = min(9, k - 2); env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
    lf = f'{work}/{name0}.log'; pf = f'{work}/{name0}.lean'
    for attempt in range(3):
        open(pf, 'w').write(plan_text(name0, T, c0, thr, lf, k - 1))
        if os.path.exists(lf): os.remove(lf)
        tail = lean_run(pf, plan_secs)
        txt = open(lf).read() if os.path.exists(lf) else ''
        if 'STOPPED' in txt and ('ROUNDOK %d' % (k - 1)) in txt:
            mark = 'ROUNDOK %d' % (k - 1)
            plan, cap, chain, size, state = read_plan(txt[:txt.index(mark) + len(mark)] + '\nROUND %d\nSIZE %d\nDONE\n' % (k, k)); break
        plan, cap, chain, size, state = read_plan(txt)
        if state == 'done' and chain: gates, _ = circuit_from_chain(T, chain); break
        if state == 'first' and size and size >= 4: c0 = max(2, size - 3); continue
        break
    if state != 'done': return None, None, 'the plan run did not give a plan (%s, cap %s, %d s): %s' % (state, cap, int(time.time() - t0), str(tail)[-100:])
    V = len(gates); outw = 11 + V; nots = sum(1 for g in gates if g[0] == 'not')
    if V != cap + 1: return None, None, 'the circuit has %d gates but the last failed cap was %d' % (V, cap)
    if maxnot is not None and nots > maxnot: return None, None, 'the circuit of %d gates has %d NOT gates, the unit allows %d' % (V, nots, maxnot)
    log('value', V, '(%d NOT)' % nots, '| plan of', sum(len(n['items']) for n in plan.values()), 'items in', int(time.time() - t0), 's')
    name = step.replace('L-', 'V_').replace('-', '_') + '__k%d' % V
    text = render(name, T, V, plan, gates, outw, tmpl.replace('@@VALUE@@', str(V)), budget)
    return text, V, dict(T=T, value=V, nots=nots, checks=text.count('decide +kernel'), bytes=len(text), plan_s=int(time.time() - t0))

if __name__ == '__main__' and sys.argv[1:2] == ['witness']:
    import json
    T, k, mn, outf = int(sys.argv[2]), int(sys.argv[3]), (None if sys.argv[4] == 'x' else int(sys.argv[4])), sys.argv[5]
    secs = int(sys.argv[6]) if len(sys.argv) > 6 else 3000
    use = set(int(x) for x in sys.argv[7].split(',')) if len(sys.argv) > 7 else None
    q = witness(T, k, mn, secs, 0, use)
    json.dump(dict(gates=[list(g) for g in q[0]], use=sorted(use) if use else None) if isinstance(q, tuple) else dict(gates=None, why=str(q)), open(outf + '.tmp', 'w')); os.replace(outf + '.tmp', outf)
    sys.exit(0)

if __name__ == '__main__' and sys.argv[1:2] == ['build']:
    import json
    step, tf, vmax, work, out = sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], sys.argv[6]
    text, V, facts = build(step, open(tf).read(), vmax, work, log=lambda *a: print(time.strftime('%H:%M:%S', time.gmtime()), *a, flush=True))
    if text is None: print('NO:', facts); sys.exit(1)
    open(out.replace('@@', str(V)), 'w').write(text); print('written:', json.dumps(facts)); sys.exit(0)
