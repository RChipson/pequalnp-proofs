#!/usr/bin/env python3
"""Rows "Six-bit table with low word A and high word B has an exact cover by at most k axis-aligned subcubes".

The statement: some set of at most k subcubes of {0,1}^6 (each coordinate fixed to 0, fixed to 1, or free) whose
union is exactly the set of true points of the 64-bit table A + B * 2^32.  The proof names the subcubes and Lean
checks the 64 points by `decide`.

A cover with the fewest subcubes is computed here: every subcube that lies inside the true points and is not
contained in a larger one (729 candidates at most), then a least selection that covers every true point (a SAT
search with a bound on the number selected, lowered until none exists or the row's k is reached).

The opposite row, ¬ (...), is answered by build_not: k + 1 true points no two of which fit in one subcube inside the
table, so that every cover needs more than k subcubes (the certificate exists for about five tables in six).

  python3 gencov.py <step id> <statement file> <out.lean>
Exit 0: file written.  Exit 1: no cover of at most k subcubes exists (the row is false).  Exit 2: not such a row."""
import itertools, re, sys

PAT = re.compile(r'^let code : \(Fin 6 → Bool\) → Nat := fun x => ∑ i : Fin 6, if x i then 2 \^ \(i : Nat\) else 0; '
                 r'∃ cover : Finset \(Fin 6 → Fin 3\), cover\.card ≤ (\d+) ∧ ∀ x : Fin 6 → Bool, '
                 r'\(Nat\.testBit \(\((\d+) : Nat\) \+ \((\d+) : Nat\) \* 4294967296\) \(code x\) = true ↔ '
                 r'∃ cube ∈ cover, ∀ i : Fin 6, cube i = \(2 : Fin 3\) ∨ cube i = \(if x i then 1 else 0\)\)$')

def parse(stmt):
    m = PAT.match(' '.join(stmt.split()))
    if not m: return None
    return int(m.group(1)), int(m.group(2)) + int(m.group(3)) * 4294967296

def points(cube):
    free = [i for i in range(6) if cube[i] == 2]
    base = sum(1 << i for i in range(6) if cube[i] == 1)
    return [base | sum(1 << free[j] for j in range(len(free)) if m >> j & 1) for m in range(1 << len(free))]

def cover(T, k):
    """A list of at most k subcubes whose union is the set of true points of T, or None."""
    on = {x for x in range(64) if T >> x & 1}
    if not on: return []
    imps = []
    for cube in itertools.product((0, 1, 2), repeat=6):
        ps = points(cube)
        if all(p in on for p in ps): imps.append((cube, frozenset(ps)))
    # the largest ones only (prime): a subcube inside another adds nothing
    prime = [(c, s) for c, s in imps if not any(s < s2 for _, s2 in imps)]
    # greedy first, then SAT with a bound when greedy needs more than k
    left = set(on); chosen = []
    while left:
        c, s = max(prime, key=lambda cs: len(cs[1] & left)); chosen.append(c); left -= s
    if len(chosen) <= k: return chosen
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc
    n = len(prime)
    cl = [[j + 1 for j, (_, s) in enumerate(prime) if p in s] for p in on]
    enc = CardEnc.atmost(lits=list(range(1, n + 1)), bound=k, top_id=n)
    with Cadical153(bootstrap_with=cl + enc.clauses) as sv:
        if not sv.solve(): return None
        model = set(l for l in sv.get_model() if 0 < l <= n)
    return [prime[j - 1][0] for j in sorted(model)]

def fooling(T, need):
    """`need` true points of T no two of which lie in one subcube inside the true points (the subcube they span
    holds a false point), or None.  Each subcube of a cover then holds at most one of them."""
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc
    on = [x for x in range(64) if T >> x & 1]
    def span_inside(x, y):
        bits = [i for i in range(6) if (x ^ y) >> i & 1]
        for m in range(1 << len(bits)):
            z = x
            for j, b in enumerate(bits):
                if m >> j & 1: z ^= 1 << b
            if not T >> z & 1: return False
        return True
    idx = {x: i + 1 for i, x in enumerate(on)}
    if len(on) < need: return None
    cl = [[-idx[x], -idx[y]] for x, y in itertools.combinations(on, 2) if span_inside(x, y)]
    enc = CardEnc.atleast(lits=list(idx.values()), bound=need, top_id=len(on))
    with Cadical153(bootstrap_with=cl + enc.clauses) as sv:
        if not sv.solve(): return None
        m = set(l for l in sv.get_model() if 0 < l <= len(on))
    return [x for x in on if idx[x] in m][:need]

# The opposite rows the plain certificate misses: weights 0, 1 or 2 on the true points such that every subcube inside
# the table carries at most 2 and the total exceeds 2k (found by a SAT search); then k subcubes cannot cover them.
def primes(T):
    on={x for x in range(64) if T>>x&1}; imps=[]
    for cube in itertools.product((0,1,2),repeat=6):
        ps=points(cube)
        if all(p in on for p in ps): imps.append(frozenset(ps))
    return on,[s for s in imps if not any(s<s2 for s2 in imps)]
def weights(T,k,M=2):
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc
    on,pr=primes(T); on=sorted(on); var={}; n=0
    for x in on:
        for j in range(M): n+=1; var[(x,j)]=n
    cl=[[-var[(x,j+1)],var[(x,j)]] for x in on for j in range(M-1)]; top=n
    for s in pr:
        lits=[var[(x,j)] for x in s for j in range(M)]
        if len(lits)>M:
            e=CardEnc.atmost(lits=lits,bound=M,top_id=top); top=max(top,e.nv); cl+=e.clauses
    e=CardEnc.atleast(lits=list(var.values()),bound=M*k+1,top_id=top); cl+=e.clauses
    with Cadical153(bootstrap_with=cl) as sv:
        if not sv.solve(): return None
        m=set(l for l in sv.get_model() if l>0)
    return {x:sum(1 for j in range(M) if var[(x,j)] in m) for x in on}

def num(v): return f'(({v % 4294967296} : Nat) + ({v // 4294967296} : Nat) * 4294967296)'
def build_weighted(step, stmt):
    inner=stmt.strip()
    if not (inner.startswith('¬ (') and inner.endswith(')')): return None,'not a row of this family'
    pr=parse(inner[3:-1])
    if pr is None: return None,'not a row of this family'
    k,T=pr
    if cover(T,k) is not None: return None,'a cover exists'
    w=weights(T,k,2)
    if w is None: return None,'no half weights'
    M1=sum(1<<x for x,v in w.items() if v>=1); M2=sum(1<<x for x,v in w.items() if v>=2)
    name=step.replace('-','_'); NS='PEqualNP.Outside.'+name; TT=num(T)
    CODE='(∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)'
    FIT='(∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))'
    FITC=lambda a: '(∀ i : Fin 6, (Fin.cons (%d : Fin 3) rest : Fin 6 → Fin 3) i = (2 : Fin 3) ∨ (Fin.cons (%d : Fin 3) rest : Fin 6 → Fin 3) i = (if x i then 1 else 0))' % (a,a)
    text=f"""import PEqualNP.Defs

/-! {step}.  Each true point of the table gets a weight 0, 1 or 2 (two bit masks below).  Every subcube that lies
inside the table carries total weight at most 2, and the weights add up to more than 2 * {k}; so no {k} subcubes
inside the table can cover every weighted point. -/

namespace {NS}

def w (x : Fin 6 → Bool) : ℕ :=
  (if Nat.testBit {num(M1)} {CODE} = true then 1 else 0) +
  (if Nat.testBit {num(M2)} {CODE} = true then 1 else 0)

set_option maxRecDepth 100000 in
theorem w_total : {2*k+1} ≤ ∑ x : Fin 6 → Bool, w x := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem w_on : ∀ x : Fin 6 → Bool, 0 < w x → Nat.testBit {TT} {CODE} = true := by
  decide +kernel

"""+''.join(f"""set_option maxRecDepth 100000 in
theorem w_cube_{a} : ∀ rest : Fin 5 → Fin 3,
    (∀ x : Fin 6 → Bool, {FITC(a)} → Nat.testBit {TT} {CODE} = true) →
    (∑ x : Fin 6 → Bool, if {FITC(a)} then w x else 0) ≤ 2 := by
  decide +kernel

""" for a in range(3))+f"""theorem w_cube : ∀ cube : Fin 6 → Fin 3,
    (∀ x : Fin 6 → Bool, {FIT} → Nat.testBit {TT} {CODE} = true) →
    (∑ x : Fin 6 → Bool, if {FIT} then w x else 0) ≤ 2 := by
  intro cube
  obtain ⟨a, rest, rfl⟩ : ∃ (a : Fin 3) (rest : Fin 5 → Fin 3), cube = Fin.cons a rest :=
    ⟨cube 0, Fin.tail cube, (Fin.cons_self_tail cube).symm⟩
  fin_cases a
  · exact w_cube_0 rest
  · exact w_cube_1 rest
  · exact w_cube_2 rest

end {NS}

theorem {NS} : (
{inner}
) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hin : ∀ cube ∈ cover, ∀ x : Fin 6 → Bool, {FIT} → Nat.testBit {TT} {CODE} = true :=
    fun cube hc x hx => (hcov x).mpr ⟨cube, hc, hx⟩
  have h1 : ∀ x : Fin 6 → Bool, {NS}.w x ≤ ∑ cube ∈ cover, (if {FIT} then {NS}.w x else 0) := by
    intro x
    by_cases hw : {NS}.w x = 0
    · rw [hw]
      exact Nat.zero_le _
    · obtain ⟨c0, hc, hx⟩ := (hcov x).mp ({NS}.w_on x (Nat.pos_of_ne_zero hw))
      have e : {NS}.w x = (fun cube : Fin 6 → Fin 3 => if {FIT} then {NS}.w x else 0) c0 := (ite_eq_left hx).symm
      exact e.le.trans (Finset.single_le_sum (f := fun cube : Fin 6 → Fin 3 => if {FIT} then {NS}.w x else 0)
        (fun _ _ => Nat.zero_le _) hc)
  have h2 : ∑ x : Fin 6 → Bool, {NS}.w x ≤ ∑ x : Fin 6 → Bool, ∑ cube ∈ cover, (if {FIT} then {NS}.w x else 0) :=
    Finset.sum_le_sum (fun x _ => h1 x)
  rw [Finset.sum_comm] at h2
  have h3 : ∑ cube ∈ cover, ∑ x : Fin 6 → Bool, (if {FIT} then {NS}.w x else 0) ≤ ∑ cube ∈ cover, 2 :=
    Finset.sum_le_sum (fun cube hc => {NS}.w_cube cube (hin cube hc))
  rw [Finset.sum_const, smul_eq_mul] at h3
  have h4 := {NS}.w_total
  omega
"""
    return text, dict(k=k, side='no cover', weights=sum(w.values()))

def build_not(step, stmt):
    """The opposite row, ¬ (... cover.card ≤ k ...): k + 1 true points no two of which fit in one subcube inside the
    table (found by a SAT search), so that every cover needs more than k subcubes.  (text, facts) or (None, why)."""
    inner = stmt.strip()
    if not (inner.startswith('¬ (') and inner.endswith(')')): return None, 'not a row of this family'
    pr = parse(inner[3:-1])
    if pr is None: return None, 'not a row of this family'
    k, T = pr
    if cover(T, k) is not None: return None, 'a cover of at most %d subcubes exists (this side is false)' % k
    Sx = fooling(T, k + 1)
    if Sx is None:
        text, facts = build_weighted(step, stmt)
        if text is not None: return text, facts
        return None, 'no %d points that pairwise exclude a common subcube, and no weights either: these certificates do not apply' % (k + 1)
    name = step.replace('-', '_'); NS = 'PEqualNP.Outside.' + name
    vec = lambda x: '![' + ', '.join('true' if x >> i & 1 else 'false' for i in range(6)) + ']'
    TT = f'(({T % 4294967296} : Nat) + ({T // 4294967296} : Nat) * 4294967296)'
    text = f"""import PEqualNP.Defs

namespace {NS}

def S : Finset (Fin 6 → Bool) := {{{', '.join(vec(x) for x in Sx)}}}

set_option maxRecDepth 100000 in
theorem S_card : S.card = {k + 1} := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem S_on : ∀ x ∈ S, Nat.testBit {TT} (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem S_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z : Fin 6 → Bool,
    Nat.testBit {TT} (∑ i : Fin 6, if z i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i : Fin 6, z i = x i ∨ z i = y i := by
  decide +kernel

end {NS}

theorem {NS} : (
{inner}
) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have key : ∀ x ∈ {NS}.S, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) :=
    fun x hx => (hcov x).mp ({NS}.S_on x hx)
  choose! f hf using key
  have inj : Set.InjOn f ({NS}.S : Set (Fin 6 → Bool)) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨z, hz, hzi⟩ := {NS}.S_sep x hx y hy hne
    have hzc : ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if z i then 1 else 0) := by
      refine ⟨f x, (hf x hx).1, fun i => ?_⟩
      rcases hzi i with e | e
      · rw [e]; exact (hf x hx).2 i
      · rw [e, hxy]; exact (hf y hy).2 i
    have ht := (hcov z).mpr hzc
    rw [hz] at ht
    exact Bool.noConfusion ht
  have hle := Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1) inj
  have hc := {NS}.S_card
  omega
"""
    return text, dict(k=k, side='no cover', points=k + 1)

def build(step, stmt):
    if stmt.strip().startswith('¬ ('): return build_not(step, stmt)
    pr = parse(stmt)
    if pr is None: return None, 'not a row of this family'
    k, T = pr
    cv = cover(T, k)
    if cv is None: return None, 'no cover of at most %d subcubes exists' % k
    # the check here, before Lean's: the union of the subcubes is the set of true points
    un = set()
    for c in cv: un |= set(points(c))
    assert un == {x for x in range(64) if T >> x & 1} and len(set(cv)) == len(cv) <= k
    name = step.replace('-', '_'); NS = 'PEqualNP.Outside.' + name
    lits = ', '.join('![' + ', '.join(map(str, c)) + ']' for c in cv) if cv else ''
    cov = '{' + lits + '}' if cv else '∅'
    text = f'''import PEqualNP.Defs

namespace {NS}

def cover : Finset (Fin 6 → Fin 3) := {cov}

set_option maxRecDepth 100000 in
theorem cover_card : cover.card ≤ {k} := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cover_exact : ∀ x : Fin 6 → Bool,
    (Nat.testBit (({T % 4294967296} : Nat) + ({T // 4294967296} : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  decide +kernel

end {NS}

theorem {NS} : (
{stmt.strip()}
) := by
  intro code
  exact ⟨{NS}.cover, {NS}.cover_card, {NS}.cover_exact⟩
'''
    return text, dict(k=k, cubes=len(cv))

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]
    text, facts = build(step, open(sf).read())
    if text is None:
        print(facts); sys.exit(2 if facts == 'not a row of this family' else 1)
    open(out, 'w').write(text); print('written:', facts); sys.exit(0)
