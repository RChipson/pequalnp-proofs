#!/usr/bin/env python3
"""Rows "Six-bit table with low word A and high word B has an exact cover by at most k axis-aligned subcubes".

The statement: some set of at most k subcubes of {0,1}^6 (each coordinate fixed to 0, fixed to 1, or free) whose
union is exactly the set of true points of the 64-bit table A + B * 2^32.  The proof names the subcubes and Lean
checks the 64 points by `decide`.

A cover with the fewest subcubes is computed here: every subcube that lies inside the true points and is not
contained in a larger one (729 candidates at most), then a least selection that covers every true point (a SAT
search with a bound on the number selected, lowered until none exists or the row's k is reached).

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

def build(step, stmt):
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
