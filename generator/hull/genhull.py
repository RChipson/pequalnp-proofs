#!/usr/bin/env python3
"""Rows "Relation N on K classes: the 0/1 points of its hull modulo m are (not) exactly the relation".

The statement: rel is a set of 0/1 points on K coordinates, given by the numbers of its points (or of the points
outside it); a point x is in the hull modulo m when some coefficients c over rel, with values in ZMod m, sum to 1 and
give x coordinate by coordinate.  The row says hull m rel = rel, its twin says the opposite; one of the two is true.

  exactly      for every 0/1 point outside rel an affine form a0 + a1 x1 + ... + aK xK (mod m) that is 0 on all of
               rel and not 0 at the point.  A point of the hull is 0 under every such form (the coefficients sum to
               1 and reproduce the point), so it is no point outside rel.  A few forms cover all outside points;
               Lean checks them over all 2^K points by `decide`, in natural numbers modulo m (the same check in
               ZMod 3 and ZMod 4 ran out of memory on seven classes), and a cast carries the result to ZMod m.
  not exactly  a 0/1 point outside rel and coefficients over rel that give it; Lean checks the sums.

Which side is true is computed here (the span of the vectors (1, p), p in rel, in (Z/m)^(K+1), by closure); the
program writes the file only for the true side.

  python3 genhull.py <step id> <statement file> <out.lean>
Exit 0: file written.  Exit 1: the statement is the false side.  Exit 2: not a row of this family."""
import itertools, re, sys

PAT = re.compile(r'^(¬ \()?let rel : Finset \(Fin (\d+) → Bool\) :=\s+Finset\.univ\.filter \(fun p => \(\(∑ i : Fin \2, if p i = true then 2 \^ \(i : Nat\) else 0 : Nat\) ∈ \(\{([0-9, ]*)\} : Finset Nat\) ↔ \(([01]) : Nat\) = 1\)\)\s+let bit .*hull (\d+) rel = rel\)?$', re.S)

# (second wording, posted 1 Dec 12:59: "Relation N on K classes equals / differs from the set of 0/1 points of its
# hull modulo m": the same content with rel named last and the equation the other way round, rel = hull m rel)
PAT2 = re.compile(r'^(¬ \()?let bit .*let rel : Finset \(Fin (\d+) → Bool\) :=\s+Finset\.univ\.filter \(fun p => \(\(∑ i : Fin \2, if p i = true then 2 \^ \(i : Nat\) else 0 : Nat\) ∈ \(\{([0-9, ]*)\} : Finset Nat\) ↔ \(([01]) : Nat\) = 1\)\)\s+rel = hull (\d+) rel\)?$', re.S)

def second(stmt): return PAT.match(stmt.strip()) is None and PAT2.match(stmt.strip()) is not None

def parse(stmt):
    m = PAT.match(stmt.strip()) or PAT2.match(stmt.strip())
    if not m: return None
    neg = bool(m.group(1)); K = int(m.group(2)); S = set(int(x) for x in m.group(3).split(',') if x.strip()); b = int(m.group(4)); k = int(m.group(5))
    if neg != stmt.strip().endswith('rel)'): return None
    rel = sorted(x for x in range(1 << K) if (x in S) == (b == 1))
    return neg, K, k, rel

def span(K, k, rel):
    """The span of the vectors (1, p), p in rel, in (Z/k)^(K+1), as a dict vector -> coefficients (a dict p -> c)."""
    vec = lambda p: (1,) + tuple(p >> i & 1 for i in range(K))
    seen = {(0,) * (K + 1): {}}
    frontier = [(0,) * (K + 1)]
    gens = [(p, vec(p)) for p in rel]
    while frontier:
        nxt = []
        for v in frontier:
            cv = seen[v]
            for p, g in gens:
                w = tuple((a + b) % k for a, b in zip(v, g))
                if w not in seen:
                    c = dict(cv); c[p] = (c.get(p, 0) + 1) % k
                    seen[w] = c; nxt.append(w)
        frontier = nxt
    return seen

def forms(K, k, rel, outside):
    """A short list of affine forms (a0, a1..aK) mod k, each 0 on all of rel, such that every point of `outside`
    is non-zero under one of them; None if some point has no such form."""
    relv = [(1,) + tuple(p >> i & 1 for i in range(K)) for p in rel]
    ann = []
    # all forms vanishing on rel: built coordinate by coordinate would be faster; K <= 7 and k <= 4 give at most
    # 4^8 = 65536 candidates, filtered point by point
    cands = itertools.product(range(k), repeat=K + 1)
    for a in cands:
        if all(sum(x * y for x, y in zip(a, v)) % k == 0 for v in relv): ann.append(a)
    left = set(outside); chosen = []
    val = lambda a, x: (a[0] + sum(a[i + 1] * (x >> i & 1) for i in range(K))) % k
    while left:
        best = max(ann, key=lambda a: sum(1 for x in left if val(a, x) != 0), default=None)
        if best is None: return None
        hit = {x for x in left if val(best, x) != 0}
        if not hit: return None
        chosen.append(best); left -= hit
    return chosen

HEAD = '''import PEqualNP.Defs

namespace PEqualNP.Outside.@NAME@

theorem form_zero {K k : ℕ} (R : Finset (Fin K → Bool)) (x : Fin K → Bool) (c : (Fin K → Bool) → ZMod k)
    (bit : Bool → ZMod k)
    (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i))
    (a0 : ZMod k) (a : Fin K → ZMod k) (hv : ∀ p ∈ R, a0 + ∑ i, a i * bit (p i) = 0) :
    a0 + ∑ i, a i * bit (x i) = 0 := by
  have e : a0 + ∑ i, a i * bit (x i) = ∑ p ∈ R, c p * (a0 + ∑ i, a i * bit (p i)) := by
    have s1 : ∑ p ∈ R, c p * (a0 + ∑ i, a i * bit (p i)) = (∑ p ∈ R, c p) * a0 + ∑ p ∈ R, ∑ i, a i * (c p * bit (p i)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [s1, h1, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, h2 i]
  rw [e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hv p hp, mul_zero])

'''

def vecK(a): return '![' + ', '.join(str(x) for x in a) + ']'

def build(step, stmt):
    pr = parse(stmt)
    if pr is None: return None, 'not a row of this family'
    neg, K, k, rel = pr
    name = step.replace('-', '_')
    relset = set(rel)
    outside = [x for x in range(1 << K) if x not in relset]
    sp = span(K, k, rel)
    inhull = [x for x in outside if (1,) + tuple(x >> i & 1 for i in range(K)) in sp]
    exact = not inhull
    if exact == neg: return None, 'the false side of the pair'
    idx = f'(∑ i : Fin {K}, if p i = true then 2 ^ (i : Nat) else 0 : Nat)'
    head = HEAD.replace('@NAME@', name)
    if not neg:
        fs = forms(K, k, rel, outside)
        if fs is None: return None, 'no separating forms found'
        L = '[' + ', '.join(f'({a[0]}, ({vecK(a[1:])} : Fin {K} → ℕ))' for a in fs) + ']'
        body = head + f'''def bitk (v : Bool) : ZMod {k} := if v then 1 else 0

def bitN (v : Bool) : ℕ := if v then 1 else 0

theorem cast_form (a0 : ℕ) (a : Fin {K} → ℕ) (x : Fin {K} → Bool) :
    ((a0 + ∑ i, a i * bitN (x i) : ℕ) : ZMod {k}) = (a0 : ZMod {k}) + ∑ i, (a i : ZMod {k}) * bitk (x i) := by
  simp only [bitN, bitk]
  push_cast
  rfl

def forms : List (ℕ × (Fin {K} → ℕ)) := {L}

def inRel (p : Fin {K} → Bool) : Prop := @REL@

instance : DecidablePred inRel := fun p => by unfold inRel; infer_instance

set_option maxRecDepth 100000 in
theorem on_rel : ∀ f ∈ forms, ∀ p : Fin {K} → Bool, inRel p → (f.1 + ∑ i, f.2 i * bitN (p i)) % {k} = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem off_rel : ∀ x : Fin {K} → Bool, (∀ f ∈ forms, (f.1 + ∑ i, f.2 i * bitN (x i)) % {k} = 0) → inRel x := by
  decide +kernel

end PEqualNP.Outside.{name}

theorem PEqualNP.Outside.{name} : @STMT@ := by
  @INTRO@
  have hrel : ∀ p : Fin {K} → Bool, p ∈ rel ↔ PEqualNP.Outside.{name}.inRel p := fun p => by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, PEqualNP.Outside.{name}.inRel]
  have hbit : ∀ v : Bool, bit {k} v = PEqualNP.Outside.{name}.bitk v := fun v => rfl
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, h1, h2⟩
    rw [hrel]
    apply PEqualNP.Outside.{name}.off_rel
    intro f hf
    have hz := PEqualNP.Outside.{name}.form_zero rel x c PEqualNP.Outside.{name}.bitk h1 (fun i => by simpa only [hbit] using h2 i)
      (f.1 : ZMod {k}) (fun i => ((f.2 i : ℕ) : ZMod {k}))
      (fun p hp => by
        rw [← PEqualNP.Outside.{name}.cast_form]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (PEqualNP.Outside.{name}.on_rel f hf p ((hrel p).mp hp))))
    rw [← PEqualNP.Outside.{name}.cast_form] at hz
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · simp [hx]
    · simp [hx]
'''
        rel_pred = f'({idx} ∈ ({{{", ".join(map(str, sorted(_S(stmt))))}}} : Finset Nat) ↔ ({_B(stmt)} : Nat) = 1)'
        body = body.replace('@REL@', rel_pred).replace('@STMT@', indent(stmt)).replace('@INTRO@', 'intro bit InHull hull rel\n  symm' if second(stmt) else 'intro rel bit InHull hull')
        return body, dict(side='exactly', K=K, k=k, rel=len(rel), forms=len(fs))
    # the opposite: a point outside rel that the coefficients give
    x0 = inhull[0]; c = sp[(1,) + tuple(x0 >> i & 1 for i in range(K))]
    c = {p: v for p, v in c.items() if v % k}
    cf = 'fun p => ' + ''.join(f'if {idx} = {p} then {v} else ' for p, v in sorted(c.items())) + '0'
    xv = '![' + ', '.join('true' if x0 >> i & 1 else 'false' for i in range(K)) + ']'
    body = head + f'''def x0 : Fin {K} → Bool := {xv}

def c0 : (Fin {K} → Bool) → ZMod {k} := {cf}

end PEqualNP.Outside.{name}

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.{name} : {indent(stmt)} := by
  intro h
  dsimp only at h
  have hx : PEqualNP.Outside.{name}.x0 ∈ Finset.filter (fun p : Fin {K} → Bool => ({idx} ∈ ({{{', '.join(map(str, sorted(_S(stmt))))}}} : Finset Nat) ↔ ({_B(stmt)} : Nat) = 1)) Finset.univ := by
    rw [{'h' if second(stmt) else '← h'}]
    refine (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.{name}.c0, ?_, ?_⟩
    · beta_reduce
      decide +kernel
    · beta_reduce
      decide +kernel
  exact absurd hx (by decide +kernel)
'''
    return body, dict(side='not exactly', K=K, k=k, rel=len(rel), x0=x0, support=len(c))

def indent(stmt):
    # (the posted text between brackets, each on a line of its own: without them Lean stops reading the term at
    # the first line that starts at the left margin)
    return '(\n' + stmt.strip() + '\n)'

def _S(stmt): return [int(x) for x in (PAT.match(stmt.strip()) or PAT2.match(stmt.strip())).group(3).split(',') if x.strip()]
def _B(stmt): return int((PAT.match(stmt.strip()) or PAT2.match(stmt.strip())).group(4))

if __name__ == '__main__':
    step, sf, out = sys.argv[1:4]
    text, facts = build(step, open(sf).read())
    if text is None:
        print(facts); sys.exit(1 if facts == 'the false side of the pair' else 2)
    open(out, 'w').write(text); print('written:', facts); sys.exit(0)
