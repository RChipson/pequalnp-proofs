import PEqualNP.Defs

/-! L-lib-7319.  Parts one to five are finite evaluations over the sixteen points and the sixteen subsets.
Part six: summing a polynomial over all sixteen points leaves only the coefficient of the full product modulo two,
which is zero, so the polynomial vanishes at the all-false point too; its coefficients are then zero one after the
other, smaller sets first.  Part seven: the sum of all sixteen characters is sixteen at the all-false point and zero
elsewhere. -/

namespace PEqualNP.Outside.L_lib_7319

def hw (v : Fin 4 → Bool) : ℕ := ((Finset.univ : Finset (Fin 4)).filter (fun i : Fin 4 => v i = true)).card

def mu (v : Fin 4 → Bool) : ℚ :=
  if hw v = 0 then (0 : ℚ)
  else if hw v = 1 then (3 : ℚ) / 32
  else if hw v = 2 then (2 : ℚ) / 32
  else if hw v = 3 then (1 : ℚ) / 32
  else (4 : ℚ) / 32

def walsh (S : Finset (Fin 4)) (v : Fin 4 → Bool) : ℚ :=
  Finset.prod S (fun k : Fin 4 => if v k = true then (-1 : ℚ) else (1 : ℚ))

def evalF2 (coeff : Finset (Fin 4) → ZMod 2) (v : Fin 4 → Bool) : ZMod 2 :=
  Finset.sum (Finset.univ : Finset (Finset (Fin 4))) (fun T : Finset (Fin 4) =>
    coeff T * Finset.prod T (fun j : Fin 4 => if v j = true then (1 : ZMod 2) else (0 : ZMod 2)))

theorem c1 : mu (fun _ : Fin 4 => false) = (0 : ℚ) := by decide +kernel

theorem c2 : ∀ y : Fin 4 → Bool, (∃ a : Fin 4, y a = true) → (0 : ℚ) < mu y := by decide +kernel

theorem c3 : Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) mu = (1 : ℚ) := by decide +kernel

theorem c4 : ∀ U : Finset (Fin 4), (U.card = 1 ∨ U.card = 2 ∨ U.card = 4) →
    Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh U z) = (0 : ℚ) := by
  decide +kernel

theorem c5 : ∀ V : Finset (Fin 4), V.card = 3 →
    Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh V z) = (-1 : ℚ) / 4 := by
  decide +kernel

theorem evalF2_eq (c : Finset (Fin 4) → ZMod 2) (p : Fin 4 → Bool) :
    evalF2 c p = Finset.sum (Finset.univ : Finset (Finset (Fin 4)))
      (fun T : Finset (Fin 4) => c T * (if ∀ j ∈ T, p j = true then (1 : ZMod 2) else 0)) := by
  unfold evalF2
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_boole]
  congr

theorem count_up : ∀ T : Finset (Fin 4),
    ((((Finset.univ : Finset (Fin 4 → Bool)).filter (fun p : Fin 4 → Bool => ∀ j ∈ T, p j = true)).card : ℕ) : ZMod 2)
      = if T = Finset.univ then 1 else 0 := by
  decide +kernel

theorem c6 : ∀ c : Finset (Fin 4) → ZMod 2,
    (∀ R : Finset (Fin 4), 3 < R.card → c R = (0 : ZMod 2)) →
    (∀ p : Fin 4 → Bool, (0 : ℚ) < mu p → evalF2 c p = (0 : ZMod 2)) →
    ∀ Q : Finset (Fin 4), c Q = (0 : ZMod 2) := by
  intro c h1 h2
  have hz : ∀ p : Fin 4 → Bool, p ≠ (fun _ => false) → evalF2 c p = 0 := by
    intro p hp
    apply h2
    apply c2
    by_contra hcon
    apply hp
    funext a
    cases h : p a
    · rfl
    · exact absurd ⟨a, h⟩ hcon
  have htot : Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun p => evalF2 c p) = c Finset.univ := by
    simp_rw [evalF2_eq]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Finset.sum_boole, count_up]
    simp
  have h0 : evalF2 c (fun _ => false) = 0 := by
    have hs : Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun p => evalF2 c p) = evalF2 c (fun _ => false) :=
      Finset.sum_eq_single _ (fun p _ hp => hz p hp) (fun h => absurd (Finset.mem_univ _) h)
    rw [← hs, htot]
    exact h1 _ (by decide)
  have hempty : c ∅ = 0 := by
    rw [evalF2_eq, Finset.sum_eq_single ∅] at h0
    · simpa using h0
    · intro T _ hT
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hno : ¬ (∀ j ∈ T, (false = true)) := fun h => Bool.false_ne_true (h j hj)
      rw [ite_eq_right hno, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  intro Q
  induction Q using Finset.strongInduction with
  | H Q ih =>
    by_cases hQ : Q = ∅
    · rw [hQ]; exact hempty
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
      have hp := h2 (fun j => decide (j ∈ Q)) (c2 _ ⟨a, by simpa using ha⟩)
      rw [evalF2_eq, Finset.sum_eq_single Q] at hp
      · have hall : ∀ j ∈ Q, decide (j ∈ Q) = true := fun j hj => by simpa using hj
        rw [ite_eq_left hall, mul_one] at hp
        exact hp
      · intro T _ hT
        by_cases hsub : T ⊆ Q
        · rw [ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hT⟩), zero_mul]
        · have hno : ¬ (∀ j ∈ T, decide (j ∈ Q) = true) := fun h => hsub (fun j hj => by simpa using h j hj)
          rw [ite_eq_right hno, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h

theorem walsh_sum : ∀ q : Fin 4 → Bool,
    Finset.sum (Finset.univ : Finset (Finset (Fin 4))) (fun W => walsh W q)
      = if q = (fun _ => false) then (16 : ℚ) else 0 := by
  decide +kernel

theorem mid_card : ∀ W : Finset (Fin 4), W ≠ ∅ → W ≠ Finset.univ → (W.card = 1 ∨ W.card = 2 ∨ W.card = 3) := by
  decide +kernel

theorem c7 : ∀ nu : (Fin 4 → Bool) → ℚ,
    nu (fun _ : Fin 4 => false) = (0 : ℚ) →
    Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) nu = (1 : ℚ) →
    (∀ W : Finset (Fin 4), (W.card = 1 ∨ W.card = 2 ∨ W.card = 3) →
      Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q : Fin 4 → Bool => nu q * walsh W q) = (0 : ℚ)) →
    Finset.sum (Finset.univ : Finset (Fin 4 → Bool))
      (fun r : Fin 4 → Bool => nu r * walsh (Finset.univ : Finset (Fin 4)) r) = (-1 : ℚ) := by
  intro nu h0 h1 h3
  have htot : Finset.sum (Finset.univ : Finset (Finset (Fin 4)))
      (fun W => Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q => nu q * walsh W q)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, walsh_sum]
    simp [h0]
  have hpair : Finset.sum (Finset.univ : Finset (Finset (Fin 4)))
      (fun W => Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q => nu q * walsh W q))
      = Finset.sum ({∅, Finset.univ} : Finset (Finset (Fin 4)))
          (fun W => Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q => nu q * walsh W q)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro W _ hW
    apply h3
    apply mid_card
    · intro h; apply hW; simp [h]
    · intro h; apply hW; simp [h]
  rw [hpair, Finset.sum_pair (by decide)] at htot
  have he : Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q => nu q * walsh ∅ q) = 1 := by
    simp [walsh, h1]
  rw [he] at htot
  linarith

end PEqualNP.Outside.L_lib_7319

theorem PEqualNP.Outside.L_lib_7319 : (
let hammingWeight (v : Fin 4 → Bool) : ℕ := ((Finset.univ : Finset (Fin 4)).filter (fun i : Fin 4 => v i = true)).card
let mu (v : Fin 4 → Bool) : ℚ :=
  if hammingWeight v = 0 then (0 : ℚ)
  else if hammingWeight v = 1 then (3 : ℚ) / 32
  else if hammingWeight v = 2 then (2 : ℚ) / 32
  else if hammingWeight v = 3 then (1 : ℚ) / 32
  else (4 : ℚ) / 32
let walsh (S : Finset (Fin 4)) (v : Fin 4 → Bool) : ℚ :=
  Finset.prod S (fun k : Fin 4 => if v k = true then (-1 : ℚ) else (1 : ℚ))
let evalF2 (coeff : Finset (Fin 4) → ZMod 2) (v : Fin 4 → Bool) : ZMod 2 :=
  Finset.sum (Finset.univ : Finset (Finset (Fin 4))) (fun T : Finset (Fin 4) =>
    coeff T * Finset.prod T (fun j : Fin 4 => if v j = true then (1 : ZMod 2) else (0 : ZMod 2)))
(mu (fun _ : Fin 4 => false) = (0 : ℚ)) ∧
(∀ y : Fin 4 → Bool, (∃ a : Fin 4, y a = true) → (0 : ℚ) < mu y) ∧
(Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) mu = (1 : ℚ)) ∧
(∀ U : Finset (Fin 4), (U.card = 1 ∨ U.card = 2 ∨ U.card = 4) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh U z) = (0 : ℚ)) ∧
(∀ V : Finset (Fin 4), V.card = 3 →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh V z) = (-1 : ℚ) / 4) ∧
(∀ c : Finset (Fin 4) → ZMod 2,
  (∀ R : Finset (Fin 4), 3 < R.card → c R = (0 : ZMod 2)) →
  (∀ p : Fin 4 → Bool, (0 : ℚ) < mu p → evalF2 c p = (0 : ZMod 2)) →
  ∀ Q : Finset (Fin 4), c Q = (0 : ZMod 2)) ∧
(∀ nu : (Fin 4 → Bool) → ℚ,
  nu (fun _ : Fin 4 => false) = (0 : ℚ) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) nu = (1 : ℚ) →
  (∀ W : Finset (Fin 4), (W.card = 1 ∨ W.card = 2 ∨ W.card = 3) →
    Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q : Fin 4 → Bool => nu q * walsh W q) = (0 : ℚ)) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun r : Fin 4 → Bool => nu r * walsh (Finset.univ : Finset (Fin 4)) r) = (-1 : ℚ))
) := by
  intro hammingWeight mu walsh evalF2
  exact ⟨PEqualNP.Outside.L_lib_7319.c1, PEqualNP.Outside.L_lib_7319.c2, PEqualNP.Outside.L_lib_7319.c3,
    PEqualNP.Outside.L_lib_7319.c4, PEqualNP.Outside.L_lib_7319.c5, PEqualNP.Outside.L_lib_7319.c6,
    PEqualNP.Outside.L_lib_7319.c7⟩
