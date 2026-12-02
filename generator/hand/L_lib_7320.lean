import PEqualNP.Defs

/-! L-lib-7320.  Backwards: after renaming rows by `p` and columns by `q` the matrix has ones on the diagonal and zeros
above it; a permutation other than the identity moves some index up, so only the identity contributes.
Forwards: exactly one permutation `σ0` has all its entries equal to one.  Say `i` points to `j` when `i ≠ j` and the
entry in row `i`, column `σ0 j` is one.  Every non-empty set of rows has a row pointing to no row of the set: otherwise
each row of the set points to another one, some subset is mapped onto itself by this choice, and following the choice
on that subset gives a second permutation with all entries one.  Listing the rows by taking such a row first, again and
again, gives `p`; and `q` is `σ0` after `p`. -/

namespace PEqualNP.Outside.L_lib_7320

theorem perm_le_id_aux {n : ℕ} (τ : Equiv.Perm (Fin n)) (H : ∀ i, τ i ≤ i) :
    ∀ k : ℕ, ∀ i : Fin n, i.val = k → τ i = i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i h
    rcases lt_or_eq_of_le (H i) with hlt | heq
    · have h2 : τ (τ i) = τ i := ih (τ i).val (by rw [← h]; exact hlt) (τ i) rfl
      exact τ.injective h2
    · exact heq

theorem perm_le_id {n : ℕ} (τ : Equiv.Perm (Fin n)) (H : ∀ i, τ i ≤ i) : ∀ i, τ i = i :=
  fun i => perm_le_id_aux τ H i.val i rfl

theorem backward {n : ℕ} (A : Fin n → Fin n → ℕ) (p q : Equiv.Perm (Fin n))
    (h1 : ∀ i : Fin n, A (p i) (q i) = 1) (h0 : ∀ i j : Fin n, i < j → A (p i) (q j) = 0) :
    Finset.univ.sum (fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A i (σ i))) = 1 := by
  have hre : Finset.univ.sum (fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A i (σ i)))
      = Finset.univ.sum (fun τ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A (p i) (q (τ i)))) := by
    rw [← Equiv.sum_comp ((Equiv.mulLeft q).trans (Equiv.mulRight p⁻¹))
      (fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A i (σ i)))]
    apply Finset.sum_congr rfl
    intro τ _
    rw [← Equiv.prod_comp p (fun i : Fin n => A i (((Equiv.mulLeft q).trans (Equiv.mulRight p⁻¹)) τ i))]
    apply Finset.prod_congr rfl
    intro i _
    simp
  rw [hre, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [h1]
  · intro τ _ hτ
    have hex : ∃ i, i < τ i := by
      by_contra hcon
      apply hτ
      apply Equiv.ext
      intro i
      have h3 := perm_le_id τ (fun i => not_lt.mp (fun h => hcon ⟨i, h⟩)) i
      rw [h3]
      rfl
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 i (τ i) hi)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem stable_subset {α : Type} [DecidableEq α] (g : α → α) :
    ∀ T : Finset α, T.Nonempty → (∀ i ∈ T, g i ∈ T) → ∃ S : Finset α, S.Nonempty ∧ S ⊆ T ∧ S.image g = S := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hne hcl
    by_cases heq : T.image g = T
    · exact ⟨T, hne, Finset.Subset.refl _, heq⟩
    · have hsub : T.image g ⊆ T := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hcl i hi
      have hss : T.image g ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
      obtain ⟨S, hS1, hS2, hS3⟩ := ih (T.image g) hss (hne.image g)
        (fun i hi => Finset.mem_image_of_mem g (hsub hi))
      exact ⟨S, hS1, hS2.trans hsub, hS3⟩

def patch {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin n) (i : Fin n) : Fin n := if i ∈ S then g i else i

theorem patch_in {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin n) (i : Fin n) (h : i ∈ S) : patch S g i = g i := by
  simp [patch, h]

theorem patch_out {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin n) (i : Fin n) (h : i ∉ S) : patch S g i = i := by
  simp [patch, h]

theorem patch_inj {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin n) (hS : S.image g = S) :
    Function.Injective (patch S g) := by
  have hinj : Set.InjOn g ↑S := Finset.card_image_iff.mp (by rw [hS])
  have hmem : ∀ a ∈ S, g a ∈ S := by
    intro a ha
    have h := Finset.mem_image_of_mem g ha
    rw [hS] at h
    exact h
  intro a b hab
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rw [patch_in S g a ha, patch_in S g b hb] at hab
    exact hinj ha hb hab
  · rw [patch_in S g a ha, patch_out S g b hb] at hab
    exact absurd (hab ▸ hmem a ha) hb
  · rw [patch_out S g a ha, patch_in S g b hb] at hab
    exact absurd (hab ▸ hmem b hb) ha
  · rw [patch_out S g a ha, patch_out S g b hb] at hab
    exact hab

theorem forward {n : ℕ} (A : Fin n → Fin n → ℕ) (hA : ∀ i j, A i j ≤ 1)
    (hperm : Finset.univ.sum (fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A i (σ i))) = 1) :
    ∃ (p q : Equiv.Perm (Fin n)),
      (∀ i : Fin n, A (p i) (q i) = 1) ∧ (∀ i j : Fin n, i < j → A (p i) (q j) = 0) := by
  obtain ⟨σ0, -, hσ0⟩ : ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      Finset.univ.prod (fun i : Fin n => A i (σ i)) ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [hperm]
    exact one_ne_zero
  have hone : ∀ i, A i (σ0 i) = 1 := by
    intro i
    have h1 := hA i (σ0 i)
    have h2 : A i (σ0 i) ≠ 0 := fun h => hσ0 (Finset.prod_eq_zero (Finset.mem_univ i) h)
    omega
  have huniq : ∀ σ : Equiv.Perm (Fin n), (∀ i, A i (σ i) = 1) → σ = σ0 := by
    intro σ hσ
    by_contra hne
    have h2 : (Finset.univ.prod (fun i : Fin n => A i (σ0 i))) + Finset.univ.prod (fun i : Fin n => A i (σ i)) ≤ 1 := by
      have h3 := Finset.sum_le_sum_of_subset
        (f := fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A i (σ i)))
        (Finset.subset_univ ({σ0, σ} : Finset (Equiv.Perm (Fin n))))
      rw [Finset.sum_pair (Ne.symm hne), hperm] at h3
      exact h3
    have e1 : Finset.univ.prod (fun i : Fin n => A i (σ0 i)) = 1 := Finset.prod_eq_one (fun i _ => hone i)
    have e2 : Finset.univ.prod (fun i : Fin n => A i (σ i)) = 1 := Finset.prod_eq_one (fun i _ => hσ i)
    rw [e1, e2] at h2
    omega
  have hsink : ∀ U : Finset (Fin n), U.Nonempty → ∃ i ∈ U, ∀ j ∈ U, ¬ (i ≠ j ∧ A i (σ0 j) = 1) := by
    intro U hU
    by_contra hcon
    have hall : ∀ i, ∃ j, i ∈ U → (j ∈ U ∧ i ≠ j ∧ A i (σ0 j) = 1) := by
      intro i
      by_cases hi : i ∈ U
      · by_contra h
        apply hcon
        refine ⟨i, hi, fun j hj hR => h ⟨j, fun _ => ⟨hj, hR⟩⟩⟩
      · exact ⟨i, fun h => absurd h hi⟩
    choose g hg using hall
    obtain ⟨S, hS1, hS2, hS3⟩ := stable_subset g U hU (fun i hi => (hg i hi).1)
    have hσ' : ∀ i, A i (((Equiv.ofBijective (patch S g)
        (Finite.injective_iff_bijective.mp (patch_inj S g hS3))).trans σ0) i) = 1 := by
      intro i
      rw [Equiv.trans_apply, Equiv.ofBijective_apply]
      by_cases hi : i ∈ S
      · rw [patch_in S g i hi]
        exact (hg i (hS2 hi)).2.2
      · rw [patch_out S g i hi]
        exact hone i
    have heq := huniq _ hσ'
    obtain ⟨s, hs⟩ := hS1
    have h3 := congrArg (fun σ : Equiv.Perm (Fin n) => σ s) heq
    simp only [Equiv.trans_apply, Equiv.ofBijective_apply] at h3
    rw [patch_in S g s hs] at h3
    exact (hg s (hS2 hs)).2.1 (σ0.injective h3).symm
  have hlist : ∀ U : Finset (Fin n), ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = U ∧
      l.Pairwise (fun x y => ¬ (x ≠ y ∧ A x (σ0 y) = 1)) := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      by_cases hU : U.Nonempty
      · obtain ⟨i, hiU, hi⟩ := hsink U hU
        obtain ⟨l, hl1, hl2, hl3⟩ := ih (U.erase i) (Finset.erase_ssubset hiU)
        refine ⟨i :: l, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hl1⟩
          intro hmem
          have h := List.mem_toFinset.mpr hmem
          rw [hl2] at h
          exact (Finset.mem_erase.mp h).1 rfl
        · rw [List.toFinset_cons, hl2, Finset.insert_erase hiU]
        · rw [List.pairwise_cons]
          refine ⟨?_, hl3⟩
          intro y hy
          have h := List.mem_toFinset.mpr hy
          rw [hl2] at h
          exact hi y (Finset.mem_of_mem_erase h)
      · refine ⟨[], List.nodup_nil, ?_, List.Pairwise.nil⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hU
        rw [hU]
        rfl
  obtain ⟨l, hl1, hl2, hl3⟩ := hlist Finset.univ
  have hlen : l.length = n := by
    have h := List.toFinset_card_of_nodup hl1
    rw [hl2, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hpinj : Function.Injective (fun a : Fin n => l.get (Fin.cast hlen.symm a)) := by
    intro a b hab
    exact Fin.cast_injective _ ((List.Nodup.get_inj_iff hl1).mp hab)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hpinj),
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hpinj)).trans σ0, ?_, ?_⟩
  · intro i
    exact hone _
  · intro i j hij
    have hpw := List.pairwise_iff_get.mp hl3 (Fin.cast hlen.symm i) (Fin.cast hlen.symm j) hij
    have hne : l.get (Fin.cast hlen.symm i) ≠ l.get (Fin.cast hlen.symm j) :=
      fun h => (ne_of_lt hij) (hpinj h)
    have h1 := hA (l.get (Fin.cast hlen.symm i)) (σ0 (l.get (Fin.cast hlen.symm j)))
    have h2 : A (l.get (Fin.cast hlen.symm i)) (σ0 (l.get (Fin.cast hlen.symm j))) ≠ 1 := fun h => hpw ⟨hne, h⟩
    show A (l.get (Fin.cast hlen.symm i)) (σ0 (l.get (Fin.cast hlen.symm j))) = 0
    omega

end PEqualNP.Outside.L_lib_7320

theorem PEqualNP.Outside.L_lib_7320 : (
∀ (n : ℕ) (A : Fin n → Fin n → ℕ),
  (∀ i j, A i j ≤ 1) →
  ((Finset.univ.sum (fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A i (σ i))) = 1) ↔
    ∃ (p q : Equiv.Perm (Fin n)),
      (∀ i : Fin n, A (p i) (q i) = 1) ∧
      (∀ i j : Fin n, i < j → A (p i) (q j) = 0))
) := by
  intro n A hA
  constructor
  · intro h
    exact PEqualNP.Outside.L_lib_7320.forward A hA h
  · rintro ⟨p, q, h1, h0⟩
    exact PEqualNP.Outside.L_lib_7320.backward A p q h1 h0
