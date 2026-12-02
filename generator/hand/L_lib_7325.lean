import PEqualNP.Defs

/-! L-lib-7325.  Some of the columns form a basis of the column space; there are `r` of them and each has at most `d`
non-zero entries.  The set `S` of rows where one of these columns is non-zero has at most `r * d` elements and holds
the support of every vector of the column space, so of every column; by symmetry it holds both ends of every non-zero
entry.  The non-zero entries are then counted column by column, and the entries above the diagonal are matched with
their mirror images below it. -/

theorem PEqualNP.Outside.L_lib_7325 : (
∀ (n d : ℕ) (A : Fin n → Fin n → ZMod 2),
  (∀ i1 j1 : Fin n, A i1 j1 = A j1 i1) →
  (∀ c : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun k : Fin n => A k c ≠ (0 : ZMod 2))).card ≤ d) →
  let colSpace : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun col : Fin n => fun row : Fin n => A row col))
  let r : ℕ := Module.finrank (ZMod 2) colSpace
  let activeVerts : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun u : Fin n => ∃ v : Fin n, A u v ≠ (0 : ZMod 2))
  let nonzeroPairs : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p : Fin n × Fin n => A p.1 p.2 ≠ (0 : ZMod 2))
  let upperPairs : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ A q.1 q.2 ≠ (0 : ZMod 2))
  (∃ S : Finset (Fin n),
    S.card ≤ r * d ∧
    (∀ w : Fin n → ZMod 2, w ∈ colSpace → ∀ x : Fin n, w x ≠ (0 : ZMod 2) → x ∈ S) ∧
    (∀ a b : Fin n, A a b ≠ (0 : ZMod 2) → a ∈ S ∧ b ∈ S)) ∧
  activeVerts.card ≤ r * d ∧
  nonzeroPairs.card ≤ r * d * d ∧
  ((∀ t : Fin n, A t t = (0 : ZMod 2)) → 2 * upperPairs.card ≤ r * d * d)
) := by
  intro n d A hsym hdeg colSpace r activeVerts nonzeroPairs upperPairs
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (K := ZMod 2)
    (t := Set.range (fun col : Fin n => fun row : Fin n => A row col))
  have hbfin : b.Finite := (Set.finite_range _).subset hbsub
  haveI : Fintype ↥b := hbfin.fintype
  have hr : Fintype.card ↥b = r := by
    have h := finrank_span_eq_card (R := ZMod 2) hbli
    rw [Subtype.range_coe, hbspan] at h
    exact h.symm
  let S : Finset (Fin n) := hbfin.toFinset.biUnion (fun w => Finset.univ.filter (fun k : Fin n => w k ≠ (0 : ZMod 2)))
  have hScard : S.card ≤ r * d := by
    have h1 : S.card ≤ hbfin.toFinset.card * d := by
      apply Finset.card_biUnion_le_card_mul
      intro w hw
      rw [Set.Finite.mem_toFinset] at hw
      obtain ⟨c, rfl⟩ := hbsub hw
      exact hdeg c
    rw [Set.Finite.card_toFinset, hr] at h1
    exact h1
  have hsupp' : ∀ w : Fin n → ZMod 2, w ∈ Submodule.span (ZMod 2) b → ∀ x : Fin n, w x ≠ (0 : ZMod 2) → x ∈ S := by
    intro w hw'
    induction hw' using Submodule.span_induction with
    | mem v hv =>
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨v, hbfin.mem_toFinset.mpr hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    | zero =>
      intro x hx
      exact absurd rfl hx
    | add u v _ _ hu hv =>
      intro x hx
      by_cases h : u x = 0
      · exact hv x (fun h2 => hx (by simp [h, h2]))
      · exact hu x h
    | smul a u _ hu =>
      intro x hx
      exact hu x (fun h => hx (by simp [h]))
  have hsupp : ∀ w : Fin n → ZMod 2, w ∈ colSpace → ∀ x : Fin n, w x ≠ (0 : ZMod 2) → x ∈ S := by
    intro w hw
    exact hsupp' w (by rw [hbspan]; exact hw)
  have hcol : ∀ c : Fin n, (fun row : Fin n => A row c) ∈ colSpace := fun c => Submodule.subset_span ⟨c, rfl⟩
  have hAS : ∀ a b : Fin n, A a b ≠ (0 : ZMod 2) → a ∈ S ∧ b ∈ S := by
    intro a c hab
    refine ⟨hsupp _ (hcol c) a hab, hsupp _ (hcol a) c ?_⟩
    show A c a ≠ 0
    rw [hsym c a]; exact hab
  have hnz : nonzeroPairs.card ≤ r * d * d := by
    have hsub : nonzeroPairs ⊆ S.biUnion (fun c => (Finset.univ.filter (fun k : Fin n => A k c ≠ (0 : ZMod 2))).image (fun k => (k, c))) := by
      intro p hp
      have hp2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨p.2, (hAS p.1 p.2 hp2).2,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩, rfl⟩⟩
    have h1 : (S.biUnion (fun c => (Finset.univ.filter (fun k : Fin n => A k c ≠ (0 : ZMod 2))).image (fun k => (k, c)))).card ≤ S.card * d := by
      apply Finset.card_biUnion_le_card_mul
      intro c _
      exact le_trans Finset.card_image_le (hdeg c)
    exact le_trans (Finset.card_le_card hsub) (le_trans h1 (Nat.mul_le_mul_right d hScard))
  refine ⟨⟨S, hScard, hsupp, hAS⟩, ?_, hnz, ?_⟩
  · refine le_trans (Finset.card_le_card ?_) hScard
    intro u hu
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
    exact (hAS u v hv).1
  · intro _
    have hdisj : Disjoint upperPairs (upperPairs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
      have h1 : q.2 < q.1 := (Finset.mem_filter.mp hp).2.1
      have h2 : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
      exact absurd h1 (not_lt.mpr (le_of_lt h2))
    have hunion : upperPairs ∪ upperPairs.image Prod.swap ⊆ nonzeroPairs := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        show A q.2 q.1 ≠ 0
        rw [hsym q.2 q.1]; exact (Finset.mem_filter.mp hq).2.2
    have hc : (upperPairs ∪ upperPairs.image Prod.swap).card = upperPairs.card + upperPairs.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective]
    have h3 := Finset.card_le_card hunion
    have h4 : 2 * upperPairs.card ≤ nonzeroPairs.card := by omega
    exact le_trans h4 hnz
