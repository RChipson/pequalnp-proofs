import PEqualNP.Defs

/-! L-lib-7326.  A function that reads only the inputs in `B i` cannot tell a unit indicator outside `B i` from the
all-false input.  Two different indices leave some input outside both of their sets, and on its indicator the two
functions are never true together; so the sets of places where they are true on the all-false input are disjoint. -/

theorem PEqualNP.Outside.L_lib_7326 : (
∀ (n N k : ℕ) (B : Fin k → Finset (Fin n)) (D : Fin k → (Fin n → Bool) → Fin N → Bool),
  let e : Fin n → Fin n → Bool := fun u v => decide (v = u)
  (∀ (i : Fin k) (p q : Fin n → Bool) (z : Fin N),
    (∀ v ∈ B i, p v = q v) → D i p z = D i q z) →
  (∀ (u : Fin n) (z : Fin N) (i j : Fin k),
    i ≠ j → D i (e u) z = true → D j (e u) z = false) →
  (∀ (i j : Fin k), i ≠ j → (B i).card + (B j).card < n) →
  (∀ (i : Fin k) (u : Fin n), u ∉ B i →
    ((Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (e u) z = true)).card =
    ((Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (fun _ : Fin n => false) z = true)).card) ∧
  (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
    ((Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (fun _ : Fin n => false) z = true)).card) ≤ N
) := by
  intro n N k B D e hloc hexcl hsmall
  have key : ∀ (i : Fin k) (u : Fin n), u ∉ B i → ∀ z : Fin N, D i (e u) z = D i (fun _ : Fin n => false) z := by
    intro i u hu z
    apply hloc
    intro v hv
    have hne : v ≠ u := fun h => hu (h ▸ hv)
    simp [e, hne]
  refine ⟨?_, ?_⟩
  · intro i u hu
    congr 1
    apply Finset.filter_congr
    intro z _
    rw [key i u hu z]
  · have hdisj : ∀ i j : Fin k, i ≠ j →
        Disjoint (Finset.univ.filter (fun z : Fin N => D i (fun _ : Fin n => false) z = true))
          (Finset.univ.filter (fun z : Fin N => D j (fun _ : Fin n => false) z = true)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro z hzi hzj
      have hcard := hsmall i j hij
      have hex : ∃ u : Fin n, u ∉ B i ∪ B j := by
        by_contra hcon
        have hall : ∀ u : Fin n, u ∈ B i ∪ B j := fun u => by
          by_contra h
          exact hcon ⟨u, h⟩
        have huniv : B i ∪ B j = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        have h1 : (B i ∪ B j).card ≤ (B i).card + (B j).card := Finset.card_union_le _ _
        rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
        omega
      obtain ⟨u, hu⟩ := hex
      rw [Finset.mem_union, not_or] at hu
      rw [Finset.mem_filter] at hzi hzj
      have a := hexcl u z i j hij (by rw [key i u hu.1 z]; exact hzi.2)
      rw [key j u hu.2 z] at a
      rw [a] at hzj
      exact Bool.false_ne_true hzj.2
    calc (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
            ((Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (fun _ : Fin n => false) z = true)).card)
        = ((Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k =>
            (Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (fun _ : Fin n => false) z = true))).card := by
          rw [Finset.card_biUnion]
          intro i _ j _ hij
          exact hdisj i j hij
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := by simp
