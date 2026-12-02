import PEqualNP.Defs

/-! L-lib-7324.  On the sixteen points the weight is one sixteenth of the sum of five terms: the constant one, and for
each of the four positions minus a quarter of the product of the signs at the other three.  The product over the
clauses is then a sum over the ways of picking one term per clause.  Picking the constant everywhere gives one for each
assignment.  For any other pick, the hypothesis names a variable met an odd number of times by the picked products;
flipping that variable changes the sign of the product, so the sum over all assignments is zero. -/

namespace PEqualNP.Outside.L_lib_7324

def sg (b : Bool) : ℚ := if b = true then -1 else 1

def mu (d : Fin 4 → Bool) : ℚ :=
    if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 0 then (0 : ℚ)
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 1 then (3 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 2 then (2 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 3 then (1 : ℚ) / 32
    else (4 : ℚ) / 32

def term (d : Fin 4 → Bool) : Option (Fin 4) → ℚ
  | none => 1
  | some o => (-1 / 4 : ℚ) * ∏ j : Fin 4, (if j = o then 1 else sg (d j))

theorem mu_eq : ∀ d : Fin 4 → Bool, mu d = (1 / 16 : ℚ) * ∑ o : Option (Fin 4), term d o := by
  decide +kernel

def flip {n : ℕ} (v : Fin n) (x : Fin n → Bool) : Fin n → Bool := fun u => if u = v then !(x u) else x u

theorem flip_flip {n : ℕ} (v : Fin n) : Function.Involutive (flip v) := by
  intro x
  funext u
  unfold flip
  by_cases h : u = v <;> simp [h]

def eps {n : ℕ} (v u : Fin n) : ℚ := if u = v then -1 else 1

theorem sg_flip {n : ℕ} (v : Fin n) (x : Fin n → Bool) (u : Fin n) (b : Bool) :
    sg (xor (flip v x u) b) = eps v u * sg (xor (x u) b) := by
  by_cases h : u = v
  · subst h
    cases hx : x u <;> cases b <;> simp [flip, eps, sg, hx]
  · cases hx : x u <;> cases b <;> simp [flip, eps, sg, h, hx]

def E {n : ℕ} (v : Fin n) (s : Fin 4 → Fin n) : Option (Fin 4) → ℚ
  | none => 1
  | some o => ∏ j : Fin 4, (if j = o then 1 else eps v (s j))

theorem term_flip {n : ℕ} (v : Fin n) (x : Fin n → Bool) (s : Fin 4 → Fin n) (b : Fin 4 → Bool) (o : Option (Fin 4)) :
    term (fun j => xor (flip v x (s j)) (b j)) o = E v s o * term (fun j => xor (x (s j)) (b j)) o := by
  cases o with
  | none => simp [term, E]
  | some o =>
    simp only [term, E]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = o
    · simp [h]
    · simp [h, sg_flip]

theorem prod_E {n m : ℕ} (S : Fin m → Fin 4 → Fin n) (ω : Fin m → Option (Fin 4)) (v : Fin n) :
    ∏ c : Fin m, E v (S c) (ω c) =
      (-1 : ℚ) ^ (Finset.univ.filter (fun p : Fin m × Fin 4 =>
        p.1 ∈ Finset.univ.filter (fun c : Fin m => ω c ≠ none) ∧ p.2 ≠ (ω p.1).getD 0 ∧ S p.1 p.2 = v)).card := by
  have h1 : ∀ c : Fin m, E v (S c) (ω c) = ∏ j : Fin 4,
      (if (c ∈ Finset.univ.filter (fun c : Fin m => ω c ≠ none) ∧ j ≠ (ω c).getD 0 ∧ S c j = v) then (-1 : ℚ) else 1) := by
    intro c
    cases h : ω c with
    | none => simp [E, h]
    | some o =>
      simp only [E]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = o
      · simp [hj, h]
      · simp [hj, eps, h]
  simp_rw [h1]
  rw [← Fintype.prod_prod_type' (f := fun (c : Fin m) (j : Fin 4) =>
    if (c ∈ Finset.univ.filter (fun c : Fin m => ω c ≠ none) ∧ j ≠ (ω c).getD 0 ∧ S c j = v) then (-1 : ℚ) else 1)]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem sum_zero {n m : ℕ} (S : Fin m → Fin 4 → Fin n) (f : Fin m → Fin 4 → Bool) (ω : Fin m → Option (Fin 4))
    (v : Fin n)
    (hodd : (Finset.univ.filter (fun p : Fin m × Fin 4 =>
      p.1 ∈ Finset.univ.filter (fun c : Fin m => ω c ≠ none) ∧ p.2 ≠ (ω p.1).getD 0 ∧ S p.1 p.2 = v)).card % 2 = 1) :
    ∑ x : Fin n → Bool, ∏ c : Fin m, term (fun j => xor (x (S c j)) (f c j)) (ω c) = 0 := by
  have hflip : ∀ x : Fin n → Bool, ∏ c : Fin m, term (fun j => xor (flip v x (S c j)) (f c j)) (ω c)
      = - ∏ c : Fin m, term (fun j => xor (x (S c j)) (f c j)) (ω c) := by
    intro x
    simp_rw [term_flip]
    rw [Finset.prod_mul_distrib, prod_E, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
    ring
  have hsum := Equiv.sum_comp (Function.Involutive.toPerm (flip v) (flip_flip v))
    (fun x : Fin n → Bool => ∏ c : Fin m, term (fun j => xor (x (S c j)) (f c j)) (ω c))
  simp only [Function.Involutive.coe_toPerm] at hsum
  simp_rw [hflip] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  linarith

theorem main {n m : ℕ} (S : Fin m → Fin 4 → Fin n)
    (H : ∀ (B : Finset (Fin m)), B.Nonempty → ∀ (om : Fin m → Fin 4), ∃ (v : Fin n),
        (Finset.univ.filter (fun p : Fin m × Fin 4 => p.1 ∈ B ∧ p.2 ≠ om p.1 ∧ S p.1 p.2 = v)).card % 2 = 1)
    (f : Fin m → Fin 4 → Bool) :
    Finset.univ.sum (fun x : Fin n → Bool =>
      Finset.univ.prod (fun c : Fin m => mu (fun j : Fin 4 => xor (x (S c j)) (f c j)))) =
    (2 : ℚ) ^ n / (16 : ℚ) ^ m := by
  simp_rw [mu_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_eq_single (fun _ => none)]
  · have h1 : ∑ x : Fin n → Bool, ∏ c : Fin m, term (fun j => xor (x (S c j)) (f c j)) none = (2 : ℚ) ^ n := by
      simp [term]
    rw [h1, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  · intro ω _ hω
    have hB : (Finset.univ.filter (fun c : Fin m => ω c ≠ none)).Nonempty := by
      by_contra hcon
      apply hω
      funext c
      by_contra hc
      exact hcon ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    obtain ⟨v, hv⟩ := H _ hB (fun c => (ω c).getD 0)
    exact sum_zero S f ω v hv
  · intro h
    exact absurd (Finset.mem_univ _) h

end PEqualNP.Outside.L_lib_7324

theorem PEqualNP.Outside.L_lib_7324 : (
∀ (n m : ℕ) (S : Fin m → Fin 4 → Fin n),
  let mu : (Fin 4 → Bool) → ℚ := fun d =>
    if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 0 then (0 : ℚ)
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 1 then (3 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 2 then (2 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 3 then (1 : ℚ) / 32
    else (4 : ℚ) / 32
  (∀ (B : Finset (Fin m)), B.Nonempty →
    ∀ (om : Fin m → Fin 4),
      ∃ (v : Fin n),
        (Finset.univ.filter (fun p : Fin m × Fin 4 =>
          p.1 ∈ B ∧ p.2 ≠ om p.1 ∧ S p.1 p.2 = v)).card % 2 = 1) →
  ∀ (f : Fin m → Fin 4 → Bool),
    Finset.univ.sum (fun x : Fin n → Bool =>
      Finset.univ.prod (fun c : Fin m => mu (fun j : Fin 4 => xor (x (S c j)) (f c j)))) =
    (2 : ℚ) ^ n / (16 : ℚ) ^ m
) := by
  intro n m S mu H f
  exact PEqualNP.Outside.L_lib_7324.main S H f
