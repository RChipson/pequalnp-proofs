import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6031

def cover : Finset (Fin 6 → Fin 3) := {![0, 0, 1, 0, 1, 2], ![0, 0, 1, 1, 0, 2], ![0, 1, 0, 2, 2, 0], ![0, 1, 2, 1, 2, 0], ![0, 2, 0, 0, 0, 1], ![0, 2, 0, 1, 1, 2], ![1, 0, 2, 1, 1, 0], ![1, 1, 1, 0, 0, 2], ![1, 1, 1, 2, 2, 1], ![1, 2, 0, 1, 0, 2], ![1, 2, 0, 2, 1, 0], ![2, 0, 0, 1, 2, 1], ![2, 0, 1, 0, 2, 1], ![2, 2, 1, 0, 1, 1]}

set_option maxRecDepth 100000 in
theorem cover_card : cover.card ≤ 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cover_exact : ∀ x : Fin 6 → Bool,
    (Nat.testBit ((1864261252 : Nat) + (2280692661 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  decide +kernel

end PEqualNP.Outside.L_lib_6031

theorem PEqualNP.Outside.L_lib_6031 : (
let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1864261252 : Nat) + (2280692661 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))
) := by
  intro code
  exact ⟨PEqualNP.Outside.L_lib_6031.cover, PEqualNP.Outside.L_lib_6031.cover_card, PEqualNP.Outside.L_lib_6031.cover_exact⟩
