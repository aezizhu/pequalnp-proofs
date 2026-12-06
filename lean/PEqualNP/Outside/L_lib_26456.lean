import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26456 : (
  let N : List (List ℕ) := [[2, 5], [6], [4, 5], [1, 4], [0, 3, 5], [0, 2, 4], [3]]
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  refine ⟨fun i => [1, 6, 3].getD (i % 3) 0, fun i => [2, 4, 0].getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    have h1 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    dsimp only
    rw [h1]
    have hm3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    constructor
    · interval_cases (i % 3) <;> decide
    · interval_cases (i % 3) <;> decide
  · intro i j
    dsimp only
    have hm3i : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hm3j : j % 3 < 3 := Nat.mod_lt j (by omega)
    interval_cases (i % 3) <;> interval_cases (j % 3) <;> decide
