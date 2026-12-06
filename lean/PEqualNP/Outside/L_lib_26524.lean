import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26524 : (
  let N : List (List ℕ) := [[1, 4], [3, 4], [1, 3], [0, 2], [0, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  refine ⟨fun i => [0, 1, 4].getD (i % 3) 0, fun i => [2, 3].getD (i % 2) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    have h1 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    have h2 : (i + 1) % 2 = (i % 2 + 1) % 2 := by omega
    dsimp only
    rw [h1, h2]
    have hm3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hm2 : i % 2 < 2 := Nat.mod_lt i (by omega)
    constructor
    · interval_cases (i % 3) <;> decide
    · interval_cases (i % 2) <;> decide
  · intro i j
    dsimp only
    have hm3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hm2 : j % 2 < 2 := Nat.mod_lt j (by omega)
    interval_cases (i % 3) <;> interval_cases (j % 2) <;> decide +revert
