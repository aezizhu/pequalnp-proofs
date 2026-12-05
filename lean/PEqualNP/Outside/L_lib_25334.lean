import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25334 : (
  ∀ (n k : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b : Fin n),
    (¬ ∃ col : Fin n → Fin k, ∀ u v, (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D u v) = true → col (p u) ≠ col (p v)) →
    (¬ ∃ col : Fin n → Fin k, ∀ u v, D u v = true →
        col (if p u = p b then p a else p u) ≠ col (if p v = p b then p a else p v)) →
    ¬ ∃ col : Fin n → Fin k, ∀ u v, D u v = true → col (p u) ≠ col (p v)
  ) := by
  rintro n k D p a b h1 h2 ⟨col, hfit⟩
  by_cases heq : col (p a) = col (p b)
  · apply h2
    refine ⟨col, fun u v huv => ?_⟩
    have hu : col (if p u = p b then p a else p u) = col (p u) := by
      split_ifs with h
      · rw [h, heq]
      · rfl
    have hv : col (if p v = p b then p a else p v) = col (p v) := by
      split_ifs with h
      · rw [h, heq]
      · rfl
    rw [hu, hv]
    exact hfit u v huv
  · apply h1
    refine ⟨col, fun u v huv => ?_⟩
    split_ifs at huv with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq
      · exact fun e => heq e.symm
    · exact hfit u v huv
