import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25288 : (
  ∀ (n k : ℕ) (adj adj2 : Fin n → Fin n → Bool),
    (∀ u v, adj u v = true → adj2 u v = true) →
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj2 u v = true → c u ≠ c v).card ≤
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card
  ) := by
  intro n k adj adj2 h
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact fun u v huv => hc u v (h u v huv)
