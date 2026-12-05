import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25020 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (M : (Fin n ⊕ (Fin n ⊕ Unit)) → (Fin n ⊕ (Fin n ⊕ Unit)) → Bool),
    (∀ u v, M (Sum.inl u) (Sum.inl v) = adj u v) →
    (∀ u v, M (Sum.inl u) (Sum.inr (Sum.inl v)) = adj u v) →
    (∀ u v, M (Sum.inr (Sum.inl u)) (Sum.inl v) = adj u v) →
    (∀ u v, M (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inl v)) = false) →
    (∀ u, M (Sum.inl u) (Sum.inr (Sum.inr ())) = false) → (∀ u, M (Sum.inr (Sum.inr ())) (Sum.inl u) = false) →
    (∀ u, M (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr ())) = true) → (∀ u, M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl u)) = true) →
    M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = false →
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = true → adj y z = true → adj x z = true → False) →
    ∀ x y z, M x y = true → M y z = true → M x z = true → False
  ) := by
  intro n adj M h1 h2 h3 h4 h5 h6 h7 h8 h9 hsym _ htri x y z hxy hyz hxz
  rcases x with x | x | ⟨⟩ <;> rcases y with y | y | ⟨⟩ <;> rcases z with z | z | ⟨⟩ <;>
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] at hxy hyz hxz <;>
    try contradiction
  · exact htri x y z hxy hyz hxz
  · exact htri x y z hxy hyz hxz
  · exact htri x z y hxz (hsym y z ▸ hyz) hxy
  · exact htri y z x hyz (hsym x z ▸ hxz) (hsym x y ▸ hxy)
