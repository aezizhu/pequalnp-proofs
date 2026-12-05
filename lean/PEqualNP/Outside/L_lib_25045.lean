import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25045 : (
  ∀ (n : ℕ) (R : Fin n × Bool → Fin n × Bool → Prop) (A : Fin n × Bool → Prop) (v : Fin n),
    (∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2)) →
    (∀ p q, A p → R p q → A q) → (∀ p, A p → ¬ A (p.1, !p.2)) →
    ¬ A (v, true) → ¬ A (v, false) → ¬ Relation.TransGen R (v, true) (v, false) →
    let B : Fin n × Bool → Prop := fun q => A q ∨ q = (v, true) ∨ Relation.TransGen R (v, true) q
    (∀ p q, B p → R p q → B q) ∧ (∀ p, B p → ¬ B (p.1, !p.2))
  ) := by
  intro n R A v hrev hclosed hcons hnAt hnAf hnReach B
  have htrev : ∀ p q, Relation.TransGen R p q → Relation.TransGen R (q.1, !q.2) (p.1, !p.2) := by
    intro p q h
    induction h with
    | single hr => exact Relation.TransGen.single (hrev _ _ hr)
    | tail _ hr ih => exact Relation.TransGen.trans (Relation.TransGen.single (hrev _ _ hr)) ih
  have htclosed : ∀ p q, A p → Relation.TransGen R p q → A q := by
    intro p q hp h
    induction h with
    | single hr => exact hclosed _ _ hp hr
    | tail _ hr ih => exact hclosed _ _ ih hr
  constructor
  · intro p q hp hr
    rcases hp with hp | rfl | hp
    · exact Or.inl (hclosed p q hp hr)
    · exact Or.inr (Or.inr (Relation.TransGen.single hr))
    · exact Or.inr (Or.inr (Relation.TransGen.tail hp hr))
  · intro p hp hnp
    rcases hp with hp | rfl | hp <;> rcases hnp with hnp | hnp | hnp
    · exact hcons p hp hnp
    · have : p = (v, false) := by
        rcases p with ⟨p1, p2⟩
        simp only [Prod.mk.injEq] at hnp
        rcases hnp with ⟨rfl, hb⟩
        cases p2 <;> simp_all
      subst this
      exact hnAf hp
    · have hr := htrev (v, true) (p.1, !p.2) hnp
      simp only [Bool.not_not] at hr
      exact hnAf (htclosed p (v, false) hp hr)
    · exact hnAf hnp
    · simp at hnp
    · exact hnReach hnp
    · have hr := htrev (v, true) p hp
      exact hnAf (htclosed (p.1, !p.2) (v, false) hnp hr)
    · have : p = (v, false) := by
        rcases p with ⟨p1, p2⟩
        simp only [Prod.mk.injEq] at hnp
        rcases hnp with ⟨rfl, hb⟩
        cases p2 <;> simp_all
      subst this
      exact hnReach hp
    · have hr := htrev (v, true) (p.1, !p.2) hnp
      simp only [Bool.not_not] at hr
      exact hnReach (Relation.TransGen.trans hp hr)
