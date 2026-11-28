import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56200 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274960062 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
