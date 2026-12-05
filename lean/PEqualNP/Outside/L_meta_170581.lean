import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170581 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (869138648896883967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩
  ], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
