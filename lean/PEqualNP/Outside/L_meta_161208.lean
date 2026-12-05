import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344644715836575503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩
  ], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
