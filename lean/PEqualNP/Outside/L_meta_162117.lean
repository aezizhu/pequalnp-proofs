import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162117 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14612714909889200128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
