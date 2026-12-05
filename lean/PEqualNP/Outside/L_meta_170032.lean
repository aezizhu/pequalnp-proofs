import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170032 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152656591024029695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩
    ], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
