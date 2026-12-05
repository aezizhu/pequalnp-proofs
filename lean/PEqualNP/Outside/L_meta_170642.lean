import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170642 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (842137600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 4]⟩
    ], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
