import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164612 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217029348966992651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩
    ], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
