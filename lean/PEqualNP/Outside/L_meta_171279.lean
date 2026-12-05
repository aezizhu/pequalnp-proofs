import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171279 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5010324165086429 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 9]⟩
    ], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
