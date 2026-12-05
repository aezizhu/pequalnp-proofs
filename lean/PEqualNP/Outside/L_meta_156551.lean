import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156551 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371757307121408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
