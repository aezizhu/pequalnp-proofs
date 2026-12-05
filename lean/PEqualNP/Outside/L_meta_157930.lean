import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157930 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699994701247807488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩
    ], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
