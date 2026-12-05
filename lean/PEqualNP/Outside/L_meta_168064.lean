import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168064 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902612049708449792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 6]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
