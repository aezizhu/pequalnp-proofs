import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156509 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675218551850991360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
