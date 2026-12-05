import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168628 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961133744226304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
