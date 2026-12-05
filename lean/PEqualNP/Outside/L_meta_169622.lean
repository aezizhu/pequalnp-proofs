import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169622 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73873437491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
