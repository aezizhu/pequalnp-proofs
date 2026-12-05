import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167062 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578591352796689203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
