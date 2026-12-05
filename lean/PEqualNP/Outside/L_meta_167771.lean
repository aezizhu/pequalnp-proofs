import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167771 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1245184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 4]⟩
    ], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
