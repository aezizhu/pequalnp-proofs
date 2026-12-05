import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170044 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201950183092336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩
    ], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
