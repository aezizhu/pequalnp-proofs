import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166901 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153711995373922986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩
    ], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
