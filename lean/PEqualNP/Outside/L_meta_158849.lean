import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158849 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9291102983933657328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 2]⟩
    ], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
