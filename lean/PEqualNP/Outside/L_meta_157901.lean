import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157901 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445878676453911788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
