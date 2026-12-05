import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170065 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (434038829415269380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩
  ], 13⟩, ?_⟩
  refine ⟨?_, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
