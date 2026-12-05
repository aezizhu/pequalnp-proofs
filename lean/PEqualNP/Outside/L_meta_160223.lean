import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6225920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩
  ], 11⟩, ?_⟩
  refine ⟨?_, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
