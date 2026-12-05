import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155719 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782998376845599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩
  ], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
