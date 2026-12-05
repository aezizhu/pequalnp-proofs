import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156694 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641485434351871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩
  ], 12⟩, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
