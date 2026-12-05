import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166718 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859347458810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩
  ], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
