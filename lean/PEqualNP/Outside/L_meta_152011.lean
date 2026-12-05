import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152011 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872493027325054735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 7]⟩
  ], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], ?_⟩
  decide +kernel
