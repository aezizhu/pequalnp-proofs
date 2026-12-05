import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153751 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866345622780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 1]⟩
  ], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], ?_⟩
  decide +kernel
