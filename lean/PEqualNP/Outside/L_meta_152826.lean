import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152826 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032171453083888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩
  ], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], ?_⟩
  decide +kernel
