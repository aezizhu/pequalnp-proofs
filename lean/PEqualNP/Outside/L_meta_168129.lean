import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168129 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228415443763200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 9]⟩
  ], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
