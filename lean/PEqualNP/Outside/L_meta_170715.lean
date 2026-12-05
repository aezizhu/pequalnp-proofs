import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170715 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350834171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩
  ], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  decide +kernel
