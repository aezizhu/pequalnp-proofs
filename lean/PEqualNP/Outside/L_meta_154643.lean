import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154643 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263503687813120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩
  ], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], ?_⟩
  decide +kernel
