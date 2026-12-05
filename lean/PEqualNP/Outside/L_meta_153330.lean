import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153330 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248998296657417557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩
  ], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], ?_⟩
  decide +kernel
