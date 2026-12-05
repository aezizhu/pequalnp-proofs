import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167458 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723567271759103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 7]⟩
  ], 10⟩, ?_⟩
  refine ⟨?_, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
