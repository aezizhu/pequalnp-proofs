import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168389 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230045644250677247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩
    ], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
