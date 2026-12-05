import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169172 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586378960895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩
    ], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
