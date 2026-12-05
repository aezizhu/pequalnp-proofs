import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165415 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102119314390988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 7]⟩
    ], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide +kernel
