import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161259 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1114163 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩
  ], 12⟩, ?_⟩
  refine ⟨?_, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
