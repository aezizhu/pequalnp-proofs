import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158248

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩ ],
   11⟩

end PEqualNP.Outside.L_meta_158248

theorem PEqualNP.Outside.L_meta_158248 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149707385321816063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_158248.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158248.C]
  · decide +kernel
