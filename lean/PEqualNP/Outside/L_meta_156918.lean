import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156918

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩ ],
   11⟩

end PEqualNP.Outside.L_meta_156918

theorem PEqualNP.Outside.L_meta_156918 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201949374627904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_156918.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156918.C]
  · decide +kernel
