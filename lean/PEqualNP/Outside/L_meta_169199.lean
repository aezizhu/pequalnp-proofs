import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169199

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩ ],
   11⟩

end PEqualNP.Outside.L_meta_169199

theorem PEqualNP.Outside.L_meta_169199 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288277778931432328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_169199.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169199.C]
  · decide +kernel
