import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168691

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 2]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩ ],
   10⟩

end PEqualNP.Outside.L_meta_168691

theorem PEqualNP.Outside.L_meta_168691 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730003396689919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_168691.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168691.C]
  · decide +kernel
