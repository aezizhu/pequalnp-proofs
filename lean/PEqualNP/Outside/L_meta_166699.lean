import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166699

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩ ],
   13⟩

end PEqualNP.Outside.L_meta_166699

theorem PEqualNP.Outside.L_meta_166699 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687852587581525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_166699.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166699.C]
  · decide +kernel
