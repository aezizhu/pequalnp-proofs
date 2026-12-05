import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157868

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩ ],
   13⟩

end PEqualNP.Outside.L_meta_157868

theorem PEqualNP.Outside.L_meta_157868 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743339270187520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_157868.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157868.C]
  · decide +kernel
