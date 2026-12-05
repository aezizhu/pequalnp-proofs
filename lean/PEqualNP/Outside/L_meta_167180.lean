import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167180

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩ ],
   11⟩

end PEqualNP.Outside.L_meta_167180

theorem PEqualNP.Outside.L_meta_167180 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15407049418151613904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_167180.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167180.C]
  · decide +kernel
