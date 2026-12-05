import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168520

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 4]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 11]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩ ],
   13⟩

end PEqualNP.Outside.L_meta_168520

theorem PEqualNP.Outside.L_meta_168520 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69540674486079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_168520.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168520.C]
  · decide +kernel
