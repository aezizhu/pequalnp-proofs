import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158806

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 1]⟩ ],
   10⟩

end PEqualNP.Outside.L_meta_158806

theorem PEqualNP.Outside.L_meta_158806 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (307375365817648196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_158806.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158806.C]
  · decide +kernel
