import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160734

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩ ],
   11⟩

end PEqualNP.Outside.L_meta_160734

theorem PEqualNP.Outside.L_meta_160734 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11578931322444357872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_160734.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160734.C]
  · decide +kernel
