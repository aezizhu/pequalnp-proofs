import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169982

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩ ],
   12⟩

end PEqualNP.Outside.L_meta_169982

theorem PEqualNP.Outside.L_meta_169982 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427516653314208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_169982.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169982.C]
  · decide +kernel
