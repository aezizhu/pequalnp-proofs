import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170731

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 10]⟩ ],
   12⟩

end PEqualNP.Outside.L_meta_170731

theorem PEqualNP.Outside.L_meta_170731 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176545447887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_170731.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170731.C]
  · decide +kernel
