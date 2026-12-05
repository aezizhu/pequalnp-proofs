import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170090

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩ ],
   13⟩

end PEqualNP.Outside.L_meta_170090

theorem PEqualNP.Outside.L_meta_170090 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222193357553471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_170090.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170090.C]
  · decide +kernel
