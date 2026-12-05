import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167261

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩ ],
   12⟩

end PEqualNP.Outside.L_meta_167261

theorem PEqualNP.Outside.L_meta_167261 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750702396984575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167261.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167261.C]
  · decide +kernel
