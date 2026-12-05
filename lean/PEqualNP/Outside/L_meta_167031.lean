import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167031

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩ ],
   10⟩

end PEqualNP.Outside.L_meta_167031

theorem PEqualNP.Outside.L_meta_167031 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555228876540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_167031.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167031.C]
  · decide +kernel
