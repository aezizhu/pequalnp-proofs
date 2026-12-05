import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167591

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩ ],
   10⟩

end PEqualNP.Outside.L_meta_167591

theorem PEqualNP.Outside.L_meta_167591 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082139424911564800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_167591.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167591.C]
  · decide +kernel
