import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167168

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 4]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩ ],
   12⟩

end PEqualNP.Outside.L_meta_167168

theorem PEqualNP.Outside.L_meta_167168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446708893095616512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167168.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167168.C]
  · decide +kernel
