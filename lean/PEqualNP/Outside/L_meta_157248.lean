import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157248

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 7]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 1]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 8]⟩ ],
   13⟩

end PEqualNP.Outside.L_meta_157248

theorem PEqualNP.Outside.L_meta_157248 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374349814348303821 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_157248.C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157248.C]
  · decide +kernel
