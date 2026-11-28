import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53553

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circ : Circuit := ⟨[⟨GateOp.or, [1,5]⟩, ⟨GateOp.or, [6,3]⟩, ⟨GateOp.or, [7,11]⟩, ⟨GateOp.or, [12,9]⟩, ⟨GateOp.or, [2,0]⟩, ⟨GateOp.and, [13,14]⟩, ⟨GateOp.or, [15,10]⟩, ⟨GateOp.or, [12,8]⟩, ⟨GateOp.or, [0,17]⟩, ⟨GateOp.and, [18,16]⟩, ⟨GateOp.or, [19,4]⟩], 20⟩

theorem mono : Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (841583 : ℕ).testBit (6 * u.val + v.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_53553

theorem PEqualNP.Outside.L_meta_53553 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (841583 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53553.circ, PEqualNP.Outside.L_meta_53553.mono, by decide, PEqualNP.Outside.L_meta_53553.rep⟩
