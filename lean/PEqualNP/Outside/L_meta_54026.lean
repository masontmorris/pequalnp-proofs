import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54026 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214841 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5,6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0,7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4,7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6,9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0,10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8,12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11,14] }], output := 15 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
