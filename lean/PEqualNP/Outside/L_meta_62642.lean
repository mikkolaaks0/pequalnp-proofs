import PEqualNP.Defs

/-- Three rectangles cover the table. Wires 0–4 select rows and wires 5–9 select columns. -/
theorem PEqualNP.Outside.L_meta_62642 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672800 (5 * i.val + j.val)) C := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or,  [5, 8]⟩,   ⟨.and, [4, 10]⟩,
    ⟨.or,  [2, 3]⟩,   ⟨.or,  [6, 7]⟩,   ⟨.and, [12, 13]⟩,
    ⟨.or,  [1, 3]⟩,   ⟨.or,  [5, 6]⟩,   ⟨.and, [15, 16]⟩,
    ⟨.or,  [11, 14]⟩, ⟨.or,  [18, 17]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, C]
  · intro j hj i hi
    change j < 10 at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt, C] at hi ⊢ <;> omega
  · unfold PEqualNP.Represents.Represents
    decide +kernel
