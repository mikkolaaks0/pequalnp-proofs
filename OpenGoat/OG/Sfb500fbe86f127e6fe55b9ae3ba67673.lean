import PEqualNP.Defs.ProofComplexity

theorem OG.Sfb500fbe86f127e6fe55b9ae3ba67673 : open PEqualNP.ProofComplexity in
∀ {V : Type} (F : Set (Clause V)) {I : Type} (G : I → Set (Clause V)), (∀ i, G i ⊆ F) → (∃ i, ¬ Satisfiable (G i)) → ¬ Satisfiable F := by
  rintro V F I G sub ⟨i, bad⟩ ⟨a, sat⟩
  apply bad
  exact ⟨a, fun C hC => sat C (sub i hC)⟩
