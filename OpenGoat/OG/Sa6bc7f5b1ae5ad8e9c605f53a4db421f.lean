import PEqualNP.Defs.ProofComplexityRestrict

open PEqualNP.ProofComplexity

theorem OG.Sa6bc7f5b1ae5ad8e9c605f53a4db421f : open PEqualNP.ProofComplexity in
∀ {V : Type} [DecidableEq V] (F : Set (Clause V)) (ρ : V → Option Bool) (a : V → Bool), (∀ x t, ρ x = some t → a x = t) → Satisfies a (restrictCNF F ρ) → Satisfies a F := by
  intro V inst F ρ a ext sat C hC
  by_cases hit : ∃ l ∈ C, ρ l.1 = some l.2
  · obtain ⟨l, h, v⟩ := hit
    exact ⟨l, h, ext _ _ v⟩
  · have mem : (C.filter fun l => ρ l.1 = none) ∈ restrictCNF F ρ := by
      exact ⟨C, hC, by rw [restrictClause, if_neg hit]⟩
    obtain ⟨l, h, v⟩ := sat _ mem
    exact ⟨l, (Finset.mem_filter.mp h).1, v⟩
