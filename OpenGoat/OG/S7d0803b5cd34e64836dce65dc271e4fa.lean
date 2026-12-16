import PEqualNP.Defs.ProofComplexityRestrict

open PEqualNP.ProofComplexity

theorem OG.S7d0803b5cd34e64836dce65dc271e4fa : open PEqualNP.ProofComplexity in
∀ {V : Type} [DecidableEq V] (F : Set (Clause V)) (ρ : V → Option Bool) (a : V → Bool), (∀ x t, ρ x = some t → a x = t) → Satisfies a F → Satisfies a (restrictCNF F ρ) := by
  intro V inst F ρ a ext sat C' mem
  obtain ⟨C, hC, e⟩ := mem
  unfold restrictClause at e
  split at e
  · contradiction
  next miss =>
    have eq := Option.some.inj e
    subst C'
    obtain ⟨l, h, v⟩ := sat C hC
    refine ⟨l, Finset.mem_filter.mpr ⟨h, ?_⟩, v⟩
    cases t : ρ l.1 with
    | none => rfl
    | some b =>
      have hb : b = l.2 := (ext l.1 b t).symm.trans v
      exact (miss ⟨l, h, by rw [t, hb]⟩).elim
