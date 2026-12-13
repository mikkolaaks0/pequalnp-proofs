import PEqualNP.Defs.Search

open PEqualNP.Search

private theorem fixedValue {G : CNF} {σ : Assignment} (h : CNF.eval σ G = true)
    {i : ℕ} {b : Bool} (pin : [(i,b)] ∈ G) : σ i = b := by
  have yes := List.all_eq_true.mp h _ pin
  simpa [Clause.eval, Literal.eval] using yes

private theorem readPin {G : CNF} {σ : Assignment} (h : CNF.eval σ G = true)
    {i : ℕ} (p : ∃ b, [(i,b)] ∈ G) : [(i,true)] ∈ G ↔ σ i = true := by
  constructor
  · intro hp
    exact fixedValue h hp
  · intro hi
    obtain ⟨b,hb⟩ := p
    have e := (fixedValue h hb).symm.trans hi
    exact e ▸ hb

theorem OG.Sa98a7c58be3954627d6287a06d3e717d : open PEqualNP.Search in
∀ (G : CNF) (σ : Assignment) (i : ℕ), CNF.eval σ G = true → (∃ b, [(i,b)] ∈ G) → ([(i,true)] ∈ G ↔ σ i = true) := by
  intro G σ i h p
  exact readPin h p
