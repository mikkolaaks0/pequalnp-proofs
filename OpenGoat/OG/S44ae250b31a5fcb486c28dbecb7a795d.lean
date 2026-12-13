import Mathlib.Data.Nat.Basic

theorem OG.S44ae250b31a5fcb486c28dbecb7a795d : ∀ (σ : ℕ → Bool) (v : ℕ → ℕ), let R := fun i => ([3*v i,3*i+2].filter σ).length % 3 = 1 ∧ ([3*i+1,3*i+2].filter σ).length % 3 = 1; ∀ c : List ℕ, (∀ i ∈ c, R i) → ((c.map (fun i => 3*i+1)).filter σ).length = ((c.map v).filter (fun j => σ (3*j))).length := by
  intro σ v R c hc
  induction c with
  | nil => rfl
  | cons i l ih =>
    have rel := hc i (by simp)
    have eq : σ (3*i+1) = σ (3*v i) := by
      unfold R at rel
      cases e : σ (3*i+1) <;> cases f : σ (3*v i) <;>
        cases g : σ (3*i+2) <;> simp [e,f,g] at rel ⊢
    have tail := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.filter_cons, eq]
    split <;> simp only [List.length_cons, tail]
