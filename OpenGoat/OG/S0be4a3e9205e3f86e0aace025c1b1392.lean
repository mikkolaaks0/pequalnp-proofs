import Mathlib.Data.Nat.Basic

theorem OG.S0be4a3e9205e3f86e0aace025c1b1392 : ∀ (σ : ℕ → Bool) (v : ℕ → ℕ), let R := fun i => ([3*v i,3*i+2].filter σ).length % 3 = 1 ∧ ([3*i+1,3*i+2].filter σ).length % 3 = 1; ∀ F : List (List ℕ), (∀ c ∈ F, c.length ≤ 3 ∧ ∀ i ∈ c, R i) → ((∀ c ∈ F, ((c.map (fun i => 3*i+1)).filter σ).length % 3 = 1) ↔ ∀ c ∈ F, ((c.map v).filter (fun j => σ (3*j))).length = 1) := by
  intro σ v R F h
  have counts (c : List ℕ) (hc : ∀ i ∈ c, R i) :
      ((c.map (fun i => 3*i+1)).filter σ).length =
        ((c.map v).filter (fun j => σ (3*j))).length := by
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
  constructor
  · intro hf c hc
    have e := hf c hc
    rw [counts c (h c hc).2] at e
    have le := List.length_filter_le (fun j => σ (3*j)) (c.map v)
    rw [List.length_map] at le
    have width := (h c hc).1
    omega
  · intro hf c hc
    rw [counts c (h c hc).2, hf c hc]
