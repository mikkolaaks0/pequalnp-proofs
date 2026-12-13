import Mathlib.Data.Nat.Basic

theorem OG.Sabfd1526ce6c29735345034927cddf4e : ∀ (E : ℕ → ℕ → Bool) (T : ℕ → Bool) (n : ℕ), (∀ i, n ≤ i → T i = false) → (∀ c i, n ≤ i → E c i = false) → (∀ c, ∃ i, T i ≠ E c i) → ∀ c, ∃ i, i < n ∧ T i ≠ E c i := by
  intro E T n hT hE diff c
  obtain ⟨i, hi⟩ := diff c
  refine ⟨i, ?_, hi⟩
  by_contra h
  have hn := Nat.le_of_not_gt h
  exact hi ((hT i hn).trans (hE c i hn).symm)
