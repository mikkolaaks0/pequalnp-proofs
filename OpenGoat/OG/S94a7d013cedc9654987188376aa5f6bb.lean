import Mathlib.Data.Nat.Basic

theorem OG.S94a7d013cedc9654987188376aa5f6bb : ∀ (E : ℕ → ℕ → Bool) (V : ℕ → Prop) (T : ℕ → Bool), V 0 → (∀ c, ¬ V c → E c = E 0) → (∀ c, V c → ∃ i, T i ≠ E c i) → ∀ c, ∃ i, T i ≠ E c i := by
  intro E V T valid defaultCode hard c
  by_cases hc : V c
  · exact hard c hc
  · rw [defaultCode c hc]
    exact hard 0 valid
