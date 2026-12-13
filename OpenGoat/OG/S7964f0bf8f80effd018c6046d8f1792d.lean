import Mathlib.Data.Nat.Basic

theorem OG.S7964f0bf8f80effd018c6046d8f1792d : ∀ (V W : Type) (p : V → V) (b : V → ℕ → W) (s : W → W), (∀ x, ∃ v j, j ≤ 54 ∧ b v j = x) → (∀ v j, j < 54 → s (b v j) = b v (j+1)) → (∀ v, s (b v 54) = b (p v) 0) → ∀ R : W → W → Prop, (∀ v j, j < 54 → R (b v j) (b v (j+1))) → (∀ v, R (b v 54) (b (p v) 0)) → ∀ x, R x (s x) := by
  intro V W p b s cover step wrap R internal boundary x
  obtain ⟨v,j,hj,rfl⟩ := cover x
  by_cases h : j < 54
  · rw [step v j h]
    exact internal v j h
  · have e : j = 54 := by omega
    rw [e, wrap]
    exact boundary v
