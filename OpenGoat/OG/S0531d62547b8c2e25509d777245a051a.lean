import Mathlib.Data.Nat.Basic

theorem OG.S0531d62547b8c2e25509d777245a051a : ∀ (s : ℕ) (r : ℕ → ℕ), (∀ i, i < s → r i = i + 1) → ∀ i j, i < s → j < s → (r i = r j ↔ i = j) ∧ r i ≠ 0 ∧ r i < s + 1 := by
  intro s r paid i j hi hj
  rw [paid i hi, paid j hj]
  omega
