import Mathlib.Data.Nat.Basic

theorem OG.S2dbeb0a21328d73c71f4e2046cb0fde1 : ∀ v : ℕ, v ≤ v * (v - 1) / 2 + 1 := by
  intro v
  by_cases small : v ≤ 1
  · omega
  have h : 2 * (v-1) ≤ v * (v-1) := Nat.mul_le_mul_right _ (by omega)
  omega
