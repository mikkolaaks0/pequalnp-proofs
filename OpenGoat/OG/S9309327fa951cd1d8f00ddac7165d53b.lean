import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

theorem OG.S9309327fa951cd1d8f00ddac7165d53b : ∀ m a s : ℕ, 1 ≤ m → 2^a ≤ 2*m → s+3+m*(5*2^a+1) ≤ s+14*m^2 := by
  intro m a s hm ha
  have grow := Nat.mul_le_mul_left m hm
  have terms := Nat.mul_le_mul_left m ha
  nlinarith only [hm, grow, terms]
