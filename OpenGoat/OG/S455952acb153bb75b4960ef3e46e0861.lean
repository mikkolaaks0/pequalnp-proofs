import Mathlib.Tactic.Ring

theorem OG.S455952acb153bb75b4960ef3e46e0861 : ∀ n p e q r : ℕ, n + p * e + p * q * (1+r) ≤ (n+p) * (1+e+q*(1+r)) := by
  intro n p e q r
  calc
    _ ≤ (n + p*e + p*q*(1+r)) + (p + n*e + n*q*(1+r)) := Nat.le_add_right _ _
    _ = _ := by ring
