import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem OG.Sf8813e494be8cbeec50d343d099ec4fe : ∀ r s a b e : ℚ, 0 ≤ r → 0 ≤ s → r*a ≤ e → s*b ≤ e → 1/2 ≤ 3 * a + 2 * b → r*s ≤ 2*e*(3*s + 2*r) := by
  intro r s a b e hr hs ha hb h
  have x := mul_le_mul_of_nonneg_right ha hs
  have y := mul_le_mul_of_nonneg_right hb hr
  have t := mul_le_mul_of_nonneg_right h (mul_nonneg hr hs)
  linarith only [x, y, t]
