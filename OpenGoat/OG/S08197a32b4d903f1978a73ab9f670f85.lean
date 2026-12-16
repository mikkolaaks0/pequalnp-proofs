import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem OG.S08197a32b4d903f1978a73ab9f670f85 : ∀ r s a b e : ℚ, 0 ≤ r → 0 ≤ s → r*a ≤ e → s*b ≤ e → 1/2 ≤ 1 * a + 4 * b → r*s ≤ 2*e*(1*s + 4*r) := by
  intro r s a b e hr hs ha hb h
  have x := mul_le_mul_of_nonneg_right ha hs
  have y := mul_le_mul_of_nonneg_right hb hr
  have t := mul_le_mul_of_nonneg_right h (mul_nonneg hr hs)
  linarith only [x, y, t]
