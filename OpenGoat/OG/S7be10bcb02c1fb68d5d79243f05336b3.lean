import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem OG.S7be10bcb02c1fb68d5d79243f05336b3 : ∀ t : ℚ, 2 ≤ t → let u := 1-1/t; let w := t^3; t/512 ≤ (w*((u-1)/2)^4+((t-1)/2)^4)/(w+1) := by
  intro t ht u w
  have pos : 0 < t := by linarith
  have wp : 0 < w + 1 := by unfold w; positivity
  apply (le_div_iff₀ wp).mpr
  have small : w + 1 ≤ 2 * t^3 := by
    unfold w
    have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1) (show (1 : ℚ) ≤ t by linarith) 3
    linarith
  have bound := mul_le_mul_of_nonneg_left small (show 0 ≤ t/512 by positivity)
  have tail := pow_le_pow_left₀ (show 0 ≤ t/4 by positivity)
    (show t/4 ≤ (t-1)/2 by linarith) 4
  have extra : 0 ≤ w*((u-1)/2)^4 := by unfold w; positivity
  linarith
