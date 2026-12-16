import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem OG.S30515313d90cce56035415831a952c75 : ∀ r s x y z : ℚ, r ≤ 2/7 → s ≤ 2/7 → (1-r)*x ≤ 1/35 → (1-s)*y ≤ 1/35 → -(1/25) ≤ z → 2*x+y-2*z=1/5 → r=2/7 ∧ s=2/7 ∧ x=1/25 ∧ y=1/25 := by
  intro r s x y z hr hs hx hy hz ht
  have xle : x ≤ 1/25 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ x by linarith)]
  have yle : y ≤ 1/25 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ y by linarith)]
  have ex : x = 1/25 := by linarith
  have ey : y = 1/25 := by linarith
  rw [ex] at hx
  rw [ey] at hy
  exact ⟨by linarith, by linarith, ex, ey⟩
