import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem OG.Se36b752e98134d25e3104cb435dfecfa : ∀ t : ℚ, 2 ≤ t → let u := 1-1/t; let w := t^3; let L := fun (a b : ℚ) => w*((a+b*u-1)^2+(a-b*u)^2)+((a+b*t-1)^2+(a-b*t)^2); ∀ a b : ℚ, L a b ≤ L (1/2) (1/2) → a=1/2 ∧ b=1/2 := by
  intro t ht u w L a b opt
  have pt : 0 < t := by linarith
  have nz : t ≠ 0 := pt.ne'
  have eq : L a b - L (1/2) (1/2) = w * (2*(a-1/2)^2 + 2*((b-1/2)*u)^2) +
      (2*(a-1/2)^2 + 2*((b-1/2)*t)^2) := by
    unfold L w u
    field_simp
    ring
  have h : 0 ≤ w * (2*(a-1/2)^2 + 2*((b-1/2)*u)^2) := by unfold w; positivity
  have x := sq_nonneg (a-1/2)
  have y := sq_nonneg ((b-1/2)*t)
  have h1 : (a-1/2)^2 = 0 := by linarith
  have h2 : ((b-1/2)*t)^2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1),
    sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp h2)).resolve_right nz)⟩
