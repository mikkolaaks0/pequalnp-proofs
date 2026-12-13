import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem OG.S2fed24a7883e3df31cc80f8c20338c23 : ∀ a b c d : ℚ, let r : ℚ := 1; |a| ≤ r → |a+b| ≤ r → |c| ≤ r → |a+b+d| ≤ r → (|a| + |b| + |c| + |d|) = 6 → (a = 1 ∧ b = -2 ∧ d = 2 ∨ a = -1 ∧ b = 2 ∧ d = -2) ∧ |c| = 1 := by
  intro a b c d r ha hab hc habd mass
  change |a| ≤ 1 at ha
  change |c| ≤ 1 at hc
  change |a+b| ≤ 1 at hab
  change |a+b+d| ≤ 1 at habd
  have bb : |b| ≤ 2 := by
    apply abs_le.mpr
    have h := abs_le.mp ha
    have k := abs_le.mp hab
    constructor <;> linarith
  have dd : |d| ≤ 2 := by
    apply abs_le.mpr
    have h := abs_le.mp hab
    have k := abs_le.mp habd
    constructor <;> linarith
  have A : |a| = 1 := by linarith
  have B : |b| = 2 := by linarith
  have D : |d| = 2 := by linarith
  refine ⟨?_,by linarith⟩
  have h := abs_le.mp hab
  have k := abs_le.mp habd
  rw [abs_eq (by norm_num : (0 : ℚ) ≤ 1)] at A
  rw [abs_eq (by norm_num : (0 : ℚ) ≤ 2)] at B D
  rcases A with a1|a2
  · left
    refine ⟨a1,?_,?_⟩ <;> rcases B with h1|h2 <;> rcases D with h3|h4 <;> linarith
  · right
    refine ⟨a2,?_,?_⟩ <;> rcases B with h1|h2 <;> rcases D with h3|h4 <;> linarith
