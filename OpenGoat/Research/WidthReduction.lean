import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic ingredients of the six-box width reduction.
   The associated enumeration is in WidthReduction.py. -/

namespace SixBoxWidth
open Finset
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]

/-- Pull a square of weighted sums back to the Gram matrix. -/
theorem expand (w : I → J → ℤ) (m : J → ℤ) :
    (∑ i, (∑ j, m j * w i j)^2) =
    ∑ j, ∑ k, m j * m k * (∑ i, w i j * w i k) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, m j * m k * (w i j * w i k) := by
      apply sum_congr rfl
      intro i _
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp only [mul_sum]

/-- Group weights by direction before squaring. -/
theorem by_direction [DecidableEq D] (g : J → D) (m : J → ℤ) :
    (∑ d, (∑ j, if g j = d then m j else 0)^2) =
      ∑ j, ∑ k, if g j = g k then m j * m k else 0 := by
  let w : D → J → ℤ := fun d j => if g j = d then 1 else 0
  have he (j k : J) :
      (∑ d, w d j * w d k) = if g j = g k then 1 else 0 := by
    simp [w, eq_comm]
  have hv (d : D) (j : J) : (if g j = d then m j else 0) = m j * w d j := by
    simp [w, mul_ite]
  simp_rw [hv, expand w m, he]
  simp [mul_ite]

/-- The order-five affine table has one inner product for equal
    lines, one for distinct parallel lines and one for crossing lines. -/
theorem affine_norm [DecidableEq J] [DecidableEq D] (w : I → J → ℤ) (g : J → D) (m : J → ℤ)
    (h : ∀ j k, (∑ i, w i j * w i k) =
        25 + (if j = k then 21125 else 0) - (if g j = g k then 425 else 0)) :
    (∑ i, (∑ j, m j * w i j)^2) =
      25 * (∑ j, m j)^2 + 21125 * (∑ j, (m j)^2) -
      425 * (∑ d, (∑ j, if g j = d then m j else 0)^2) := by
  rw [expand, by_direction]
  have he (j k : J) :
      m j * m k * (∑ i, w i j * w i k) =
      25 * (m j * m k) + (if j = k then 21125 * (m j)^2 else 0) -
        425 * (if g j = g k then m j * m k else 0) := by
    rw [h]
    by_cases hj : j = k
    · subst k
      simp
      ring
    · by_cases hg : g j = g k <;> simp [hj,hg] <;> ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib]
  simp [sq, sum_mul, mul_sum]
  rw [sum_comm]


/-- Turn a direction passing the homogeneous test into the
    inhomogeneous certificate at its optimal scaling. -/
theorem witness (q : I → ℤ) (i : I) (b : ℚ)
    (hu : 0 < ∑ j, (q j)^2)
    (h : (1820 - b) * (∑ j, (q j)^2 : ℤ) ≤ 1000 * (q i : ℚ)^2) :
    ∃ (s : ℤ) (d : ℕ), 0 < d ∧
      1820 * (d:ℚ)^2 ≤ b * (d:ℚ)^2 +
        1000 * (2 * (d:ℚ) * ((s * q i : ℤ):ℚ) -
          ((∑ j, (s * q j)^2 : ℤ):ℚ)) := by
  let u := ∑ j, (q j)^2
  have hud : ((u.toNat : ℕ) : ℚ) = (u : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ u from le_of_lt hu)
  have huq : (0 : ℚ) ≤ u := by
    exact_mod_cast (show 0 ≤ u from le_of_lt hu)
  have he : (∑ j, (q i * q j)^2) = (q i)^2 * u := by
    simp only [u, mul_pow, mul_sum]
  change (1820 - b) * (u : ℚ) ≤ 1000 * (q i : ℚ)^2 at h
  refine ⟨q i, u.toNat, by change 0 < u at hu; omega, ?_⟩
  rw [hud, he]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h huq]

/-- Above the enumerated range a fixed denominator suffices. -/
theorem wide (S b U : ℚ) (hs : 38 ≤ S)
    (hb : 75 * (S + 6) ≤ 2 * b)
    (hu : 6 * U + 4075 * S ^ 2 ≤ 126750 * (7 * S - 144)) :
    1820 * 3600^2 ≤ b * 3600^2 + 1000 * (2 * 3600 * (14*S) - U) := by
  linarith only [hs,hb,hu,sq_nonneg (S - 38)]

end SixBoxWidth
