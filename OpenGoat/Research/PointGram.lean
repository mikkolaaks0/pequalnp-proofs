import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

namespace AffineGram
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
        225 + (if j = k then 200000 else 0) - (if g j = g k then 40000 else 0)) :
    (∑ i, (∑ j, m j * w i j)^2) =
      225 * (∑ j, m j)^2 + 200000 * (∑ j, (m j)^2) -
      40000 * (∑ d, (∑ j, if g j = d then m j else 0)^2) := by
  rw [expand, by_direction]
  have he (j k : J) :
      m j * m k * (∑ i, w i j * w i k) =
      225 * (m j * m k) + (if j = k then 200000 * (m j)^2 else 0) -
        40000 * (if g j = g k then m j * m k else 0) := by
    rw [h]
    by_cases hj : j = k
    · subst k
      simp
      ring
    · by_cases hg : g j = g k <;> simp [hj,hg] <;> ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib]
  simp [sq, sum_mul, mul_sum]
  rw [sum_comm]

end AffineGram
