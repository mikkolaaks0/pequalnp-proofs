import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

namespace PointThree
open Finset

/-- Eliminate t exactly before enumerating pairs. -/
theorem projection {I : Type} [Fintype I] (q : I → ℚ) (i : I)
    (h : (∑ r, (q r)^2) ≠ 0) :
    let t := q i / (∑ r, (q r)^2)
    2 * (t * q i) - (∑ r, (t * q r)^2) = (q i)^2 / (∑ r, (q r)^2) := by
  let d := ∑ r, (q r)^2
  let t := q i / d
  have ht : t * d = q i := div_mul_cancel₀ _ h
  have hs : (∑ r, (t * q r)^2) = t^2 * d := by
    unfold d
    simp only [mul_pow, mul_sum]
  change 2 * (t * q i) - (∑ r, (t * q r)^2) = (q i)^2 / d
  rw [hs, sq t, mul_assoc t t d, ht]
  have hr : t * q i = (q i)^2 / d := by
    change (q i / d) * q i = _
    rw [div_mul_eq_mul_div, sq]
  rw [hr]
  ring

/-- If the closed extension keeps the clear columns, its bill
    dominates the old bill. A and B may be arbitrary nonnegative
    row and cell prices in any ordered ring. -/
theorem bill_mono {I J R : Type} [DecidableEq I] [DecidableEq J]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : I → R) (b : I × J → R) (ha : ∀ i, 0 ≤ a i) (hb : ∀ x, 0 ≤ b x)
    (A T : Finset I) (C : Finset J) (h : A ⊆ T) :
    (∑ i ∈ A, a i) + (∑ x ∈ A ×ˢ C, b x) ≤
    (∑ i ∈ T, a i) + (∑ x ∈ T ×ˢ C, b x) := by
  have incl : A ×ˢ C ⊆ T ×ˢ C := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨h hl,hr⟩
  exact add_le_add (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => ha i))
    (sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => hb x))

end PointThree
