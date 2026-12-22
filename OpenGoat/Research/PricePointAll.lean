import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- The dual argument for the second alternative in a25d9d7549ed.
   E indexes row constraints and clear cell constraints together.
   Prices in the data files are expressed in thousandths. -/

namespace PointThree
open Finset
variable {A R : Type} [DecidableEq A]
  [CommRing R]

theorem exchange_payments {I : Type} [Fintype I] (E : Finset A)
    (p : A → R) (F : I → Finset A) (w : I → R) :
    (∑ x ∈ E, (∑ i, if x ∈ F i then w i else 0) * p x) =
    ∑ i, w i * (∑ x ∈ E ∩ F i, p x) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  simp only [ite_mul, zero_mul, sum_ite_mem, mul_sum]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A single finite certificate controls every completion, of any length. -/
theorem completion_bound {n : ℕ} (E : Finset A) (p d : A → R)
    (F : Fin 4 → Finset A) (X : Fin n → Finset A)
    (cost : Fin n → R) (scale : R) (error : A → R)
    (hp : ∀ x ∈ E, 0 ≤ p x) (hb : ∀ x ∈ E, p x ≤ 79)
    (hs : 0 ≤ scale) (hc : ∀ i, 0 ≤ cost i) (he : ∀ x ∈ E, 0 ≤ error x)
    (budget : 10012 + (∑ i, ∑ x ∈ E ∩ F i, p x) ≤ ∑ x ∈ E, d x * p x)
    (bill : ∀ i, (∑ x ∈ E ∩ X i, p x) ≤ 1000)
    (cover : ∀ x ∈ E, d x * scale ≤ (∑ i, if x ∈ F i then scale else 0) +
      (∑ i, if x ∈ X i then cost i else 0) + error x) :
    10012 * scale ≤ 1000 * (∑ i, cost i) + 79 * (∑ x ∈ E, error x) := by
  have hb' := mul_le_mul_of_nonneg_left budget hs
  have hw : scale * (∑ x ∈ E, d x * p x) ≤
      scale * (∑ i, ∑ x ∈ E ∩ F i, p x) +
      (∑ i, cost i * (∑ x ∈ E ∩ X i, p x)) +
      (∑ x ∈ E, error x * p x) := by
    have H := sum_le_sum (s := E) fun x hx =>
      mul_le_mul_of_nonneg_right (cover x hx) (hp x hx)
    simp only [add_mul, sum_add_distrib] at H
    rw [exchange_payments E p F (fun _ => scale), exchange_payments E p X cost,
        ← mul_sum] at H
    rw [mul_sum]
    exact le_trans (le_of_eq (sum_congr rfl (fun x _ => by
      rw [mul_comm (d x) scale, mul_assoc]))) H
  have hcost : (∑ i, cost i * (∑ x ∈ E ∩ X i, p x)) ≤ (∑ i, cost i) * 1000 := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bill i) (hc i)
  have herr : (∑ x ∈ E, error x * p x) ≤ (∑ x ∈ E, error x) * 79 := by
    rw [sum_mul]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hb x hx) (he x hx)
  linarith only [hb', hw, hcost, herr]

end PointThree
