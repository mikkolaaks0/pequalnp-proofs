import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- The algebraic step in the row-eight packing certificates. The data
   checks supplying the two integer inequalities are in WideEight.py. -/
namespace RowEight
open Finset

variable {α β : Type} [DecidableEq α]

theorem normalize (E : Finset α) (allowed : Finset α → Prop) (p : α → ℕ)
    (ht : 2300 < ∑ i ∈ E, p i)
    (hc : ∀ U, allowed U → (∑ i ∈ U, p i) ≤ 255) :
    ∃ price : α → ℚ, (∀ i ∈ E, 0 ≤ price i) ∧ (902 : ℚ) < (∑ i ∈ E, price i) ∧
      ∀ U, allowed U → (∑ i ∈ E ∩ U, price i) ≤ 100 := by
  refine ⟨fun i => (100/255 : ℚ) * p i, ?_, ?_, ?_⟩
  · intro i _
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  · have t : (2301 : ℚ) ≤ ∑ i ∈ E, (p i : ℚ) := by
      exact_mod_cast (show 2301 ≤ ∑ i ∈ E, p i from ht)
    rw [← Finset.mul_sum]
    linarith
  · intro U hU
    have t : (∑ i ∈ E ∩ U, p i) ≤ 255 :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.inter_subset_right)) (hc U hU)
    have w : (∑ i ∈ E ∩ U, (p i : ℚ)) ≤ 255 := by exact_mod_cast t
    rw [← Finset.mul_sum]
    linarith

theorem fractional_cover (E : Finset α) (S : Finset β) (C : β → Finset α)
    (price : α → ℚ) (w : β → ℚ)
    (hp : ∀ i ∈ E, 0 ≤ price i)
    (ht : (902 : ℚ) < ∑ i ∈ E, price i)
    (hc : ∀ j ∈ S, (∑ i ∈ E ∩ C j, price i) ≤ 100)
    (hw : ∀ j ∈ S, 0 ≤ w j)
    (cov : ∀ i ∈ E, (1 : ℚ) ≤ ∑ j ∈ S, if i ∈ C j then w j else 0) :
    (902 / 100 : ℚ) < ∑ j ∈ S, w j := by
  have b : (902 : ℚ) < (∑ j ∈ S, w j) * 100 := by
    calc
      (902 : ℚ) < ∑ i ∈ E, price i := ht
      _ ≤ ∑ i ∈ E, (∑ j ∈ S, if i ∈ C j then w j else 0) * price i :=
        Finset.sum_le_sum fun i hi => by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (cov i hi) (hp i hi)
      _ = ∑ j ∈ S, w j * ∑ i ∈ E ∩ C j, price i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro j _
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.mul_sum]
      _ ≤ ∑ j ∈ S, w j * 100 :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hc j hj) (hw j hj)
      _ = _ := (Finset.sum_mul ..).symm
  linarith only [b]

end RowEight
