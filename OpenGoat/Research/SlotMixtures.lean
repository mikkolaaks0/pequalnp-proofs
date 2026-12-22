import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- A test for a limitation of nonnegative pricing. Index r ranges over
   supported pairs (slot class, rectangle). The charge limit can depend
   on that class. All quantities are natural numbers after scaling. -/
namespace SlotMixtures
open Finset

theorem price_bound {I R : Type} (s : Finset I) (t : Finset R)
    (price need : I → ℕ) (weight limit : R → ℕ)
    (supply : R → I → ℕ) (D : ℕ)
    (met : ∀ i ∈ s, D * need i ≤ ∑ r ∈ t, weight r * supply r i)
    (cap : ∀ r ∈ t, (∑ i ∈ s, supply r i * price i) ≤ limit r) :
    D * (∑ i ∈ s, need i * price i) ≤ ∑ r ∈ t, weight r * limit r := by
  calc
    D * (∑ i ∈ s, need i * price i)
        = ∑ i ∈ s, D * need i * price i := by
            simp only [Finset.mul_sum, Nat.mul_assoc]
    _ ≤ ∑ i ∈ s, (∑ r ∈ t, weight r * supply r i) * price i :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (met i hi)
    _ = ∑ r ∈ t, weight r * (∑ i ∈ s, supply r i * price i) := by
      simp only [Finset.sum_mul, Nat.mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ r ∈ t, weight r * limit r :=
      Finset.sum_le_sum fun r hr => Nat.mul_le_mul_left _ (cap r hr)

theorem no_separation (cost allowance : ℕ)
    (h : 100110000 * cost ≤ 100000000 * allowance) :
    cost ≤ allowance := by omega

end SlotMixtures
