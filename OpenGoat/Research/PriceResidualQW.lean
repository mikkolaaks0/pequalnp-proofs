import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CappedDual
open Finset

/-- A partial fractional cover with per-cell deficits can
    obstruct every price subject to the 1/25 cell cap. -/
theorem obstruction {X K : Type} [DecidableEq X] (E : Finset X)
    (t : Finset K) (blocks : K → Finset X) (m : K → ℕ)
    (gap w : X → ℕ) (N d b : ℕ) (pos : 0 < N)
    (partialCover : ∀ i ∈ E, N ≤ (∑ j ∈ t, if i ∈ blocks j then m j else 0) + gap i)
    (budget : 25 * (∑ j ∈ t, m j) + (∑ i ∈ E, gap i) ≤ 25 * N * 10)
    (price : ∀ j ∈ t, ∑ i ∈ E ∩ blocks j, w i ≤ d)
    (bound : ∀ i ∈ E, w i ≤ b) (cap : 25 * b ≤ d) :
    ∑ i ∈ E, w i ≤ 10 * d := by
  have term : ∀ j ∈ t, (∑ i ∈ E, (if i ∈ blocks j then m j else 0) * (25 * w i))
      ≤ (25 * m j) * d := by
    intro j hj
    calc
      _ = ∑ i ∈ E, if i ∈ blocks j then 25 * m j * w i else 0 := by
        refine sum_congr rfl ?_
        intro i _
        split
        · ac_rfl
        · simp
      _ = 25 * m j * ∑ i ∈ E ∩ blocks j, w i := by
        rw [← sum_filter, ← mul_sum]
        have h : E.filter (fun i => i ∈ blocks j) = E ∩ blocks j := by ext; simp
        rw [h]
      _ ≤ _ := Nat.mul_le_mul_left _ (price j hj)
  have excess : (∑ i ∈ E, gap i * (25 * w i)) ≤ (∑ i ∈ E, gap i) * d := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (le_trans
      (Nat.mul_le_mul_left 25 (bound i hi)) cap)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 25 * N by omega)
  calc
    _ = ∑ i ∈ E, N * (25 * w i) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ac_rfl
    _ ≤ ∑ i ∈ E, ((∑ j ∈ t, if i ∈ blocks j then m j else 0) + gap i) * (25 * w i) :=
      sum_le_sum fun i hi => Nat.mul_le_mul_right _ (partialCover i hi)
    _ = (∑ j ∈ t, ∑ i ∈ E, (if i ∈ blocks j then m j else 0) * (25 * w i)) +
        ∑ i ∈ E, gap i * (25 * w i) := by
      simp_rw [add_mul, sum_mul]
      rw [sum_add_distrib, sum_comm]
    _ ≤ (∑ j ∈ t, 25 * m j * d) + (∑ i ∈ E, gap i) * d :=
      Nat.add_le_add (sum_le_sum term) excess
    _ = (25 * (∑ j ∈ t, m j) + (∑ i ∈ E, gap i)) * d := by
      rw [← sum_mul, ← mul_sum, add_mul]
    _ ≤ 25 * N * (10 * d) := by
      rw [← Nat.mul_assoc (25*N)]
      exact Nat.mul_le_mul_right _ budget


section Residual
variable {I X : Type} [Fintype I] [DecidableEq I]
variable (ok : I → X → Prop) [∀ i x, Decidable (ok i x)]
variable (row : X → I) (D : Finset X)

def part (a : Finset I) : Finset X :=
  D.filter fun x => row x ∈ a ∧ ∀ i ∈ a, ok i x

/-- Closing with respect to the columns still occurring in the residual
    gives an admissible extension for the conditional load test. -/
theorem admissible (a : Finset I) :
    ∃ b : Finset I, part ok row D a ⊆ part ok row D b ∧
      ∀ i, (∀ x ∈ part ok row D b, ok i x) → i ∈ b := by
  let b := univ.filter (fun i => ∀ x ∈ part ok row D a, ok i x)
  have incl : a ⊆ b := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun _ hx => (mem_filter.mp hx).2.2 i hi⟩
  have sub : part ok row D a ⊆ part ok row D b := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, incl (mem_filter.mp hx).2.1,
      fun i hi => (mem_filter.mp hi).2 x hx⟩
  exact ⟨b,sub,fun i h => mem_filter.mpr ⟨mem_univ _,fun x hx => h _ (sub hx)⟩⟩

end Residual

end CappedDual
