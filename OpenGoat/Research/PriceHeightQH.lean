import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

namespace DirectPrice
open Finset

/-- A direct price on all legal rectangles removes the need
    for a preliminary list of nonlinear filters. -/
theorem empty_filters {X R : Type} [Fintype X]
    (closed : R → Prop) (u : R → X → ℕ) (e : X → ℕ)
    (w : X → ℕ) (k : ℕ)
    (expensive : 10*k < ∑ i, w i * e i)
    (cap : ∀ r, closed r → (∑ i, w i * u r i) ≤ k) :
    ∃ F : List (Finset X × (ℕ → ℕ)),
      (∀ g ∈ F, g.2 0 = 0 ∧ Monotone g.2 ∧ ∀ a b, g.2 (a+b) ≤ g.2 a + g.2 b) ∧
      let f := fun z : X → ℕ => (F.map (fun g => g.2 (∑ i ∈ g.1, z i))).sum
      (∀ r, closed r → f (u r) ≤ 1000009) ∧
        ∃ (v : X → ℕ) (c : ℕ), 10*c < ∑ i, v i * e i ∧
          ∀ r, closed r → f (e - u r) ≤ 9000081 → (∑ i, v i * u r i) ≤ c := by
  refine ⟨[], by simp, ?_⟩
  exact ⟨fun _ _ => Nat.zero_le _, w,k,expensive,fun r h _ => cap r h⟩

/-- Even a fractional combination of ten allowed blocks cannot
    meet e. Multiplicities are in units of 1/N. -/
theorem no_fraction {X R : Type} [Fintype X] (u : R → X → ℕ)
    (e w : X → ℕ) (k : ℕ) (t : Finset R)
    (expensive : 10*k < ∑ i, w i * e i)
    (cap : ∀ r ∈ t, (∑ i, w i * u r i) ≤ k)
    (m : R → ℕ) (N : ℕ) (pos : 0 < N)
    (budget : ∑ r ∈ t, m r ≤ N*10) :
    ¬ ∀ i, N * e i ≤ ∑ r ∈ t, m r * u r i := by
  intro cov
  apply Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left expensive pos)
  calc
    N * (∑ i, w i * e i) = ∑ i, w i * (N * e i) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => Nat.mul_left_comm ..
    _ ≤ ∑ i, w i * ∑ r ∈ t, m r * u r i :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left _ (cov i)
    _ = ∑ r ∈ t, m r * ∑ i, w i * u r i := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Nat.mul_left_comm ..
    _ ≤ ∑ r ∈ t, m r * k :=
      sum_le_sum fun r hr => Nat.mul_le_mul_left _ (cap r hr)
    _ = (∑ r ∈ t, m r) * k := (sum_mul ..).symm
    _ ≤ N * (10*k) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ budget

end DirectPrice
