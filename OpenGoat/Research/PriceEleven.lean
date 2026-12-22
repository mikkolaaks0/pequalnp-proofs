import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/- Two levels of integer pricing for a multiset of rectangles.
   Positions rather than rectangles are erased, so repeats are allowed. -/
namespace ConditionalPrices
open Finset

variable {I R P : Type}

def value (s : Finset I) (d p : I → ℕ) := ∑ i ∈ s, d i * p i

theorem averaging (s : Finset I) (d p : I → ℕ)
    (supply : R → I → ℕ) (u : Finset P) (r : P → R) (hu : 0 < u.card)
    (cover : ∀ i ∈ s, d i ≤ ∑ j ∈ u, supply (r j) i) :
    ∃ j ∈ u, value s d p ≤ u.card * value s (supply (r j)) p := by
  have bound : value s d p ≤ ∑ j ∈ u, value s (supply (r j)) p := by
    unfold value
    calc
      (∑ i ∈ s, d i * p i)
          ≤ ∑ i ∈ s, (∑ j ∈ u, supply (r j) i) * p i :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (cover i hi)
      _ = ∑ j ∈ u, ∑ i ∈ s, supply (r j) i * p i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
  by_contra hn
  have lt : ∀ j ∈ u, u.card * value s (supply (r j)) p < value s d p := by
    intro j hj
    exact Nat.lt_of_not_ge (fun h => hn ⟨j, hj, h⟩)
  have impossible : u.card * value s d p < u.card * value s d p := by
    calc
      u.card * value s d p ≤ u.card * ∑ j ∈ u, value s (supply (r j)) p :=
        Nat.mul_le_mul_left _ bound
      _ = ∑ j ∈ u, u.card * value s (supply (r j)) p := Finset.mul_sum ..
      _ < ∑ _j ∈ u, value s d p :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hu) lt
      _ = u.card * value s d p := by simp
  exact Nat.lt_irrefl _ impossible

/-- It suffices to check a conditional certificate for each block whose
    root load is at least the average required load. -/
theorem exclude [DecidableEq P] (s : Finset I) (d p : I → ℕ)
    (supply : R → I → ℕ) (legal : R → Prop) (n : ℕ) (hn : 0 < n)
    (children : ∀ t, legal t → value s d p ≤ (n + 1) * value s (supply t) p →
      ∃ q : I → ℕ, ∀ w, legal w →
        n * value s (supply w) q < value s (fun i => d i - supply t i) q)
    (u : Finset P) (hu : u.card = n + 1) (r : P → R) (ok : ∀ j ∈ u, legal (r j)) :
    ¬ ∀ i ∈ s, d i ≤ ∑ j ∈ u, supply (r j) i := by
  intro cover
  obtain ⟨j, hj, heavy⟩ := averaging s d p supply u r (by omega) cover
  rw [hu] at heavy
  obtain ⟨q, bound⟩ := children (r j) (ok j hj) heavy
  have size : (u.erase j).card = n := by rw [card_erase_of_mem hj, hu]; omega
  have rest : ∀ i ∈ s, d i - supply (r j) i ≤ ∑ k ∈ u.erase j, supply (r k) i := by
    intro i hi
    have h := cover i hi
    rw [← Finset.add_sum_erase _ _ hj] at h
    omega
  obtain ⟨k, hk, h⟩ := averaging s _ q supply (u.erase j) r (by omega) rest
  rw [size] at h
  exact Nat.not_le_of_lt (bound (r k) (ok k (mem_of_mem_erase hk))) h

end ConditionalPrices
