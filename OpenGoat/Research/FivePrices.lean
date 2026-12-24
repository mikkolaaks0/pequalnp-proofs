import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Card

/- Scalar checks for the price record of OpenGoat 9990f0183f22.
   This file deliberately separates the finite arithmetic data. -/
namespace FivePrices
open Finset

variable {I : Type} [DecidableEq I]

def price (E : Finset I) (d : I → ℕ) (x : I) :=
  if x ∈ E then 680 - d x else 0

theorem bounded (E : Finset I) (d : I → ℕ) (x : I) :
    price E d x ≤ 680 := by
  unfold price
  split <;> omega

/-- This is the identity checked by the bit planes. -/
theorem total (E X : Finset I) (d : I → ℕ) (hd : ∀ i, d i ≤ 680) :
    (∑ x ∈ X, price E d x) + (∑ x ∈ X ∩ E, d x) = (X ∩ E).card * 680 := by
  have eq : X.filter (fun x => x ∈ E) = X ∩ E := by ext; simp
  unfold price
  rw [← sum_filter, eq, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ X ∩ E, 680 :=
      sum_congr rfl fun x _ => Nat.sub_add_cancel (hd x)
    _ = _ := by simp

/-- A small rectangle requires no evaluation of the reductions. -/
theorem small (E X : Finset I) (d : I → ℕ) (k : ℕ)
    (tiny : X.card ≤ k / 680) : (∑ x ∈ X, price E d x) ≤ k := by
  calc
    _ ≤ ∑ _x ∈ X, 680 := sum_le_sum fun i _ => bounded E d i
    _ = X.card * 680 := by simp
    _ ≤ k := by omega

/-- It suffices to check a single support E against each opening O.
    Neither the prices nor their cap may depend on O. -/
theorem uniform (E : Finset I) (k : ℕ) (d : I → ℕ)
    (boxes openings : Finset I → Prop)
    (cap : ∀ X, boxes X → k / 680 < X.card → (∑ x ∈ X, price E d x) ≤ k)
    (loss : ∀ O, openings O →
        7*k + (∑ x ∈ E ∩ O, price E d x) < ∑ x ∈ E, price E d x) :
    ∃ y : I → ℕ, (∀ x, y x ≤ 680) ∧
      (∀ X, boxes X → (∑ x ∈ X, y x) ≤ k) ∧
      ∀ O, openings O → 7*k < ∑ x ∈ E \ O, y x := by
  refine ⟨price E d, bounded E d, ?_, ?_⟩
  · intro X h
    rcases le_or_gt X.card (k/680) with a|a
    · exact small E X d k a
    · exact cap X h a
  · intro O h
    have eq : E \ (E ∩ O) = E \ O := by
      ext x
      by_cases hx : x ∈ E <;> simp [hx]
    have split_sum : (∑ x ∈ E \ (E ∩ O), price E d x) +
        (∑ x ∈ E ∩ O, price E d x) = ∑ x ∈ E, price E d x :=
      sum_sdiff inter_subset_left
    rw [eq] at split_sum
    have z := loss O h
    omega

end FivePrices
