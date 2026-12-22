import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace SevenRows
open Finset

def empty (n : ℕ) := if n = 0 then 1 else 0
def pairs (n : ℕ) := n * (n - 1) / 2

private theorem local_bound (r : ℕ) :
    3 * r + 4 * empty r ≤ 2 * pairs r + 4 := by
  by_cases h : r = 0
  · subst r
    decide
  have he : empty r = 0 := by simp [empty,h]
  rw [he]
  by_cases h4 : 4 ≤ r
  · have hs : 3 * r ≤ r * (r - 1) := by
      rw [Nat.mul_comm 3]
      exact Nat.mul_le_mul_left _ (by omega)
    unfold pairs
    omega
  · have h123 : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases h123 with hr | hr | hr <;> subst r <;> decide

/-- Count the lines avoiding seven points in one parallel class. -/
theorem one_direction (m : Fin 5 → ℕ) (pts : ∑ j, m j = 7) :
    2 * (∑ j, empty (m j)) + 1 ≤ ∑ j, pairs (m j) := by
  have h : (∑ j, (3 * m j + 4 * empty (m j))) ≤
      ∑ j, (2 * pairs (m j) + 4) :=
    Finset.sum_le_sum fun j _ => local_bound (m j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, pts] at h
  have const : (∑ _j : Fin 5, (4 : ℕ)) = 20 := by simp
  omega

/-- In a plane of order five, each of the six parallel classes partitions
    the points, and each pair is counted exactly once. -/
theorem seven_columns (m : Fin 6 → Fin 5 → ℕ)
    (pts : ∀ i, ∑ j, m i j = 7)
    (unique_pairs : ∑ i, ∑ j, pairs (m i j) = 21) :
    (∑ i, ∑ j, empty (m i j)) ≤ 7 := by
  have h : (∑ i, (2 * (∑ j, empty (m i j)) + 1)) ≤
      ∑ i, ∑ j, pairs (m i j) :=
    Finset.sum_le_sum fun i _ => one_direction (m i) (pts i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, unique_pairs] at h
  have const : (∑ _j : Fin 6, (1 : ℕ)) = 6 := by simp
  omega

/-- Consequently a seven-point block of gain 48 misses exactly
    one of its 49 cells in the residual set. -/
theorem lost_cell {I J : Type} [DecidableEq I] [DecidableEq J]
    (t : Finset I) (C : Finset J) (d : Finset (I × J))
    (ht : t.card = 7) (hc : C.card ≤ 7)
    (gain : (d ∩ (t ×ˢ C)).card = 48) :
    C.card = 7 ∧ ((t ×ˢ C) \ d).card = 1 := by
  have h : (d ∩ (t ×ˢ C)).card ≤ (t ×ˢ C).card := card_le_card inter_subset_right
  rw [gain,card_product,ht] at h
  have cw : C.card = 7 := by omega
  refine ⟨cw, ?_⟩
  rw [card_sdiff, gain, card_product, ht, cw]

end SevenRows
