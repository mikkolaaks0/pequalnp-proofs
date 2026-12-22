import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/- Two outcomes can use unrelated prices. The cutoff counts positions,
   so the argument allows the same block in different positions. -/
namespace SplitLoad
open Finset

variable {J : Type} [DecidableEq J]

/-- At least k favorable positions suffice. Bound their sum using
    the largest load of a selected position. -/
theorem one_side (u t : Finset J) (sub : t ⊆ u) (L : J → ℕ)
    (k M H : ℕ) (pos : 0 < k) (count : k ≤ t.card)
    (cap : ∀ i ∈ u, L i ≤ M)
    (discount : ∀ i ∈ t, k * L i + (u.card - k) * M < H) :
    (∑ i ∈ u, L i) < H := by
  have ne : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj,best⟩ := exists_max_image t L ne
  have hjm := cap j (sub hj)
  have size := card_le_card sub
  calc
    (∑ i ∈ u, L i) = (∑ i ∈ u \ t, L i) + ∑ i ∈ t, L i :=
      (Finset.sum_sdiff sub).symm
    _ ≤ (∑ _ ∈ u \ t, M) + ∑ _ ∈ t, L j :=
      Nat.add_le_add (sum_le_sum fun i hi => cap i (mem_sdiff.mp hi).1)
        (sum_le_sum best)
    _ = (u.card - t.card) * M + t.card * L j := by
      simp [card_sdiff_of_subset sub]
    _ ≤ k * L j + (u.card - k) * M := by
      have eq₁ : k * L j + (t.card - k) * L j = t.card * L j := by
        rw [← Nat.add_mul, Nat.add_sub_of_le count]
      have eq₂ : (u.card - t.card) * M + (t.card - k) * M = (u.card - k) * M := by
        rw [← Nat.add_mul, show u.card - t.card + (t.card - k) = u.card - k by omega]
      have e := Nat.mul_le_mul_left (t.card - k) hjm
      omega
    _ < H := discount j hj

/-- The two thresholds total one more than the number of positions.
    A strict deficit of either outcome rules out simultaneous coverage. -/
theorem separate (u : Finset J) (L : Bool → J → ℕ) (M H : Bool → ℕ)
    (l : ℕ) (pos : 1 ≤ l) (le : l ≤ u.card)
    (cap : ∀ o i, i ∈ u → L o i ≤ M o)
    (witness : ∀ i ∈ u, ∃ o : Bool,
      let k := if o then l else u.card + 1 - l
      k * L o i + (u.card - k) * M o < H o) :
    ¬ ∀ o, H o ≤ ∑ i ∈ u, L o i := by
  classical
  intro coverage
  let t := u.filter fun i => l * L true i + (u.card - l) * M true < H true
  have sub : t ⊆ u := filter_subset _ _
  by_cases h : l ≤ t.card
  · apply Nat.not_le_of_lt (one_side u t sub (L true) l (M true) (H true)
      pos h (cap true) (fun _ hi => (mem_filter.mp hi).2))
    exact coverage true
  · have size : (u \ t).card = u.card - t.card := card_sdiff_of_subset sub
    apply Nat.not_le_of_lt _ (coverage false)
    refine one_side u (u \ t) sdiff_subset (L false) (u.card + 1 - l)
      (M false) (H false) (by omega) (by omega) (cap false) ?_
    intro i hi
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
    obtain ⟨o,good⟩ := witness i hu
    cases o with
    | false => exact good
    | true => exact (hn (mem_filter.mpr ⟨hu,good⟩)).elim

end SplitLoad
