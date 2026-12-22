import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace BoundedResidual
open Finset

/-- Uniform cell prices automatically handle blocks of size at most 25.
    Every other block is assumed to have a priced extension. -/
theorem cap_all {X U : Type} (cells : U → Finset X)
    (w : X → ℕ) (d b : ℕ) (low : 25*b ≤ d) (small : ∀ i, w i ≤ b)
    (large : ∀ a, 25 < (cells a).card →
      ∃ s : Finset X, cells a ⊆ s ∧ ∑ i ∈ s, w i ≤ d) :
    ∀ a, ∑ i ∈ cells a, w i ≤ d := by
  intro a
  by_cases h : 25 < (cells a).card
  · obtain ⟨s,hs,cost⟩ := large a h
    exact le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)) cost
  · calc
      _ ≤ ∑ _i ∈ cells a, b := sum_le_sum fun i _ => small i
      _ = (cells a).card * b := by simp
      _ ≤ 25 * b := Nat.mul_le_mul_right _ (Nat.le_of_not_gt h)
      _ ≤ d := low

/-- A witness for the stronger unrestricted test rules out ten covers
    without any exchange or ordering assumptions. -/
theorem no_cover {X U : Type} [DecidableEq X] (E : Finset X)
    (cells : U → Finset X) (w : X → ℕ) (d : ℕ)
    (cost : ∀ a, ∑ i ∈ cells a, w i ≤ d)
    (demand : 10 * d < ∑ i ∈ E, w i) (r : Fin 10 → U) :
    ¬ E ⊆ univ.biUnion (fun k => cells (r k)) := by
  intro h
  apply Nat.not_le_of_lt demand
  calc
    _ ≤ ∑ i ∈ E, ∑ k : Fin 10, if i ∈ cells (r k) then w i else 0 := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨k,hk,hik⟩ := mem_biUnion.mp (h hi)
      have a := single_le_sum (f := fun t => if i ∈ cells (r t) then w i else 0)
        (fun _ _ => Nat.zero_le _) hk
      simpa only [hik, ↓reduceIte] using a
    _ = ∑ k : Fin 10, ∑ i ∈ E, if i ∈ cells (r k) then w i else 0 := sum_comm
    _ ≤ ∑ k : Fin 10, ∑ i ∈ cells (r k), w i := by
      refine sum_le_sum ?_
      intro k _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ _k : Fin 10, d := sum_le_sum fun k _ => cost _
    _ = 10 * d := by simp


section Saturation
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (ok : I → J → Prop) [∀ i j, Decidable (ok i j)]

def common (s : Finset I) := (univ : Finset J).filter (fun j => ∀ i ∈ s, ok i j)
def saturate (s : Finset I) :=
  (univ : Finset I).filter (fun i => ∀ j ∈ common ok s, ok i j)
def hits (E : Finset (I × J)) (s : Finset I) :=
  E.filter fun x => x.1 ∈ s ∧ x.2 ∈ common ok s

/-- Adding all compatible rows does not discard any available column.
    Thus both the minimum height and the minimum gain are preserved. -/
theorem grow (s : Finset I) (E : Finset (I × J)) :
    s ⊆ saturate ok s ∧ common ok (saturate ok s) = common ok s ∧
    hits ok E s ⊆ hits ok E (saturate ok s) := by
  have sub : s ⊆ saturate ok s := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hj).2 i hi⟩
  have fixed : common ok (saturate ok s) = common ok s := by
    ext j
    constructor
    · intro hj
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hj).2 i (sub hi)⟩
    · intro hj
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hi).2 j hj⟩
  refine ⟨sub, fixed, ?_⟩
  intro x hx
  obtain ⟨e, hx, hy⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨e,sub hx, by rwa [fixed]⟩

end Saturation

end BoundedResidual
