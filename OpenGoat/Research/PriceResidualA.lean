import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ResidualClosure
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

def columns (r : I → J → Bool) (A : Finset I) : Finset J :=
  univ.filter (fun j => ∀ i ∈ A, r i j = true)

def rows (r : I → J → Bool) (C : Finset J) : Finset I :=
  univ.filter (fun i => ∀ j ∈ C, r i j = true)

def cells (r : I → J → Bool) (E : Finset (I × J)) (A : Finset I) :=
  E ∩ (A ×ˢ columns r A)

/-- A bound for the nonempty closed products suffices for arbitrary
    row sets, even if E itself is not a product. -/
theorem arbitrary_load (r : I → J → Bool) (E : Finset (I × J))
    (p : I × J → ℕ) (b : ℕ)
    (test : ∀ T : Finset I, T.Nonempty → (columns r T).Nonempty →
      rows r (columns r T) = T → (∑ x ∈ cells r E T, p x) ≤ b)
    (A : Finset I) : (∑ x ∈ cells r E A, p x) ≤ b := by
  let T := rows r (columns r A)
  have incl : A ⊆ T := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hj).2 i hi⟩
  have eq : columns r T = columns r A := by
    ext j
    constructor
    · intro hj
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hj).2 i (incl hi)⟩
    · intro hj
      exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hi).2 j hj⟩
  by_cases hn : (cells r E A).Nonempty
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_inter.mp hx).2
    have cl : rows r (columns r T) = T := by rw [eq]
    have bound := test T ⟨_, incl hi⟩ (by rw [eq]; exact ⟨_,hj⟩) cl
    have sub : cells r E A ⊆ cells r E T := by
      intro y hy
      obtain ⟨h0,h1⟩ := mem_inter.mp hy
      obtain ⟨hi',hj'⟩ := mem_product.mp h1
      refine mem_inter.mpr ⟨h0,mem_product.mpr ⟨incl hi',?_⟩⟩
      rw [eq]
      exact hj'
    exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)) bound
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact Nat.zero_le _

end ResidualClosure
