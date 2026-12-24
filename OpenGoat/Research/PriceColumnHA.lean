import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/- The residual after a distinguished member is removed from a family
   with a proper coloring of the leftover cells. No quota is needed. -/
namespace ResidualColors
open Finset

variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem member (V : Finset (Finset I)) (i : I) (X Y : Finset I)
    (pair : (V.filter (fun S => i ∈ S)) = {X,Y}) : X ∈ V := by
  have h : X ∈ V.filter (fun S => i ∈ S) := by rw [pair]; simp
  exact (mem_filter.mp h).1

/-- Each color can be replaced by the rectangle on its row projection
    and all common clear columns. Empty colors cause no difficulty. -/
theorem remove_and_project (clear : I → J → Prop)
    (f : Finset I → Finset (I × J))
    (full : ∀ S (x : I × J), x.1 ∈ S → (∀ i ∈ S, clear i x.2) → x ∈ f S)
    (H : Finset (I × J)) (V : Finset (Finset I)) (X : Finset I)
    (mem : X ∈ V) (m k : ℕ) (size : V.card ≤ m + 1)
    (c : I × J → Fin k)
    (ok : let E := H \ V.biUnion f
          ∀ x ∈ E, ∀ y ∈ E, c x = c y → clear x.1 y.2) :
    ∃ U : Finset (Finset I), U.card ≤ m + k ∧ H \ f X ⊆ U.biUnion f := by
  let E := H \ V.biUnion f
  let rows := fun j : Fin k => (E.filter fun x => c x = j).image Prod.fst
  refine ⟨V.erase X ∪ univ.image rows, ?_, ?_⟩
  · have a : (V.erase X).card ≤ m := by rw [card_erase_of_mem mem]; omega
    have b : (univ.image rows).card ≤ k := by
      exact card_image_le.trans (by simp)
    exact card_union_le _ _ |>.trans (Nat.add_le_add a b)
  · intro x hx
    obtain ⟨h, out⟩ := mem_sdiff.mp hx
    by_cases hit : x ∈ V.biUnion f
    · obtain ⟨S, hS, hhit⟩ := mem_biUnion.mp hit
      have ne : S ≠ X := fun e => out (e ▸ hhit)
      exact mem_biUnion.mpr ⟨S, mem_union_left _ (mem_erase.mpr ⟨ne,hS⟩), hhit⟩
    · have he : x ∈ E := mem_sdiff.mpr ⟨h,hit⟩
      refine mem_biUnion.mpr ⟨rows (c x), mem_union_right _
        (mem_image_of_mem rows (mem_univ _)), full _ x ?_ ?_⟩
      · exact mem_image_of_mem Prod.fst (mem_filter.mpr ⟨he,rfl⟩)
      · intro i hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
        obtain ⟨ey,same⟩ := mem_filter.mp hy
        exact ok y ey x he same

end ResidualColors
