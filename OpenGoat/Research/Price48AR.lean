import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace AffineFour
open Finset

private theorem overlap {α : Type} [DecidableEq α] (A B C : Finset α) :
    ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
  have sub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x h
    obtain ⟨hu, hc⟩ := mem_inter.mp h
    exact mem_union.mpr ((mem_union.mp hu).imp
      (fun ha => mem_inter.mpr ⟨ha, hc⟩) (fun hb => mem_inter.mpr ⟨hb, hc⟩))
  exact le_trans (card_le_card sub) (card_union_le _ _)

/-- Four points of the affine plane hit at least eighteen lines.
    Only the line degree and the pairwise incidence bounds are needed. -/
theorem hit_eighteen {α : Type} [DecidableEq α] (A B C D : Finset α)
    (a : A.card = 6) (b : B.card = 6) (c : C.card = 6) (d : D.card = 6)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (ad : (A ∩ D).card ≤ 1)
    (bc : (B ∩ C).card ≤ 1) (bd : (B ∩ D).card ≤ 1) (cd : (C ∩ D).card ≤ 1) :
    18 ≤ (A ∪ B ∪ C ∪ D).card := by
  have u := card_union_add_card_inter A B
  have v := card_union_add_card_inter (A ∪ B) C
  have w := card_union_add_card_inter (A ∪ B ∪ C) D
  have i := overlap A B C
  have j := overlap A B D
  have k := overlap (A ∪ B) C D
  omega

/-- At gain 48 the common clear columns have size twelve, and every
    cell of the product is still available. -/
theorem gain_48 {I J : Type} [DecidableEq I] [DecidableEq J]
    (t : Finset I) (C : Finset J) (d : Finset (I × J))
    (ht : t.card = 4) (hc : C.card ≤ 12) :
    (d ∩ (t ×ˢ C)).card = 48 ↔ C.card = 12 ∧ t ×ˢ C ⊆ d := by
  constructor
  · intro h
    have le : (d ∩ (t ×ˢ C)).card ≤ (t ×ˢ C).card :=
      card_le_card inter_subset_right
    rw [card_product,ht] at le
    have he : C.card = 12 := by omega
    have eq : d ∩ (t ×ˢ C) = t ×ˢ C := eq_of_subset_of_card_le
      inter_subset_right (by rw [h,card_product,ht,he])
    exact ⟨he, eq ▸ (show d ∩ (t ×ˢ C) ⊆ d from inter_subset_left)⟩
  · rintro ⟨he, sub⟩
    rw [inter_eq_right.mpr sub, card_product, ht, he]

end AffineFour
