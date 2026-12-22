import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

namespace PointLines
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J]

private theorem overlap (H : I → Finset J) (p : I) (s : Finset I)
    (pair : ∀ a b, a ≠ b → (H a ∩ H b).card ≤ 1) (hp : p ∉ s) :
    (H p ∩ s.biUnion H).card ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : p ≠ a := by
      intro e
      exact hp (mem_insert.mpr (Or.inl e))
    have hps : p ∉ s := fun hs => hp (mem_insert_of_mem hs)
    rw [biUnion_insert, card_insert_of_notMem ha]
    have sub : H p ∩ (H a ∪ s.biUnion H) ⊆
        (H p ∩ s.biUnion H) ∪ (H p ∩ H a) := by
      intro x hx
      obtain ⟨hl, hr⟩ := mem_inter.mp hx
      rcases mem_union.mp hr with h | h
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hl, h⟩))
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hl, h⟩))
    exact le_trans (card_le_card sub)
      (le_trans (card_union_le _ _) (Nat.add_le_add (ih hps) (pair _ _ hpa)))

/-- The union of the incident line sets has size at least
    k times the number of points minus the number of pairs. -/
theorem hit_bound (H : I → Finset J) (k : ℕ) (s : Finset I)
    (degree : ∀ a, (H a).card = k)
    (pair : ∀ a b, a ≠ b → (H a ∩ H b).card ≤ 1) :
    2 * k * s.card + s.card ≤ 2 * (s.biUnion H).card + s.card * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := overlap H a s pair ha
    have e := card_union_add_card_inter (H a) (s.biUnion H)
    rw [degree] at e
    rw [biUnion_insert, card_insert_of_notMem ha]
    nlinarith

/-- At height at most five a gain of fifty forces height five
    and width ten in any 30-line system with the bound above. -/
theorem five_by_ten (x c : ℕ) (hx : x ≤ 5)
    (bound : 12*x + x + 2*c ≤ 60 + x*x) (large : 50 ≤ x*c) :
    x = 5 ∧ c = 10 := by
  have split : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end PointLines
