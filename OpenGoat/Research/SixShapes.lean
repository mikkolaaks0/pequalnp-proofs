import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/- Two certificate steps for the six-rectangle question 4e5541c4b553.
   The numerical classification is separate. -/
namespace SixShapes
open Finset

/-- A positive first diagonal entry gives the determinant constraint
    already on integer arguments. No density or eigenvalue result is needed. -/
theorem minor (a b c : ℤ) (pos : 0 < a)
    (test : ∀ x y : ℤ, 0 ≤ a*x^2 + 2*b*x*y + c*y^2) :
    b^2 ≤ a*c := by
  have h : 0 ≤ a * (a*c-b^2) := by
    have e : a * (a*c-b^2) = a*(-b)^2 + 2*b*(-b)*a + c*a^2 := by ring
    rw [e]
    exact test (-b) a
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h pos)

/-- In particular, replacing the squared norm of the second vector
    by an upper bound is safe. -/
theorem minor_upper (a b c d : ℤ) (pos : 0 < a) (le : c ≤ d)
    (test : ∀ x y : ℤ, 0 ≤ a*x^2 + 2*b*x*y + c*y^2) :
    b^2 ≤ a*d :=
  (minor a b c pos test).trans (mul_le_mul_of_nonneg_left le pos.le)

variable {I : Type} [DecidableEq I]

/-- Pull a verified price bound back along a relabelling of cells.
    Only injectivity on the priced set is needed. -/
theorem relabel (s : Finset I) (p : I → I) (hin : Function.Injective p)
    (y : I → ℕ) :
    (∑ x ∈ s, y (p x)) = ∑ x ∈ s.image p, y x := by
  exact (Finset.sum_image (fun _ _ _ _ eq => hin eq)).symm

/-- The deletion list zeroes selected entries in a binary price vector.
    This is also the conversion used for its sum on each residual set. -/
theorem binary (s t : Finset I) :
    (∑ x ∈ s, if x ∈ t then (1:ℕ) else 0) = (s ∩ t).card := by
  rw [← sum_filter]
  have e : s.filter (fun x => x ∈ t) = s ∩ t := by ext; simp
  simp [e]

/-- A single binary witness works for all openings when all their
    intersections with its support satisfy the common budget. -/
theorem price (E Y : Finset I) (k : ℕ) (sub : Y ⊆ E)
    (boxes openings : Finset I → Prop)
    (cap : ∀ X, boxes X → (X ∩ Y).card ≤ k)
    (loss : ∀ O, openings O → 6*k + (Y ∩ O).card < Y.card) :
    ∃ y : I → ℕ, (∀ x, y x ≤ 680) ∧
      (∀ X, boxes X → (∑ x ∈ X, y x) ≤ k) ∧
      ∀ O, openings O → 6*k < ∑ x ∈ E \ O, y x := by
  refine ⟨fun x => if x ∈ Y then 1 else 0, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ Y <;> simp [h]
  · intro X h
    rw [binary]
    exact cap X h
  · intro O h
    rw [binary]
    have eq : (E \ O) ∩ Y = Y \ O := by
      ext x
      simp only [mem_sdiff, mem_inter]
      exact ⟨fun b => ⟨b.2,b.1.2⟩, fun b => ⟨⟨sub b.1,b.2⟩,b.1⟩⟩
    rw [eq]
    have split_card := card_sdiff_add_card_inter Y O
    have bound := loss O h
    omega

end SixShapes
