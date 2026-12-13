import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem OG.S4d27769f5c244a8be30803ceb5803fb8 : ∀ (n : ℕ) (x : Fin n → Bool) , (Finset.univ.filter fun i => x i = true).card = 1 → let a := fun i : Fin n => if x i = true then (1 : ZMod 2) else 0; (∀ i, x i = false → a i = 0) ∧ (∑ i, a i) = 1 ∧ (∀ j, x j = true → (∑ i, if i < j then a i else 0) = 0 ∧ (∑ i, if j < i then a i else 0) = 0) := by
  intro n x h a
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h
  have truth (i) : x i = true ↔ i = p := by
    have e : i ∈ (Finset.univ.filter fun k => x k = true) ↔ x i = true := by simp
    rw [← e,hp,Finset.mem_singleton]
  refine ⟨fun i hi => by simp [a,hi],?_,?_⟩
  · simp [a,truth]
  · intro j hj
    have eq := (truth j).mp hj
    subst j
    constructor
    · apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = p <;> simp [h,a,truth]
    · apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = p <;> simp [h,a,truth]
