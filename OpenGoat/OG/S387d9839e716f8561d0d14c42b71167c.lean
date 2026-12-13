import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem OG.S387d9839e716f8561d0d14c42b71167c : ∀ (n : ℕ) (x : Fin n → Bool) (a : Fin n → ZMod 2) , (∃ b c : Fin n → ZMod 2, (∀ j, x j = true → b j = 0 ∧ c j = 0) ∧ ∀ j, (∑ i, if i < j then a i else 0) + b j = 0 ∧ (∑ i, if j < i then a i else 0) + c j = 0) ↔ (∀ j, x j = true → (∑ i, if i < j then a i else 0) = 0 ∧ (∑ i, if j < i then a i else 0) = 0) := by
  intro n x a
  constructor
  · rintro ⟨b,c,supp,eq⟩ j hj
    have ⟨hb,hc⟩ := supp j hj
    simpa only [hb,hc,add_zero] using eq j
  · intro ok
    refine ⟨fun j => -(∑ i, if i < j then a i else 0),fun j => -(∑ i, if j < i then a i else 0),?_,?_⟩
    · intro j hj
      simp only [(ok j hj).1,(ok j hj).2,neg_zero,and_self]
    · intro j
      exact ⟨add_neg_cancel _,add_neg_cancel _⟩
