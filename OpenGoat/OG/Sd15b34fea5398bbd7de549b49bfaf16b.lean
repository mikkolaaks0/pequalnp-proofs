import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

theorem OG.Sd15b34fea5398bbd7de549b49bfaf16b : ∀ (n s t : ℕ) (p : Fin n → Fin s) (q : Fin n → Fin t) (f : Fin n → Fin t → ℤ) (g : Fin n → Fin s → ℤ), ∃ X Y : Fin s × Fin t → Fin n → ℤ, (∀ a i, X a i ≠ 0 → p i = a.1) ∧ (∀ a j, Y a j ≠ 0 → q j = a.2) ∧ ∀ i j, f i (q j) * g j (p i) = ∑ a, X a i * Y a j := by
  intro n s t p q f g
  let X := fun (a : Fin s × Fin t) i => if p i = a.1 then f i a.2 else 0
  let Y := fun (a : Fin s × Fin t) j => if q j = a.2 then g j a.1 else 0
  refine ⟨X,Y,?_,?_,?_⟩
  · intro a i h
    by_contra hn
    simp [X, hn] at h
  · intro a j h
    by_contra hn
    simp [Y, hn] at h
  · intro i j
    rw [Finset.sum_eq_single (p i,q j)]
    · simp [X,Y]
    · intro a _ ne
      by_cases eq : p i = a.1
      · have diff : q j ≠ a.2 := fun h => ne (Prod.ext eq.symm h.symm)
        simp [Y,diff]
      · simp [X,eq]
    · simp
