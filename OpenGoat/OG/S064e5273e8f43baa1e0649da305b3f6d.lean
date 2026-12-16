import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

theorem OG.S064e5273e8f43baa1e0649da305b3f6d : ∀ (n m : ℕ) (p : Fin n → ℚ) (w a : Fin m → ℚ) (b : Fin n → Fin m → ℚ) (t : ℚ), (∀ j, 0 ≤ w j) → (∀ j, (∑ i, p i * b i j) ≤ a j + t) → (∑ j, w j * ∑ i, p i * b i j) ≤ (∑ j, w j * (a j + t)) := by
  intro n m p w a b t hw cap
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (cap j) (hw j)
