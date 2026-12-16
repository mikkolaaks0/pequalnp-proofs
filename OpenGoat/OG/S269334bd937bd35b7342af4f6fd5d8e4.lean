import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

theorem OG.S269334bd937bd35b7342af4f6fd5d8e4 : ∀ (n m : ℕ) (p : Fin n → ℚ) (w a : Fin m → ℚ) (b : Fin n → Fin m → ℚ) (t : ℚ), (∑ i, p i * ∑ j, b i j * w j) = (∑ j, w j * ∑ i, p i * b i j) := by
  intro n m p w a b t
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, mul_comm _ (w j)]
