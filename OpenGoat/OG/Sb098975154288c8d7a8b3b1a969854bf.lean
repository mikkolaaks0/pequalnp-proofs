import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

theorem OG.Sb098975154288c8d7a8b3b1a969854bf : ∀ (n m : ℕ) (p : Fin n → ℚ) (w a : Fin m → ℚ) (b : Fin n → Fin m → ℚ) (t : ℚ), (∀ i, 0 ≤ p i) → (∀ i, 1 ≤ ∑ j, b i j * w j) → (∑ i, p i) ≤ (∑ i, p i * ∑ j, b i j * w j) := by
  intro n m p w _ b _ hp cover
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (cover i) (hp i)
