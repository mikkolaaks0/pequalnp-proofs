import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

theorem OG.Sb6e6bbcb8e4000aaacfe4a28dddae059 : ∀ (n m : ℕ) (p : Fin n → ℚ) (w a : Fin m → ℚ) (b : Fin n → Fin m → ℚ) (t : ℚ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ w j) → (∀ i, 1 ≤ ∑ j, b i j * w j) → (∀ j, (∑ i, p i * b i j) ≤ a j + t) → 0 ≤ t → (∑ j, w j) ≤ 12 → 572 + 12*t ≤ ∑ i, p i → (∑ j, w j * a j) = 572 → ∀ j, w j ≠ 0 → (∑ i, p i * b i j) = a j + t := by
  intro n m p w a b t hp hw cover bound ht count lower cost j hj
  by_contra ne
  have pos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hj)
  have slack := lt_of_le_of_ne (bound j) ne
  apply (lt_irrefl (572 + 12*t : ℚ))
  calc
    572 + 12*t ≤ ∑ i, p i := lower
    _ ≤ ∑ i, p i * ∑ k, b i k * w k := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (cover i) (hp i)
    _ = ∑ k, w k * ∑ i, p i * b i k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, mul_comm _ (w k)]
    _ < ∑ k, w k * (a k + t) := by
      apply Finset.sum_lt_sum
      · intro k _
        exact mul_le_mul_of_nonneg_left (bound k) (hw k)
      · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left slack pos⟩
    _ = 572 + (∑ k, w k) * t := by
      simp only [mul_add, Finset.sum_add_distrib, cost, Finset.sum_mul]
    _ ≤ 572 + 12*t := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right count ht)
