import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

theorem OG.S34c9107824d99efcb6ff3c35f5650afe : ∀ (n M : ℕ) (p : Fin n → ℚ) (X : Fin n → ℕ), (∀ i : Fin n, X i ≤ M) → Finset.univ.sum (fun i : Fin n ↦ p i * (X i : ℚ)) = (Finset.range M).sum (fun k ↦ (Finset.univ.filter (fun i : Fin n ↦ k + 1 ≤ X i)).sum p) := by
  intro n M p X limit
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  have levels : (Finset.range M).filter (fun k => k + 1 ≤ X i) = Finset.range (X i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have := limit i
    omega
  rw [levels, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
