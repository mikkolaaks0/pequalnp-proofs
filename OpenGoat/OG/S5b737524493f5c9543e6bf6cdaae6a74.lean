import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

theorem OG.S5b737524493f5c9543e6bf6cdaae6a74 : ∀ (d : ℕ) (X Y U V W T : (Fin d → Fin d → ℚ)), (∀ a b, (∑ i, U a i * X i b) = if a = b then 1 else 0) → (∀ a b, (∑ i, V a i * Y i b) = if a = b then 1 else 0) → (∀ i j, T i j = ∑ a, ∑ b, X i a * W a b * Y j b) → ∀ a b, W a b = ∑ i, ∑ j, U a i * T i j * V b j := by
  intro d X Y U V W T left right table a b
  have undo (i) : (∑ j, T i j * V b j) = ∑ u, X i u * W u b := by
    simp_rw [table,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    have entry (v) : (∑ j, X i u * W u v * Y j v * V b j) =
        X i u * W u v * (if b = v then 1 else 0) := by
      rw [← right b v,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [entry]
    simp [mul_ite]
  have line (i) : (∑ j, U a i * T i j * V b j) = ∑ u, U a i * X i u * W u b := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum, undo, Finset.mul_sum]
  simp_rw [line]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,left]
  simp [ite_mul]
