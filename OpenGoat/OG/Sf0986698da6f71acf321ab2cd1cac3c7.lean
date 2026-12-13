import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.Sf0986698da6f71acf321ab2cd1cac3c7 : ∀ (x u : Fin 25 → Fin 30 → ℕ) (a : Fin 25 → ℕ) (b : Fin 30 → ℕ), (∀ i j, x i j ≤ u i j) → (∑ i, ∑ j, x i j * (x i j + 1)) ≤ (∑ i, a i * ∑ j, x i j) + (∑ j, b j * ∑ i, x i j) + ∑ i, ∑ j, u i j * (u i j + 1 - (a i + b j)) := by
  intro x u a b cap
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => b j * x i j),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have bound := cap i j
  have stretch : x i j + 1 ≤ (a i + b j) + (u i j + 1 - (a i + b j)) := by omega
  have h := Nat.mul_le_mul_left (x i j) stretch
  rw [Nat.mul_add (x i j) (a i + b j),Nat.mul_comm (x i j) (a i + b j),Nat.add_mul] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)
