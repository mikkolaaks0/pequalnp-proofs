import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

theorem OG.S534f7c5b7539b5514f338444985bc8f0 : ∀ (m n : ℕ) (px : Fin m → ℚ) (pr : Fin n → ℚ) (err : Fin m → Fin n → ℚ) (ε a : ℚ), (∀ x : Fin m, 0 ≤ px x) → (∀ r : Fin n, 0 ≤ pr r) → (∀ x : Fin m, ∀ r : Fin n, 0 ≤ err x r) → 0 ≤ a → (∀ x : Fin m, (Finset.univ : Finset (Fin n)).sum (fun r ↦ pr r * err x r) ≤ ε) → a * ((Finset.univ : Finset (Fin n)).filter (fun r ↦ a ≤ (Finset.univ : Finset (Fin m)).sum (fun x ↦ px x * err x r))).sum pr ≤ ((Finset.univ : Finset (Fin m)).sum px) * ε := by
  intro m n px pr err ε a hx hr he _ h
  let w := fun r => ∑ x : Fin m, px x * err x r
  let bad := Finset.univ.filter (fun r : Fin n => a ≤ w r)
  calc
    a * bad.sum pr = ∑ r ∈ bad, a * pr r := Finset.mul_sum _ _ _
    _ ≤ ∑ r ∈ bad, w r * pr r := by
      apply Finset.sum_le_sum
      intro r hmem
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hmem).2 (hr r)
    _ ≤ ∑ r : Fin n, w r * pr r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
      intro r _ _
      exact mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hx x) (he x r)) (hr r)
    _ = ∑ r : Fin n, ∑ x : Fin m, px x * (pr r * err x r) := by
      apply Finset.sum_congr rfl
      intro r _
      unfold w
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : Fin m, ∑ r : Fin n, px x * (pr r * err x r) := Finset.sum_comm
    _ ≤ (Finset.univ.sum px) * ε := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h x) (hx x)
