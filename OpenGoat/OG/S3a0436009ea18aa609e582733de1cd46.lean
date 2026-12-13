import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem OG.S3a0436009ea18aa609e582733de1cd46 : ∀ (n m : ℕ) (L : Fin n → Fin 4 → Fin 4 → ℚ) (R : Fin m → Fin 4 → Fin 4 → ℚ) (a b : ℚ), (∀ p i j t, L p i j = L p t j) → (∀ q i j t, R q i j = R q i t) → ∃ u v : Fin 4 → ℚ, ∀ i j, (∑ p, ∑ q, L p i j * a * R q i j) - (∑ p, ∑ q, L p i j * b * R q i j) = u i * v j := by
  intro n m L R a b lc rc
  refine ⟨fun i => ∑ q, R q i 0, fun j => ∑ p, L p 0 j * (a-b), ?_⟩
  intro i j
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [lc p i j 0,rc q i j 0]
  ring
