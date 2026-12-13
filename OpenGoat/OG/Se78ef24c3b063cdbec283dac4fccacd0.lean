import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem OG.Se78ef24c3b063cdbec283dac4fccacd0 : ∀ (n : ℕ) (J : Type) [Fintype J] (X Y : J → Fin n → ℚ), let M := fun i j => ∑ a, X a i * Y a j; (∀ i j, M i j ≠ 0 ↔ i = j) → n ≤ Fintype.card J := by
  intro n J inst X Y M diag
  let L : (Fin n → ℚ) →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun u a => ∑ i, u i * X a i
      map_add' := by intro u v; funext j; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro r u; funext j; simp [Finset.mul_sum,mul_assoc] }
  have ker (u : Fin n → ℚ) (hu : L u = 0) : u = 0 := by
    funext j
    have eq : (∑ i, u i * M i j) = 0 := by
      unfold M
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      simp_rw [← mul_assoc,← Finset.sum_mul]
      change L u a * Y a j = 0
      rw [hu]
      simp
    rw [Finset.sum_eq_single j] at eq
    · exact (mul_eq_zero.mp eq).resolve_right ((diag j j).mpr rfl)
    · intro i _ ne
      have hz : M i j = 0 := by
        by_contra hn
        exact ne ((diag i j).mp hn)
      rw [hz,mul_zero]
    · simp
  have inj : Function.Injective L := fun x y e => sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))
  simpa [Module.finrank_pi,Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj
