import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem OG.Sa145208e9ccf64dc7987ff4e40a48658 : ∀ (n : ℕ) (J : Type) [Fintype J] [DecidableEq J] (X Y : J → Fin n → ℚ), let M := fun i j => ∑ a, X a i * Y a j; (∀ i j, M i j ≠ 0 ↔ i = j) → n = Fintype.card J → ∀ a b, (∑ i, Y a i * X b i / M i i) = if a = b then 1 else 0 := by
  intro n J inst dec X Y M diag size a b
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
  have dim : Module.finrank ℚ (Fin n → ℚ) = Module.finrank ℚ (J → ℚ) := by
    simpa [Module.finrank_pi, Module.finrank_pi_fintype] using size
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨u,hu⟩ := surj (fun j => if a = j then 1 else 0)
  have inverse (i : Fin n) : Y a i = u i * M i i := by
    calc
      Y a i = ∑ c, L u c * Y c i := by rw [hu]; simp [ite_mul]
      _ = ∑ j, u j * M j i := by
        unfold M
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (f := fun j c => u j * (X c j * Y c i))]
        apply Finset.sum_congr rfl
        intro c _
        change (∑ j, u j * X c j) * Y c i = _
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ = u i * M i i := by
        rw [Finset.sum_eq_single i]
        · intro j _ hn
          have z : M j i = 0 := by
            by_contra h
            exact hn ((diag j i).mp h)
          rw [z,mul_zero]
        · simp
  calc
    _ = ∑ i, u i * X b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_iff ((diag i i).mpr rfl),inverse]
      ring
    _ = _ := congrFun hu b
