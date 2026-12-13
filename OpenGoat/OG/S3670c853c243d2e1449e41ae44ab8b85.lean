import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

theorem OG.S3670c853c243d2e1449e41ae44ab8b85 : ∀ (m k : ℕ) (U : Fin k → Fin m → Fin m → ℚ) (w : Fin k → ℚ) (V : Fin k → (Fin m → Fin m → ℚ) → ℚ → ℚ) (Q : (Fin m → Fin m → ℚ) → ℚ → ℚ), (∀ (B : Fin m → Fin m → ℚ) (s : ℚ), (∑ h, ((∑ i, ∑ j, U h i j * B i j)+w h*s) * V h B s) ≤ Q B s) → (∀ (B : Fin m → Fin m → ℚ) (s : ℚ), ((∃ i j, B i j ≠ 0) ∨ s ≠ 0) → Q B s < 0) → m^2+1 ≤ k := by
  intro m k U w V Q lower negative
  let L : ((Fin m → Fin m → ℚ) × ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun z h => (∑ i, ∑ j, U h i j * z.1 i j) + w h * z.2
      map_add' := by
        intro a b
        funext h
        simp [mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro t a
        funext h
        simp [mul_add, Finset.mul_sum, mul_left_comm] }
  have ker (z : (Fin m → Fin m → ℚ) × ℚ) (hz : L z = 0) : z = 0 := by
    obtain ⟨B,s⟩ := z
    have nonneg := lower B s
    change (∑ h, L (B,s) h * V h B s) ≤ Q B s at nonneg
    rw [hz] at nonneg
    simp at nonneg
    have forced : ¬ ((∃ i j, B i j ≠ 0) ∨ s ≠ 0) :=
      fun h => (negative B s h).not_ge nonneg
    push Not at forced
    exact Prod.ext (funext fun i => funext (forced.1 i)) forced.2
  have inj : Function.Injective L := by
    intro a b e
    exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub, e, sub_self]))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype, pow_two]
    using dim
