import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem OG.S35d73b544fc93b9705af8a76a388a526 : ∀ f g h : Fin 4 → ℚ, ∃ a b c d : ℚ, (|a| + |b| + |c| + |d|) ≠ 0 ∧ ∀ t : Fin 4 → ℚ, t = f ∨ t = g ∨ t = h → t 0*a + t 1*b + t 2*c + t 3*d = 0 := by
  intro f g h
  let row : Fin 3 → Fin 4 → ℚ := fun i => if i = 0 then f else if i = 1 then g else h
  let L : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun x i => row i 0*x 0 + row i 1*x 1 + row i 2*x 2 + row i 3*x 3
      map_add' := by intro x y; funext i; simp; ring
      map_smul' := by intro a x; funext i; simp; ring }
  have nd : ¬ Function.Injective L := by
    intro inj
    have d := LinearMap.finrank_le_finrank_of_injective inj
    simp [Module.finrank_pi,Module.finrank_pi_fintype] at d
  unfold Function.Injective at nd
  push Not at nd
  obtain ⟨x,y,eq,ne⟩ := nd
  let z := x-y
  have hz : L z = 0 := by unfold z; rw [map_sub,eq,sub_self]
  refine ⟨z 0,z 1,z 2,z 3,?_,?_⟩
  · intro hn
    have zero : z = 0 := by
      have n0 := abs_nonneg (z 0)
      have n1 := abs_nonneg (z 1)
      have n2 := abs_nonneg (z 2)
      have n3 := abs_nonneg (z 3)
      funext i
      change z i = 0
      apply abs_eq_zero.mp
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> linarith
    exact ne (sub_eq_zero.mp zero)
  · rintro t (rfl|rfl|rfl)
    · exact congrFun hz 0
    · exact congrFun hz 1
    · exact congrFun hz 2
