import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic

namespace PointThreeMinimum
open Finset
variable {I J : Type} [Fintype I]

/-- Rows clear on all outstanding columns missed by A. -/
def allowed (z : I → J → Bool) (R : Finset J) (A : Finset I) : Finset I :=
  univ.filter (fun i => ∀ j ∈ R, (¬ ∀ a ∈ A, z a j = true) → z i j = true)

/-- The coverage condition is equivalent to membership in an interval
    of subsets. It is not necessary to assume closure. -/
theorem coverage (z : I → J → Bool) (R : Finset J) (U V : Finset I) :
    (∀ j ∈ R, (∀ u ∈ U, z u j = true) ∨ (∀ v ∈ V, z v j = true)) ↔
      U ⊆ allowed z R V := by
  constructor
  · intro h i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj hv
    exact ((h j hj).resolve_right hv) i hi
  · intro h j hj
    by_cases hv : ∀ v ∈ V, z v j = true
    · exact Or.inr hv
    · exact Or.inl (fun u hu => (mem_filter.mp (h hu)).2 j hj hv)

/-- A mandatory subset of U bounds the initial search space for V. -/
theorem restrict_second (z : I → J → Bool) (R : Finset J) (A U V : Finset I)
    (sub : A ⊆ U) (hc : ∀ j ∈ R, (∀ u ∈ U, z u j = true) ∨ (∀ v ∈ V, z v j = true)) :
    V ⊆ allowed z R A := by
  apply (coverage z R V A).mp
  intro j hj
  rcases hc j hj with h | h
  · exact Or.inr (fun a ha => h a (sub ha))
  · exact Or.inl h

/-- Rational arithmetic for the attaining example, and the strict gap. -/
theorem gap :
    5 * ((1 : ℚ)/4 + 1/6 + 1/6) + 1204^2 / 2736400 = 7073087 / 2052300 ∧
    (7073087 : ℚ) / 2052300 - 29561/8580 = 26453/24456575 ∧
    (29561 : ℚ)/8580 < 7073087/2052300 ∧
    (7073087 : ℚ)/2052300 < 125/36 := by
  norm_num

end PointThreeMinimum
