import PEqualNP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace PEqualNP.Outside.L_gct_166

open MvPolynomial

private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ

private noncomputable def constantLinear (d : ℕ) : Poly d →ₗ[ℂ] ℂ where
  toFun := constantCoeff
  map_add' := map_add constantCoeff
  map_smul' := by
    intro a p
    simpa using constantCoeff_smul a p

private lemma span_in_ideal {d : ℕ} (T : Set (Poly d)) :
    Submodule.span ℂ T ≤ (Ideal.span T).restrictScalars ℂ := by
  exact Submodule.span_le.2 (fun p hp => Ideal.subset_span hp)

end PEqualNP.Outside.L_gct_166

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_gct_166 :
    ∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  classical
  intro d q g positive good sum_eq
  let A := Submodule.span ℂ (Set.range g)
  let T := Set.range (fun j => g j - 1)
  let B := Submodule.span ℂ T
  letI : FiniteDimensional ℂ A := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  letI : FiniteDimensional ℂ B := FiniteDimensional.span_of_finite ℂ (Set.finite_range (fun j => g j - 1))
  have one_inside : (1 : MvPolynomial (Fin d) ℂ) ∈ A := by
    have total : (∑ j, g j) ∈ A := by
      apply A.sum_mem
      intro j _
      exact Submodule.subset_span (Set.mem_range_self j)
    have nonzero : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have scaled := A.smul_mem (q : ℂ)⁻¹ total
    rw [sum_eq, MvPolynomial.C_eq_smul_one, smul_smul, inv_mul_cancel₀ nonzero, one_smul] at scaled
    exact scaled
  have contained : B ≤ A := by
    apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    exact A.sub_mem (Submodule.subset_span (Set.mem_range_self j)) one_inside
  have kernel_bound : B ≤ LinearMap.ker (PEqualNP.Outside.L_gct_166.constantLinear d) := by
    apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.constantCoeff (g j - 1) = 0
    simp [good j]
  have proper : B < A := by
    refine lt_of_le_of_ne contained ?_
    intro eq
    have bad : (1 : MvPolynomial (Fin d) ℂ) ∈ LinearMap.ker (PEqualNP.Outside.L_gct_166.constantLinear d) :=
      kernel_bound (eq.symm ▸ one_inside)
    change MvPolynomial.constantCoeff (1 : MvPolynomial (Fin d) ℂ) = 0 at bad
    simp at bad
  let b := Module.finBasis ℂ B
  let w : Fin (Module.finrank ℂ B) → MvPolynomial (Fin d) ℂ := fun i => (b i : B)
  let s := Finset.univ.image w
  have injective : Function.Injective w := by
    intro i j eq
    exact b.injective (Subtype.ext eq)
  have size_s : s.card = Module.finrank ℂ B := by
    change (Finset.univ.image w).card = _
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin]
  have space : Submodule.span ℂ (s : Set (MvPolynomial (Fin d) ℂ)) = B := by
    apply le_antisymm
    · apply Submodule.span_le.2
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image w from hx)
      exact (b i).property
    · intro x hx
      let y : B := ⟨x, hx⟩
      have expansion : (∑ i, b.repr y i • w i) = x := by
        simpa only [map_sum, map_smul, Submodule.subtype_apply, w, y] using congrArg (B.subtype : B →ₗ[ℂ] MvPolynomial (Fin d) ℂ) (b.sum_repr y)
      rw [← expansion]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      exact Submodule.subset_span (Finset.mem_image_of_mem w (Finset.mem_univ i))
  refine ⟨s, ?_, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_le.2
      intro x hx
      have mem : x ∈ B := space ▸ Submodule.subset_span hx
      exact PEqualNP.Outside.L_gct_166.span_in_ideal T mem
    · apply Ideal.span_le.2
      intro x hx
      have mem : x ∈ Submodule.span ℂ (s : Set (MvPolynomial (Fin d) ℂ)) := space.symm ▸ Submodule.subset_span hx
      exact PEqualNP.Outside.L_gct_166.span_in_ideal _ mem
  · rw [size_s]
    exact Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt proper)
