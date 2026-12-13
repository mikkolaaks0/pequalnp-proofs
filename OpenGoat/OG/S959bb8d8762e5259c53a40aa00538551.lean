import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators

/- The task proposal by 0xshuzo suggests orthogonal projection.
   In coordinates, a common subspace can be used even when the certificate depends
   on the coordinate. Its projection has nonnegative diagonal of
   total mass equal to the dimension. -/
namespace ChargeBound

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma leverage {n : ℕ} (U : Submodule ℝ (E n)) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = (Module.finrank ℝ U : ℝ) ∧
      ∀ z ∈ U, ∀ i, (z i)^2 ≤ (∑ j, (z j)^2) * p i := by
  let B := stdOrthonormalBasis ℝ U
  let p := fun i : Fin n => ∑ j, ((B j).val i)^2
  refine ⟨p, fun i => sum_nonneg fun j _ => sq_nonneg _, ?_, ?_⟩
  · have one (j : Fin (Module.finrank ℝ U)) : ∑ i, ((B j).val i)^2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe, B.orthonormal.norm_eq_one]
      norm_num
    unfold p
    rw [sum_comm]
    simp [one]
  · intro z hz i
    let x : U := ⟨z,hz⟩
    let f : U →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp U.subtype
    have eq : ∑ j, B.repr x j * (B j).val i = z i := by
      have h := congrArg f (B.sum_repr x)
      rw [map_sum] at h
      simp only [map_smul,smul_eq_mul] at h
      exact h
    have hn : (∑ j, (B.repr x j)^2) = ∑ j, (z j)^2 := by
      rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
        B.repr.norm_map, ← Submodule.norm_coe]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => B.repr x j)
      (fun j => (B j).val i)
    rw [eq,hn] at cs
    exact cs

end ChargeBound

open ChargeBound in
theorem OG.S959bb8d8762e5259c53a40aa00538551 : ∀ (n r : ℕ) (V : Fin r → Fin n → ℤ) (b : Fin n → ℤ) (g : ℤ), 0 ≤ g →
  (∀ i : Fin n, 0 < b i →
    ∃ c : Fin r → ℤ,
      let z := fun j : Fin n => ∑ k, c k * V k j
      0 < (∑ j, (z j)^2) ∧ b i * (∑ j, (z j)^2) ≤ g * (z i)^2) →
  (∑ i, b i) ≤ g * (r : ℤ) := by
  classical
  intro n r V b g hg h
  let v : Fin r → E n := fun k => WithLp.toLp 2 (fun i => (V k i : ℝ))
  let U := Submodule.span ℝ (Set.range v)
  have dim : Module.finrank ℝ U ≤ r := by
    refine (finrank_span_le_card (R := ℝ) (Set.range v)).trans ?_
    simpa using (Finset.card_image_le (s := (univ : Finset (Fin r))) (f := v))
  obtain ⟨p,hp,total,control⟩ := leverage U
  have gp : 0 ≤ (g : ℝ) := by exact_mod_cast hg
  have bound (i : Fin n) : (b i : ℝ) ≤ g * p i := by
    by_cases hi : 0 < b i
    · obtain ⟨c,hc⟩ := h i hi
      let z := fun j => ∑ k, c k * V k j
      change 0 < (∑ j, (z j)^2) ∧ b i * (∑ j, (z j)^2) ≤ g * (z i)^2 at hc
      let x : E n := ∑ k, (c k : ℝ) • v k
      have hx : x ∈ U := U.sum_mem fun k _ => U.smul_mem _
        (Submodule.subset_span (Set.mem_range_self k))
      have coord (j : Fin n) : x j = (z j : ℝ) := by
        change (EuclideanSpace.projₗ (𝕜 := ℝ) j) x = _
        unfold x z
        rw [map_sum]
        push_cast
        exact sum_congr rfl fun k _ => by rw [map_smul]; rfl
      have hn : 0 < ∑ j, (x j)^2 := by
        simp_rw [coord]
        exact_mod_cast hc.1
      have hq : (b i : ℝ) * (∑ j, (x j)^2) ≤ g * (x i)^2 := by
        simp_rw [coord]
        exact_mod_cast hc.2
      apply le_of_mul_le_mul_right _ hn
      calc
        _ ≤ _ := hq
        _ ≤ (g : ℝ) * ((∑ j, (x j)^2) * p i) :=
          mul_le_mul_of_nonneg_left (control x hx i) gp
        _ = _ := by ring
    · have hbi : (b i : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hi)
      exact hbi.trans (mul_nonneg gp (hp i))
  have final : (∑ i, (b i : ℝ)) ≤ g * (r : ℝ) := by
    calc
      _ ≤ ∑ i, (g : ℝ) * p i := sum_le_sum fun i _ => bound i
      _ = (g : ℝ) * (Module.finrank ℝ U : ℝ) := by rw [← mul_sum,total]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast dim) gp
  exact_mod_cast final
