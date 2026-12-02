import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_gct_147

open Polynomial

private noncomputable def u : Polynomial ℤ :=
  -C 57 + C 912 * X ^ 5 - C 969 * X ^ 6 + C 969 * X ^ 16 - C 912 * X ^ 17 + C 57 * X ^ 22

private noncomputable def v : Polynomial ℤ :=
  C 272 * X - C 374 * X ^ 2 + C 646 * X ^ 10 - C 646 * X ^ 12 + C 374 * X ^ 20 - C 272 * X ^ 21

private noncomputable def q₁ : Polynomial ℤ :=
  57 * (1 + X ^ 17) + 557 * (X + X ^ 16) + 1841 * (X ^ 2 + X ^ 15) +
  4205 * (X ^ 3 + X ^ 14) + 7900 * (X ^ 4 + X ^ 13) + 12220 * (X ^ 5 + X ^ 12) +
  16471 * (X ^ 6 + X ^ 11) + 19971 * (X ^ 7 + X ^ 10) + 22050 * (X ^ 8 + X ^ 9)

private noncomputable def q₂ : Polynomial ℤ :=
  57 * (1 + X ^ 11) + 355 * (X + X ^ 10) + 1144 * (X ^ 2 + X ^ 9) +
  2464 * (X ^ 3 + X ^ 8) + 3949 * (X ^ 4 + X ^ 7) + 4951 * (X ^ 5 + X ^ 6)

set_option maxHeartbeats 0 in
private lemma minus_factor : u - v = (X - 1) ^ 5 * q₁ := by
  simp only [u, v, q₁, C_ofNat]
  ring

set_option maxHeartbeats 0 in
private lemma plus_factor : u + v = (X - 1) ^ 11 * q₂ := by
  simp only [u, v, q₂, C_ofNat]
  ring

private lemma difference_factor : u ^ 2 - v ^ 2 = (X - 1) ^ 16 * (q₁ * q₂) := by
  calc
    u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
    _ = (X - 1) ^ 16 * (q₁ * q₂) := by rw [minus_factor, plus_factor]; ring

private lemma exact_exponent : (X - 1 : Polynomial ℤ) ^ 16 ∣ u ^ 2 - v ^ 2 ∧
    ¬ (X - 1 : Polynomial ℤ) ^ 17 ∣ u ^ 2 - v ^ 2 := by
  refine ⟨⟨q₁ * q₂, difference_factor⟩, ?_⟩
  rintro ⟨other, fact⟩
  have nz : (X - 1 : Polynomial ℤ) ≠ 0 := by
    simpa only [C_1] using (X_sub_C_ne_zero (1 : ℤ))
  have product_eq : (X - 1) ^ 16 * (q₁ * q₂) = (X - 1) ^ 16 * ((X - 1) * other) := by
    calc
      _ = u ^ 2 - v ^ 2 := difference_factor.symm
      _ = (X - 1) ^ 17 * other := fact
      _ = _ := by ring
  have quotient_eq := mul_left_cancel₀ (pow_ne_zero 16 nz) product_eq
  have vanishes : (q₁ * q₂).eval 1 = 0 := by
    rw [quotient_eq]
    simp
  norm_num [q₁, q₂] at vanishes

end PEqualNP.Outside.L_gct_147

theorem PEqualNP.Outside.L_gct_147 :
    (Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 :=
  PEqualNP.Outside.L_gct_147.exact_exponent
