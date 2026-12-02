import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Complex.Basic

namespace PEqualNP.Outside.L_gct_165

open MvPolynomial

private abbrev Polynomials (d : ℕ) := MvPolynomial (Option (Fin d)) ℂ

private noncomputable def sumOfProducts {d q : ℕ} (form : Fin d → Fin 3 × Fin q → ℂ) : Polynomials d :=
  ∑ j, (X none + ∑ k, C (form k (0, j)) * X (some k)) *
    (X none + ∑ k, C (form k (1, j)) * X (some k)) *
    (X none + ∑ k, C (form k (2, j)) * X (some k))

private noncomputable def target (d q : ℕ) : Polynomials d := (q : Polynomials d) * X none ^ 3

private lemma polynomial_identity {d q : ℕ} (form : Fin d → Fin 3 × Fin q → ℂ)
    (scalar : ∀ (ε : ℂ) (u : Fin d → ℂ),
      ∑ j, (ε + ∑ k, u k * form k (0, j)) * (ε + ∑ k, u k * form k (1, j)) *
        (ε + ∑ k, u k * form k (2, j)) = (q : ℂ) * ε ^ 3) :
    sumOfProducts form = target d q := by
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro input
  simpa [sumOfProducts, target, mul_comm] using scalar (input none) (fun k => input (some k))

end PEqualNP.Outside.L_gct_165

theorem PEqualNP.Outside.L_gct_165 :
    ∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3 := by
  intro d q form scalar S ringS algebraS ε u
  let input : Option (Fin d) → S := fun x => x.elim ε u
  have identity := PEqualNP.Outside.L_gct_165.polynomial_identity form scalar
  have values := congrArg (MvPolynomial.aeval input) identity
  simpa [PEqualNP.Outside.L_gct_165.sumOfProducts, PEqualNP.Outside.L_gct_165.target, input, MvPolynomial.aeval_C] using values
