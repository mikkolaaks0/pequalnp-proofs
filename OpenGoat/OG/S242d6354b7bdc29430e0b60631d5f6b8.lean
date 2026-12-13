import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

open Polynomial in

theorem OG.S242d6354b7bdc29430e0b60631d5f6b8 : ∀ {K : Type} [Field K] [CharZero K] (m n : ℕ), m < n →
let D := fun A : Fin m → Fin m → K => ∑ τ : Equiv.Perm (Fin m), (-1 : K) ^ (Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ τ e.2 < τ e.1).card * ∏ i, A i (τ i)
∀ (A B : Fin m → Fin m → K), (∀ t : K, D (fun i j => t * A i j + B i j) = t ^ n) → False := by
  intro K inst ch m n mn D A B all
  letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  let sign (τ : Equiv.Perm (Fin m)) := (-1 : K) ^
    (Finset.univ.filter fun e : Fin m × Fin m =>
      e.1 < e.2 ∧ τ e.2 < τ e.1).card
  let entry (i j : Fin m) : K[X] := X * C (A i j) + C (B i j)
  let p : K[X] := ∑ τ : Equiv.Perm (Fin m), C (sign τ) * ∏ i, entry i (τ i)
  have eq : p = X^n := by
    apply Polynomial.funext
    intro t
    simp only [p, entry, eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C,
      eval_pow]
    exact all t
  have cap : p.natDegree ≤ m := by
    unfold p
    apply natDegree_sum_le_of_forall_le
    intro τ _
    apply le_trans (natDegree_C_mul_le _ _)
    apply le_trans (natDegree_prod_le _ _)
    calc
      _ ≤ ∑ _i : Fin m, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold entry
        apply le_trans (natDegree_add_le _ _)
        apply max_le
        · exact le_trans (natDegree_mul_le) (by simp)
        · simp
      _ = m := by simp
  rw [eq, natDegree_X_pow] at cap
  exact Nat.not_le_of_lt mn cap
