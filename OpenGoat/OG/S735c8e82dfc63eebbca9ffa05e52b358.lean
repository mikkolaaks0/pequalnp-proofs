import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Push

private theorem permanentScalar : ∀ {K : Type} [Field K] [CharZero K] (n : ℕ),
let P := fun X : Fin n → Fin n → K => ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)
∀ t : K, P (fun i j => if i = j then t else 0) = t ^ n := by
  intro K inst ch n P t
  unfold P
  rw [Finset.sum_eq_single (Equiv.refl (Fin n))]
  · simp
  · intro σ _ ne
    have moved : ∃ i, i ≠ σ i := by
      by_contra! fixed
      exact ne (Equiv.ext fun i => (fixed i).symm)
    obtain ⟨i, hi⟩ := moved
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · simp

theorem OG.S735c8e82dfc63eebbca9ffa05e52b358 : ∀ {K : Type} [Field K] [CharZero K] (m n : ℕ), m < n →
let D := fun A : Fin m → Fin m → K => ∑ τ : Equiv.Perm (Fin m), (-1 : K) ^ (Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ τ e.2 < τ e.1).card * ∏ i, A i (τ i)
let P := fun X : Fin n → Fin n → K => ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)
∀ (T : (Fin n → Fin n → K) → Fin m → Fin m → K) (B : Fin m → Fin m → K), (∀ a X i j, T (fun r c => a * X r c) i j = a * T X i j) → (∀ X, D (fun i j => T X i j + B i j) = P X) → ∃ A : Fin m → Fin m → K, (∀ t : K, D (fun i j => t * A i j + B i j) = t ^ n) := by
  intro K inst ch m n _ D P T B hom repr
  let I : Fin n → Fin n → K := fun i j => if i = j then 1 else 0
  refine ⟨T I, fun t => ?_⟩
  have shape : (fun r c => t * I r c) = (fun r c => if r = c then t else 0) := by
    funext r c
    simp [I, mul_ite]
  calc
    _ = D (fun i j => T (fun r c => t * I r c) i j + B i j) := by
      simp only [hom t I]
    _ = P (fun r c => t * I r c) := repr _
    _ = t^n := by
      rw [shape]
      exact permanentScalar n t
