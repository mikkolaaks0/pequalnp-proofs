import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Push

theorem OG.S7ca62e8f057357f3f905e8aa27665fb8 : ∀ {K : Type} [Field K] [CharZero K] (n : ℕ),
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
