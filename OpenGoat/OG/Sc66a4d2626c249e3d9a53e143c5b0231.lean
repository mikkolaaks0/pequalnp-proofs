import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem OG.Sc66a4d2626c249e3d9a53e143c5b0231 : ∀ (n : ℕ) (P : (Fin n → Bool) → Bool), 8 * (Finset.univ.filter (fun X => P X = true)).card ≤ 7 * 2^n → 8 * (∑ X, if P X = true then (2 : ℕ) else 1) ≤ 15 * 2^n := by
  intro n P cap
  have split : (∑ X, if P X = true then (2 : ℕ) else 1) =
      2^n + (Finset.univ.filter (fun X => P X = true)).card := by
    calc
      _ = ∑ X, ((1 : ℕ) + if P X = true then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro X _
        cases P X <;> rfl
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
  omega
