import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem OG.S95e75a3caa79694b904bcf1aa60bbdd3 : ∀ (n : ℕ) (D : Finset (Fin n)) (F : (Fin n → Bool) → (Fin n → Bool) → ℕ), (∑ X : (Fin n → Bool), ∑ Y : (Fin n → Bool), F (fun i => if i ∈ D then Y i else X i) (fun i => if i ∈ D then X i else Y i)) = ∑ X, ∑ Y, F X Y := by
  intro n D F
  let B := Fin n → Bool
  let swap : B × B → B × B := fun p =>
    (fun i => if i ∈ D then p.2 i else p.1 i,
     fun i => if i ∈ D then p.1 i else p.2 i)
  have invol : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ D <;> simp [swap, hi]
  let e : B × B ≃ B × B := ⟨swap, swap, invol, invol⟩
  have changeVars := Equiv.sum_comp e (fun p : B × B => F p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at changeVars
  exact changeVars
