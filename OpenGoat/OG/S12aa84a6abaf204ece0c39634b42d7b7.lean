import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

private theorem sliceSwap : ∀ (n : ℕ) (D : Finset (Fin n)) (F : (Fin n → Bool) → (Fin n → Bool) → ℕ), (∑ X : (Fin n → Bool), ∑ Y : (Fin n → Bool), F (fun i => if i ∈ D then Y i else X i) (fun i => if i ∈ D then X i else Y i)) = ∑ X, ∑ Y, F X Y := by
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

theorem OG.S12aa84a6abaf204ece0c39634b42d7b7 : ∀ (n : ℕ) (D : Finset (Fin n)) (W : (Fin n → Bool) → ℕ) (F : (Fin n → Bool) → ℕ), (∀ X Y : (Fin n → Bool), W (fun i => if i ∈ D then Y i else X i) = W X) → (∑ X : (Fin n → Bool), ∑ Y : (Fin n → Bool), W X * F (fun i => if i ∈ D then Y i else X i)) = 2^n * ∑ X, W X * F X := by
  intro n D W F stable
  have swap := sliceSwap n D (fun X _ => W X * F X)
  calc
    _ = ∑ X : Fin n → Bool, ∑ Y : Fin n → Bool,
          W (fun i => if i ∈ D then Y i else X i) *
          F (fun i => if i ∈ D then Y i else X i) := by
      exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by
        rw [stable X Y]
    _ = ∑ X : Fin n → Bool, ∑ _Y : Fin n → Bool, W X * F X := swap
    _ = _ := by
      rw [Finset.sum_comm]
      simp
