import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Push

theorem OG.Sb7f9d6be67438619f75f867d8847490a : ∀ (F : Type) [Field F] (h : F), h + h = 1 → (∑ x : Fin 2 → Bool, (if x = (fun _ => true) then (1 : F) else 0) * ∏ i : Fin 2, (if x i = true then h else 1 - h)) = h ^ 2 := by
  intro F inst h _
  rw [Finset.sum_eq_single (fun _ : Fin 2 => true)]
  · simp
  · intro x _ hx
    simp [hx]
  · simp
