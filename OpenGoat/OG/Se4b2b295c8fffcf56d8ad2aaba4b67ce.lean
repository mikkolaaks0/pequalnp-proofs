import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.Se4b2b295c8fffcf56d8ad2aaba4b67ce : ∀ m : ℕ, (Finset.univ.sum (fun f : Fin m → Bool => (3 : ℕ) ^ (Finset.univ.sum (fun i : Fin m => if f i = true then (1 : ℕ) else 0)))) = 4 ^ m := by
  intro m
  let w (b : Bool) : ℕ := 3 ^ (if b = true then 1 else 0 : ℕ)
  have total : ∑ b : Bool, w b = 4 := by decide +revert
  have expand := Fintype.prod_sum (κ := fun _ : Fin m => Bool) (fun _ b => w b)
  calc
    _ = ∑ f : Fin m → Bool, ∏ i : Fin m, w (f i) := by
      apply Finset.sum_congr rfl
      intro f _
      exact (Finset.prod_pow_eq_pow_sum _ (fun i => if f i = true then 1 else 0) 3).symm
    _ = ∏ _i : Fin m, ∑ b : Bool, w b := expand.symm
    _ = 4 ^ m := by rw [total, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
