import Mathlib.Data.Fintype.Card

theorem OG.S515dfbd50662911f5d95c68d4fbf864c : ∀ (m n e : ℕ) (tag : Fin m → Fin (2 ^ n)), (∀ j k : Fin m, tag j = tag k → j.val ≤ k.val + 2 * e) → ∀ j k, tag j = tag k → j.val % (2 * e + 1) = k.val % (2 * e + 1) → j = k := by
  intro m n e tag close j k eq er
  let d := 2 * e + 1
  change j.val % d = k.val % d at er
  have left := close j k eq
  have right := close k j eq.symm
  have ej := Nat.mod_add_div j.val d
  have ek := Nat.mod_add_div k.val d
  have step : ∀ a b : ℕ, a < b → d * a + d ≤ d * b := by
    intro a b hab
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left d hab
  apply Fin.ext
  have ed : d = 2 * e + 1 := rfl
  rcases lt_trichotomy (j.val / d) (k.val / d) with lt | he | gt
  · have hlt := step _ _ lt
    omega
  · rw [he] at ej
    omega
  · have hgt := step _ _ gt
    omega
