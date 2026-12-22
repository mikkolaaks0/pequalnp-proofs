import Mathlib.Data.Nat.Basic

theorem OG.S865c5f9e13d60f2a6cedce659a82d2f6 : ¬ (∀ (n p e : ℕ) (U d J : ℕ → ℕ), (∀ i, i+1 ≤ n → J (i+1) + (U i+p-e) + (U (i+1)+p-d i) = J i + (U (i+1)+p-e) + (U (i+1)-d i)) → ∀ i j, i ≤ j → j ≤ n → J i ≤ J j + (j-i)*p) := by
  intro h
  -- With no monotonicity hypothesis the completion time can fall from 4 to 1.
  let U : ℕ → ℕ := fun i => if i = 0 then 4 else 1
  let J : ℕ → ℕ := fun i => if i = 0 then 3 else 0
  have bad := h 1 1 0 U (fun _ => 2) J (by
    intro i hi
    have e : i = 0 := by omega
    subst i
    rfl) 0 1 (by decide) (by decide)
  exact (by decide : ¬ (3 ≤ 1)) bad
