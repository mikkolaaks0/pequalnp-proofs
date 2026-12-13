import Mathlib.Data.List.Basic

theorem OG.S49a3f5369c6bf6282555ef959725d1b9 : ∀ (k r : ℕ) (x y : List Bool), List.replicate k true ++ false :: x = List.replicate r true ++ false :: y → k = r ∧ x = y := by
  intro k r x y
  induction k generalizing r with
  | zero =>
    cases r <;> simp [List.replicate_succ]
  | succ k ih =>
    cases r with
    | zero => simp [List.replicate_succ]
    | succ r =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and, Nat.succ.injEq]
      exact ih r
