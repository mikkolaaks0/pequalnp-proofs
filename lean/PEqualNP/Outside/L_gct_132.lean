import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem PEqualNP.Outside.L_gct_132 :
    (∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) ∣ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ∧ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ≠ 0 := by
  constructor
  · refine ⟨180 + 99 * Polynomial.X - Polynomial.X ^ 2, ?_⟩
    norm_num [Finset.prod_range_succ, Polynomial.C_ofNat, Polynomial.C_1] <;> ring
  · intro zero
    have eval_zero := congrArg (Polynomial.eval (0 : ℤ)) zero
    norm_num at eval_zero
