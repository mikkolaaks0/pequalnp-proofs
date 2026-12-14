import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

theorem OG.Se0e1490da1ea7cef2e42a631e10f811b : ∀ (n : ℕ) (E : List (Fin n × Fin n)) (P : Fin n → ℝ × ℝ) (v : ℝ × ℝ) (c s lam : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ lam → (E.map (fun e => Real.sqrt (((lam * (c * (P e.1).1 - s * (P e.1).2) + v.1) - (lam * (c * (P e.2).1 - s * (P e.2).2) + v.1)) ^ 2 + ((lam * (s * (P e.1).1 + c * (P e.1).2) + v.2) - (lam * (s * (P e.2).1 + c * (P e.2).2) + v.2)) ^ 2))).sum = lam * (E.map (fun e => Real.sqrt (((P e.1).1 - (P e.2).1) ^ 2 + ((P e.1).2 - (P e.2).2) ^ 2))).sum := by
  intro n E P v c s lam unit hlam
  induction E with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have aux (a b x y : ℝ) :
        (lam * (c*a - s*b) + v.1 - (lam * (c*x - s*y) + v.1))^2 +
        (lam * (s*a + c*b) + v.2 - (lam * (s*x + c*y) + v.2))^2 =
        lam^2 * ((a-x)^2 + (b-y)^2) := by
      calc
        _ = lam^2 * (c^2+s^2) * ((a-x)^2 + (b-y)^2) := by ring
        _ = _ := by rw [unit, mul_one]
    rw [aux, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam, mul_add]
