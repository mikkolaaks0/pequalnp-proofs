import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option maxHeartbeats 900000

theorem OG.S16e3655fa95b634037338431a658c7ad : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (P Q X U Y W h : V) (G R : M) (D E : V → V → Prop), D P Q → E X Y → (∀ u v, D u v → D (G u) (R v) ∧ u 2 * v 2 ≠ 0) → (∀ u v, E u v → E (G u) (R v) ∧ u 2 * v 2 = 0) → X 2 = 0 → U 2 = 0 → X 0 * U 1 ≠ X 1 * U 0 → U 0 ≠ 0 → (∀ i, G U i * U 0 = U i * G U 0) → R Y = W → R W 2 ≠ 0 → h 2 ≠ 0 → G (G h) 2 = 0 → False := by
  intro V M P Q X U Y W h G R D E hd he sd se x2 u2 det u0 prop ry rw2 h2 gh
  let T : M := G.comp G
  have tx : T X 2 = 0 := by
    have e := (se _ _ (se _ _ (se _ _ he).1).1).2
    rw [ry] at e
    exact (mul_eq_zero.mp e).resolve_right rw2
  have tp : T P 2 ≠ 0 :=
    left_ne_zero_of_mul (sd _ _ (sd _ _ (sd _ _ hd).1).1).2
  have tu : T U 2 = 0 := by
    have e : U 0 • G U = G U 0 • U := by
      funext i
      change U 0 * G U i = G U 0 * U i
      rw [mul_comm (U 0), prop, mul_comm]
    have g2 : G U 2 = 0 := by
      have c : U 0 * G U 2 = G U 0 * U 2 := congrFun e 2
      rw [u2, mul_zero] at c
      exact (mul_eq_zero.mp c).resolve_left u0
    have m := congrArg G e
    rw [map_smul, map_smul] at m
    have c : U 0 * T U 2 = G U 0 * G U 2 := congrFun m 2
    rw [g2, mul_zero] at c
    exact (mul_eq_zero.mp c).resolve_left u0
  -- Clear the third coordinate, then use the nonzero two by two minor.
  let t := h 2 • P - P 2 • h
  have ht : t 2 = 0 := by
    change h 2 * P 2 - P 2 * h 2 = 0
    exact sub_eq_zero.mpr (mul_comm _ _)
  let d := X 0 * U 1 - X 1 * U 0
  let a := t 0 * U 1 - t 1 * U 0
  let b := X 0 * t 1 - X 1 * t 0
  have decomp : d • t = a • X + b • U := by
    funext i
    change d * t i = a * X i + b * U i
    fin_cases i
    · change d * t 0 = a * X 0 + b * U 0
      unfold d a b
      ring
    · change d * t 1 = a * X 1 + b * U 1
      unfold d a b
      ring
    · change d * t 2 = a * X 2 + b * U 2
      rw [ht, x2, u2, mul_zero, mul_zero, mul_zero, add_zero]
  have e := congrArg T decomp
  rw [map_smul, map_add, map_smul, map_smul] at e
  have c : d * T t 2 = a * T X 2 + b * T U 2 := congrFun e 2
  rw [tx, tu, mul_zero, mul_zero, add_zero] at c
  have tt := (mul_eq_zero.mp c).resolve_left (show d ≠ 0 from sub_ne_zero.mpr det)
  unfold t at tt
  rw [map_sub, map_smul, map_smul] at tt
  change h 2 * T P 2 - P 2 * G (G h) 2 = 0 at tt
  rw [gh, mul_zero, sub_zero] at tt
  exact mul_ne_zero h2 tp tt
