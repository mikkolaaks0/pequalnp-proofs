import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option maxHeartbeats 900000

theorem OG.S581e18995cddee0550c76656a341b1bb : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (P Q U L Y W h y : V) (G R J N : M) (D F : V → V → Prop), D P Q → F h y → (∀ u v, D u v → D (J u) (N v) ∧ u 2 * v 2 ≠ 0) → (∀ u v, F u v → F (G u) (R v) ∧ F (J u) (N v) ∧ v 0 ≠ 0 ∧ u 2 * v 2 = 0) → Y 0 = 0 → Y 1 ≠ 0 → Y 2 = 0 → R Y = W → W 0 ≠ 0 → W 2 = 0 → R W 2 = 0 → N Y 2 = 0 → N W 2 ≠ 0 → U 0 ≠ 0 → U 2 = 0 → (∀ i, G U i * U 0 = U i * G U 0) → L 2 ≠ 0 → J U 2 = 0 → J L 2 = 0 → h 2 ≠ 0 → J h 2 = 0 ∧ J (G h) 2 = 0 ∧ J (G U) 2 = 0 ∧ J (G L) 2 = 0 := by
  intro V M P Q U L Y W h y G R J N D F hD hF stepD stepF
    y0 y1 y2 ry w0 w2 rw2 ny nw u0 u2 gu l2 ju jl h2
  -- Clearing coordinates in the plane x₂ = 0 avoids any division over ℤ.
  have cross (T : M) (u x : V) (hu : u 2 = 0) (hx : x 2 = 0) :
      Y 1 * (u 0 * T x 2 - x 0 * T u 2) = (u 0 * x 1 - x 0 * u 1) * T Y 2 := by
    have e : Y 1 • (u 0 • x - x 0 • u) = (u 0 * x 1 - x 0 * u 1) • Y := by
      funext i
      change Y 1 * (u 0 * x i - x 0 * u i) = (u 0 * x 1 - x 0 * u 1) * Y i
      fin_cases i
      · change Y 1 * (u 0 * x 0 - x 0 * u 0) = _ * Y 0
        rw [y0]
        ring
      · change Y 1 * (u 0 * x 1 - x 0 * u 1) = _ * Y 1
        exact mul_comm _ _
      · change Y 1 * (u 0 * x 2 - x 0 * u 2) = _ * Y 2
        rw [y2, hu, hx]
        ring
    have e' := congrArg T e
    rw [map_smul, map_sub, map_smul, map_smul, map_smul] at e'
    exact congrFun e' 2
  have clear (T : M) (u x : V) (hu : u 2 = 0) (hx : x 2 = 0) (hy : T Y 2 = 0) :
      u 0 * T x 2 = x 0 * T u 2 := by
    have e := cross T u x hu hx
    rw [hy, mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left y1)
  have hits (x : V) (hx : x 2 = 0) (hx0 : x 0 ≠ 0) : N x 2 ≠ 0 := by
    intro hh
    have e := clear N W x w2 hx ny
    rw [hh, mul_zero] at e
    exact mul_ne_zero hx0 nw e.symm
  obtain ⟨fG, fJ, a, b⟩ := stepF _ _ hF
  have b0 := (mul_eq_zero.mp b).resolve_left h2
  have jh : J h 2 = 0 := (mul_eq_zero.mp (stepF _ _ fJ).2.2.2).resolve_right (hits y b0 a)
  have r0 : R y 2 = 0 := by
    have e := clear R W y w2 b0 (by rw [ry, w2])
    rw [rw2, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left w0
  obtain ⟨_, fgJ, a', _⟩ := stepF _ _ fG
  have jgh : J (G h) 2 = 0 := (mul_eq_zero.mp (stepF _ _ fgJ).2.2.2).resolve_right (hits (R y) r0 a')
  have jgu : J (G U) 2 = 0 := by
    have e : U 0 • G U = G U 0 • U := by
      funext i
      change U 0 * G U i = G U 0 * U i
      rw [mul_comm (U 0), gu, mul_comm]
    have m := congrArg J e
    rw [map_smul, map_smul] at m
    have he : U 0 * J (G U) 2 = G U 0 * J U 2 := congrFun m 2
    rw [ju, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left u0
  refine ⟨jh, jgh, jgu, ?_⟩
  have jp : J P 2 ≠ 0 :=
    (left_ne_zero_of_mul (stepD _ _ (stepD _ _ hD).1).2)
  have jy : J Y 2 ≠ 0 := by
    intro hy
    let x := L 2 • P - P 2 • L
    have hx : x 2 = 0 := by
      change L 2 * P 2 - P 2 * L 2 = 0
      exact sub_eq_zero.mpr (mul_comm _ _)
    have e := clear J U x u2 hx hy
    rw [ju, mul_zero] at e
    unfold x at e
    rw [map_sub, map_smul, map_smul] at e
    change U 0 * (L 2 * J P 2 - P 2 * J L 2) = 0 at e
    rw [jl, mul_zero, sub_zero] at e
    exact mul_ne_zero u0 (mul_ne_zero l2 jp) e
  let z := h 2 • L - L 2 • h
  have z2 : z 2 = 0 := by
    change h 2 * L 2 - L 2 * h 2 = 0
    exact sub_eq_zero.mpr (mul_comm _ _)
  have jz : J z 2 = 0 := by
    unfold z
    rw [map_sub, map_smul, map_smul]
    change h 2 * J L 2 - L 2 * J h 2 = 0
    rw [jl, jh, mul_zero, mul_zero, sub_zero]
  have coef : U 0 * z 1 - z 0 * U 1 = 0 := by
    have e := cross J U z u2 z2
    rw [jz, ju, mul_zero, mul_zero, sub_zero, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right jy
  have e := cross (J.comp G) U z u2 z2
  rw [coef, zero_mul] at e
  have ez := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left y1)
  change U 0 * J (G z) 2 = z 0 * J (G U) 2 at ez
  rw [jgu, mul_zero] at ez
  unfold z at ez
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul] at ez
  change U 0 * (h 2 * J (G L) 2 - L 2 * J (G h) 2) = 0 at ez
  rw [jgh, mul_zero, sub_zero] at ez
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left u0)).resolve_left h2
