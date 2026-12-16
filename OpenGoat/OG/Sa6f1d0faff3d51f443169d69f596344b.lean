import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 900000

theorem OG.Sa6f1d0faff3d51f443169d69f596344b : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (U T h y : V) (G J H R N B : M), U 0 ≠ 0 → h 0 ≠ 0 → U 0 • h = h 0 • U → H U = J U → J U 0 ≠ 0 → J U 1 ≠ 0 → G U 0 ≠ 0 → (∀ i, G U i * U 0 = U i * G U 0) → H U 0 * B T 0 = 0 → H U 1 * B T 1 = 0 → N T 0 = 0 → N T 1 ≠ 0 → H h 1 * B y 1 = 0 → J h 1 * N y 1 = 0 → H (G h) 1 * B (R y) 1 = 0 → J (G h) 1 * N (R y) 1 = 0 → (∀ (v : V) (i j : Fin 3), (N v i - B v i) * (N T j - B T j) = (N v j - B v j) * (N T i - B T i)) → B T 0 = 0 ∧ B T 1 = 0 ∧ (∀ v : V, N v 0 = B v 0) ∧ B y 1 = 0 ∧ N y 1 = 0 ∧ N y = B y ∧ B (R y) 1 = 0 ∧ N (R y) 1 = 0 ∧ N (R y) = B (R y) := by
  intro V M U T h y G J H R N B _ h0 line hu ju0 ju1 gu0 gu
    kill0 kill1 nt0 nt1 by1 ny1 bry1 nry1 rank
  have hu0 : H U 0 ≠ 0 := hu.symm ▸ ju0
  have hu1 : H U 1 ≠ 0 := hu.symm ▸ ju1
  have bt0 := (mul_eq_zero.mp kill0).resolve_left hu0
  have bt1 := (mul_eq_zero.mp kill1).resolve_left hu1
  have gl : U 0 • G U = G U 0 • U := by
    funext i
    change U 0 * G U i = G U 0 * U i
    rw [mul_comm, gu, mul_comm]
  -- A nonzero observation on U stays nonzero along either scaled line.
  have transfer (L : M) (x : V) (b : ℤ) (hb : b ≠ 0)
      (e : U 0 • x = b • U) (live : L U 1 ≠ 0) : L x 1 ≠ 0 := by
    intro hz
    have q := congrArg L e
    rw [map_smul, map_smul] at q
    have m : U 0 * L x 1 = b * L U 1 := congrFun q 1
    rw [hz, mul_zero] at m
    exact mul_ne_zero hb live m.symm
  have hg (L : M) (live : L U 1 ≠ 0) : L (G h) 1 ≠ 0 :=
    transfer (L.comp G) h (h 0) h0 line (transfer L (G U) (G U 0) gu0 gl live)
  have byz := (mul_eq_zero.mp by1).resolve_left (transfer H h (h 0) h0 line hu1)
  have nyz := (mul_eq_zero.mp ny1).resolve_left (transfer J h (h 0) h0 line ju1)
  have brz := (mul_eq_zero.mp bry1).resolve_left (hg H hu1)
  have nrz := (mul_eq_zero.mp nry1).resolve_left (hg J ju1)
  -- T has a nonzero discrepancy in coordinate one. Its minors control
  -- the whole discrepancy, with no division in the coefficient ring.
  have minor (v : V) (i : Fin 3) :
      (N v i - B v i) * N T 1 = (N v 1 - B v 1) * (N T i - B T i) := by
    simpa only [bt1, sub_zero] using rank v i 1
  have row (v : V) : N v 0 = B v 0 := by
    have m := minor v 0
    rw [nt0, bt0, sub_self, mul_zero] at m
    exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right nt1)
  have agree (v : V) (a : N v 1 = 0) (b : B v 1 = 0) : N v = B v := by
    funext i
    have m := minor v i
    rw [a, b, sub_self, zero_mul] at m
    exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right nt1)
  exact ⟨bt0, bt1, row, byz, nyz, agree y nyz byz, brz, nrz, agree (R y) nrz brz⟩
