import Mathlib.Data.Nat.Basic

theorem OG.S6fab062f66021b5226e9f8a1af02ff84 : ∀ (m e : ℕ) (j : Fin m), let c := (j.val / (2 * e + 1)) * (2 * e + 1) + e; j.val ≤ c + e ∧ c ≤ j.val + e := by
  intro m e j c
  have split := Nat.mod_add_div j.val (2*e+1)
  have bound : j.val % (2*e+1) < 2*e+1 := Nat.mod_lt _ (by omega)
  unfold c
  rw [Nat.mul_comm (j.val / (2*e+1))]
  omega
