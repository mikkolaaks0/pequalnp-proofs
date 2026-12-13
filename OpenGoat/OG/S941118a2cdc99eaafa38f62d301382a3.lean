import Mathlib.Data.Nat.Basic

theorem OG.S941118a2cdc99eaafa38f62d301382a3 : ∀ k t N : ℕ, (t+1)*2^t ≤ N → N < (k+2)*2^(k+1) → t ≤ k := by
  intro k t N hN hbound
  by_contra h
  have ht : k + 1 ≤ t := Nat.lt_of_not_ge h
  have hu : (k + 2) * 2 ^ (k + 1) ≤ (t + 1) * 2 ^ t :=
    Nat.mul_le_mul (Nat.succ_le_succ ht) (Nat.pow_le_pow_right (by decide) ht)
  exact (Nat.not_lt_of_le (Nat.le_trans hu hN)) hbound
