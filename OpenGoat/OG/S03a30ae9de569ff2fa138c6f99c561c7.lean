import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

theorem OG.S03a30ae9de569ff2fa138c6f99c561c7 : ∀ e n : ℕ, let N := n + e * (Nat.log 2 (n + 2) + 1); 2 ^ n ≤ (e + 1) ^ e * (2 ^ N / (N + 1) ^ e + 1) := by
  intro e n N
  let L := Nat.log 2 (n+2) + 1
  have large : n + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have small : L < 2 ^ L := Nat.lt_two_pow_self
  have bound : N + 1 ≤ (e+1) * 2^L := by
    change n + e * L + 1 ≤ _
    rw [Nat.add_mul, Nat.one_mul]
    have m := Nat.mul_le_mul_left e small.le
    omega
  let D := (N+1)^e
  have pos : 0 < D := Nat.pow_pos (Nat.succ_pos N)
  have cut : 2^N ≤ D * (2^N / D + 1) := by
    have d := Nat.mod_add_div (2^N) D
    have t := Nat.mod_lt (2^N) pos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^L)^e from by positivity)
  calc
    2^n * (2^L)^e = 2^N := by
      change _ = 2^(n + e*L)
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm e L]
    _ ≤ D * (2^N / D + 1) := cut
    _ ≤ ((e+1)*2^L)^e * (2^N / D + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound e)
    _ = _ := by
      rw [Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm ((2^L)^e), ← Nat.mul_assoc]
