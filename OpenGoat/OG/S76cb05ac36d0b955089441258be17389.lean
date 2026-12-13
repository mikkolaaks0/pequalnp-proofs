import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem OG.S76cb05ac36d0b955089441258be17389 : ∀ e A : ℕ, ∃ n : ℕ, let N := n + e * (Nat.log 2 (n + 2) + 1); let m := n + 10 * Nat.log 2 n; A * (2 ^ m / m ^ 11) + A < 2 ^ N / (N + 1) ^ e := by
  intro e A
  let B := (e+1)^e
  let n := (2*A+1)*B
  have hn : 0 < n := by unfold n B; positivity
  refine ⟨n, ?_⟩
  intro N m
  let q := 2^m / m^11
  -- The ten logarithmic bits buy at most n^10, leaving a factor n.
  have qbound : q*n ≤ 2^n := by
    have nm : n ≤ m := Nat.le_add_right _ _
    have lg : 2^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn.ne'
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 10)
    calc
      q*n*n^10 = q*n^11 := by ring
      _ ≤ q*m^11 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left nm 11)
      _ ≤ 2^m := Nat.div_mul_le_self _ _
      _ = 2^n * (2^Nat.log 2 n)^10 := by
        unfold m
        rw [pow_add 2 n, Nat.mul_comm 10, pow_mul 2 (Nat.log 2 n)]
      _ ≤ 2^n*n^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lg _)
  have pay : (A*q + A + 1)*B ≤ 2^n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      (A*q + A + 1)*B*n = (A*(q*n) + (A+1)*n)*B := by ring
      _ ≤ (A*2^n + (A+1)*2^n)*B :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ qbound)
          (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := n)).le))
      _ = 2^n*n := by
        rw [show n = (2*A+1)*B from rfl]
        ring
  -- The entire padded denominator is absorbed by the same fresh bits.
  let d := Nat.log 2 (n+2) + 1
  have cap : n+2 < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have den : N+1 ≤ (e+1)*2^d := by
    change n+e*d+1 ≤ _
    have le := Nat.mul_le_mul_left e (Nat.lt_two_pow_self (n := d)).le
    rw [Nat.succ_mul]
    omega
  change A*q + A + 1 ≤ 2^N / (N+1)^e
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ ≤ (A*q+A+1)*((e+1)*2^d)^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left den _)
    _ = (A*q+A+1)*B*(2^d)^e := by rw [mul_pow, ← mul_assoc]
    _ ≤ 2^n*(2^d)^e := Nat.mul_le_mul_right _ pay
    _ = 2^N := by
      change _ = 2^(n+e*d)
      rw [pow_add 2 n, Nat.mul_comm e d, pow_mul 2 d]
