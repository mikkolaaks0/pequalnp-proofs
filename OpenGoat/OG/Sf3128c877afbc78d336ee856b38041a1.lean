import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem OG.Sf3128c877afbc78d336ee856b38041a1 : ∀ k c L : ℕ, 1 ≤ c → 2*(c*(k+1)^c) ≤ 2^k → 2^k * (2^k)^2 ≤ c*(k+1)^c*(L*(Nat.log 2 L + 1)^c + (2^k)^2) → 2^(3*k) ≤ 2*c*3^c*(k+1)^(2*c)*L := by
  intro k c L hc small large
  let A := c*(k+1)^c
  have ha : 2^k * (2^k)^2 ≤ 2*A*(L*(Nat.log 2 L + 1)^c) := by
    have slack := Nat.mul_le_mul_right ((2^k)^2) small
    change 2*A*(2^k)^2 ≤ _ at slack
    change 2^k * (2^k)^2 ≤ A * _ at large
    rw [mul_add] at large
    rw [mul_assoc] at slack ⊢
    omega
  by_cases le : L ≤ 2^(3*k)
  · have logBound : Nat.log 2 L + 1 ≤ 3*(k+1) := by
      have h := Nat.log_mono_right (b := 2) le
      rw [Nat.log_pow (by decide : 1 < 2)] at h
      omega
    calc
      2^(3*k) = 2^k * (2^k)^2 := by rw [Nat.mul_comm 3 k, pow_mul]; ring
      _ ≤ 2*A*(L*(Nat.log 2 L + 1)^c) := ha
      _ ≤ 2*A*(L*(3*(k+1))^c) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logBound _))
      _ = 2*c*3^c*(k+1)^(2*c)*L := by
        unfold A
        rw [mul_pow, Nat.mul_comm 2 c, pow_mul]
        ring
  · have pos : 0 < 2*c*3^c*(k+1)^(2*c) := by positivity
    exact Nat.le_trans (Nat.le_of_not_ge le) (Nat.le_mul_of_pos_left L pos)
