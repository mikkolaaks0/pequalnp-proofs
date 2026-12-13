import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

theorem OG.S80f3c1b526356b430021700370073c3c : ∀ (k n m : ℕ), 1 ≤ n → m ≤ n → 2 ^ m ≤ 16 * (2 * n) ^ (k + 2) → let s := n ^ (k + 1) + 1; let w := s * (4 + 2 * (m + s + 1)) + m + s + 1; 2 ^ m + w + m ≤ (32 + 16 * 2 ^ (k + 2)) * n ^ (2 * k + 2) := by
  intro k n m pos small bound s w
  let t := n ^ (k+1)
  have tp : 1 ≤ t := Nat.one_le_pow _ _ pos
  have mt : m ≤ t := by
    apply small.trans
    unfold t
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ pos)
  have sq : t*t = n ^ (2*k+2) := by
    unfold t
    rw [← Nat.pow_add]
    congr 1
    omega
  have cost : w + m ≤ 32 * (t*t) := by
    have ws : w + m ≤ (t+1) * (4 + 2 * (t + (t+1) + 1)) + t + (t+1) + 1 + t := by
      change (t+1) * (4 + 2 * (m + (t+1) + 1)) + m + (t+1) + 1 + m ≤ _
      have h := Nat.mul_le_mul_left (t+1) (show (4 + 2 * (m + (t+1) + 1)) ≤ 4 + 2 * (t + (t+1) + 1) by omega)
      omega
    apply ws.trans
    have t2 : t ≤ t*t := Nat.le_mul_of_pos_left _ tp
    nlinarith
  have pow : (2*n)^(k+2) ≤ 2^(k+2) * (t*t) := by
    rw [Nat.mul_pow,sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))
  rw [← sq, Nat.add_mul]
  have h := bound.trans (Nat.mul_le_mul_left _ pow)
  rw [← Nat.mul_assoc] at h
  omega
