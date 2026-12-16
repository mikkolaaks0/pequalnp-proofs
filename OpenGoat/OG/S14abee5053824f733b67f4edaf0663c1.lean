import Mathlib.Algebra.Ring.GeomSum

theorem OG.S14abee5053824f733b67f4edaf0663c1 : ∀ n b : ℕ, 2 ≤ n → n+1 ≤ b → (∑ i ∈ Finset.range n, b^i) * (∑ i ∈ Finset.range n, b^i) < b^(2*n-1) := by
  intro n b hn hb
  let S := ∑ i ∈ Finset.range n, b ^ i
  have pred : b ≤ (b - 1) * (b - 1) := by
    have := Nat.mul_le_mul_right (b - 1) (show 2 ≤ b - 1 by omega)
    omega
  have small : S * (b - 1) < b ^ n := by
    unfold S
    rw [geom_sum_mul_of_one_le (show 1 ≤ b by omega)]
    have hp : 0 < b ^ n := Nat.pow_pos (by omega)
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := (b - 1) * (b - 1))
  calc
    S * S * ((b - 1) * (b - 1)) = (S * (b - 1)) ^ 2 := by
      rw [pow_two, mul_mul_mul_comm S S]
    _ < (b ^ n) ^ 2 := Nat.pow_lt_pow_left small (by decide)
    _ = b ^ (2*n - 1) * b := by
      rw [← pow_mul, ← pow_succ, show n * 2 = 2*n - 1 + 1 by omega]
    _ ≤ b ^ (2*n - 1) * ((b - 1) * (b - 1)) := Nat.mul_le_mul_left _ pred
