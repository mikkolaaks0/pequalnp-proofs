import Mathlib.Tactic.Ring

private theorem exponentialThreshold (A d : ℕ) :
    ∃ t : ℕ, ∀ k : ℕ, t ≤ k → A*(k+1)^d ≤ 2^k := by
  -- A discrete difference lowers the degree by one.
  have diff (x n : ℕ) :
      (x+1)^(n+1) ≤ x^(n+1) + (n+1)*(x+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (x+1)^(n+1+1) = (x+1)^(n+1) * (x+1) := pow_succ _ _
        _ ≤ (x^(n+1) + (n+1)*(x+1)^n) * (x+1) := Nat.mul_le_mul_right _ ih
        _ = (x^(n+1+1) + (n+1)*(x+1)^(n+1)) + x^(n+1) := by ring
        _ ≤ (x^(n+1+1) + (n+1)*(x+1)^(n+1)) + (x+1)^(n+1) :=
          Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.le_succ x) _) _
        _ = x^(n+1+1) + (n+1+1)*(x+1)^(n+1) := by ring
  induction d generalizing A with
  | zero =>
    refine ⟨A, fun k hk => ?_⟩
    simpa using hk.trans (Nat.lt_two_pow_self (n := k)).le
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih (2*A*(d+1)*2^d)
    let C := 2*A*(t+1)^(d+1)
    -- Doubling the leading coefficient leaves room for the initial value.
    have bound (k : ℕ) (hk : t ≤ k) :
        2*A*(k+1)^(d+1) ≤ C + 2^k := by
      induction k, hk using Nat.le_induction with
      | base => exact Nat.le_add_right _ _
      | succ k hk prev =>
        have step : 2*A*(d+1)*(k+2)^d ≤ 2^k := by
          calc
            _ ≤ 2*A*(d+1)*(2*(k+1))^d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            _ = 2*A*(d+1)*2^d*(k+1)^d := by rw [mul_pow, ← mul_assoc]
            _ ≤ 2^k := ht k hk
        calc
          _ ≤ 2*A*((k+1)^(d+1) + (d+1)*(k+2)^d) :=
            Nat.mul_le_mul_left _ (diff (k+1) d)
          _ = 2*A*(k+1)^(d+1) + 2*A*(d+1)*(k+2)^d := by ring
          _ ≤ C + 2^k + 2^k := Nat.add_le_add prev step
          _ = C + 2^(k+1) := by ring
    refine ⟨t + C, fun k hk => ?_⟩
    have hc : C ≤ 2^k := Nat.le_trans (by omega : C ≤ k) (Nat.lt_two_pow_self (n := k)).le
    have hb := bound k (by omega)
    rw [mul_assoc 2 A] at hb
    omega

theorem OG.S9df1d4c5a23e30c0d3af50f4aa52d574 : ∀ c r : ℕ, ∃ t : ℕ, ∀ k : ℕ, t ≤ k → 2*(c*(k+1)^c) ≤ 2^k ∧ (128*c*3^c*(k+1)^(2*c+3))^r ≤ 2^k := by
  intro c r
  obtain ⟨u, hu⟩ := exponentialThreshold (2*c) c
  obtain ⟨v, hv⟩ := exponentialThreshold ((128*c*3^c)^r) ((2*c+3)*r)
  refine ⟨max u v, fun k hk => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc]
    exact hu k (Nat.le_trans (le_max_left _ _) hk)
  · rw [mul_pow, ← pow_mul]
    exact hv k (Nat.le_trans (le_max_right _ _) hk)
