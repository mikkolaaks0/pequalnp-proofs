import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

private theorem paddingThreshold : ∀ c r : ℕ, ∃ t : ℕ, ∀ k : ℕ, t ≤ k → 2*(c*(k+1)^c) ≤ 2^k ∧ (128*c*3^c*(k+1)^(2*c+3))^r ≤ 2^k := by
  intro c r
  obtain ⟨u, hu⟩ := exponentialThreshold (2*c) c
  obtain ⟨v, hv⟩ := exponentialThreshold ((128*c*3^c)^r) ((2*c+3)*r)
  refine ⟨max u v, fun k hk => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc]
    exact hu k (Nat.le_trans (le_max_left _ _) hk)
  · rw [mul_pow, ← pow_mul]
    exact hv k (Nat.le_trans (le_max_right _ _) hk)

private theorem withoutLog : ∀ k c L : ℕ, 1 ≤ c → 2*(c*(k+1)^c) ≤ 2^k → 2^k * (2^k)^2 ≤ c*(k+1)^c*(L*(Nat.log 2 L + 1)^c + (2^k)^2) → 2^(3*k) ≤ 2*c*3^c*(k+1)^(2*c)*L := by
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

theorem OG.S444452911ccb1d548a48f58ca5abb225 : ∀ c r : ℕ, 1 ≤ c → 1 ≤ r → ∃ t : ℕ, ∀ N k L : ℕ, t ≤ N → (k+1)*2^k ≤ N → N < (k+2)*2^(k+1) → 2^k * (2^k)^2 ≤ c*(k+1)^c*(L*(Nat.log 2 L + 1)^c + (2^k)^2) → N^(3*r-1) ≤ L^r := by
  intro c r hc hr
  obtain ⟨t, h⟩ := paddingThreshold c r
  refine ⟨(t+1)*2^t, ?_⟩
  intro N k L hN lo hi size
  have above : t ≤ k := by
    by_contra ht
    have e : k + 1 ≤ t := Nat.lt_of_not_ge ht
    have hn : (k + 2) * 2 ^ (k + 1) ≤ (t + 1) * 2 ^ t :=
      Nat.mul_le_mul (Nat.succ_le_succ e) (Nat.pow_le_pow_right (by decide) e)
    exact (Nat.not_lt_of_le (Nat.le_trans hn hN)) hi
  obtain ⟨small, pad⟩ := h k above
  have logFree := withoutLog k c L hc small size
  have base : 2^k ≤ N :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) lo
  have pos : 0 < N := Nat.lt_of_lt_of_le (by positivity) base
  -- Cubing the padding bound costs a factor of 64.
  have cube : N^3 ≤ (128*c*3^c*(k+1)^(2*c+3))*L := by
    have bound : N ≤ 4*(k+1)*2^k := by
      calc
        N ≤ (k+2)*2^(k+1) := hi.le
        _ = ((k+2)*2)*2^k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    calc
      N^3 ≤ (4*(k+1)*2^k)^3 := Nat.pow_le_pow_left bound _
      _ = (4*(k+1))^3 * 2^(3*k) := by
        rw [mul_pow, Nat.mul_comm 3 k, pow_mul]
      _ ≤ (4*(k+1))^3 * (2*c*3^c*(k+1)^(2*c)*L) :=
        Nat.mul_le_mul_left _ logFree
      _ = _ := by ring
  -- The residual factor is at most N, so one power of N pays for it.
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    N * N^(3*r-1) = N^(3*r-1+1) := (pow_succ' _ _).symm
    _ = (N^3)^r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*r), pow_mul]
    _ ≤ ((128*c*3^c*(k+1)^(2*c+3))*L)^r := Nat.pow_le_pow_left cube _
    _ ≤ N * L^r := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_trans pad base)
