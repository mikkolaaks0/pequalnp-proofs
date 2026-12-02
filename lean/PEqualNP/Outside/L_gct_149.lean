import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Outside.L_gct_149

private def ds (a : ℕ) : ℕ := (Nat.digits 2 a).sum

private lemma ds_step (a : ℕ) : ds a = a % 2 + ds (a / 2) := by
  by_cases zero : a = 0
  · simp [zero, ds]
  · simp only [ds, Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero zero), List.sum_cons]

private lemma ds_succ (a : ℕ) : ds (a + 1) ≤ ds a + 1 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases zero : a = 0
    · subst a
      decide
    have small : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)
    rw [ds_step (a + 1), ds_step a]
    by_cases even : a % 2 = 0
    · have half : (a + 1) / 2 = a / 2 := by omega
      have rem : (a + 1) % 2 = 1 := by omega
      rw [half, rem, even]
      omega
    · have half : (a + 1) / 2 = a / 2 + 1 := by omega
      have rem : (a + 1) % 2 = 0 := by omega
      have rem' : a % 2 = 1 := by omega
      rw [half, rem, rem']
      have recursive := ih (a / 2) small
      omega

private lemma add_power (k a : ℕ) : ds (a + 2 ^ k) ≤ ds a + 1 := by
  induction k generalizing a with
  | zero => simpa using ds_succ a
  | succ k ih =>
    have power : (2 : ℕ) ^ k.succ = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    rw [power, ds_step (a + 2 * 2 ^ k), ds_step a]
    have rem : (a + 2 * 2 ^ k) % 2 = a % 2 := by omega
    have half : (a + 2 * 2 ^ k) / 2 = a / 2 + 2 ^ k := by omega
    rw [rem, half]
    have recursive := ih (a / 2)
    omega

private lemma add_multiple (k a b : ℕ) : ds (a + b * 2 ^ k) ≤ ds a + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have next := add_power k (a + b * 2 ^ k)
    omega

private lemma sum_bound {I : Type} (s : Finset I) (a e : I → ℕ) :
    ds (∑ j ∈ s, a j * 2 ^ (e j)) ≤ ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ds]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have next := add_multiple (e j) (∑ x ∈ s, a x * 2 ^ (e x)) (a j)
    rw [Nat.add_comm (∑ x ∈ s, a x * 2 ^ (e x))] at next
    omega

end PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 :
    ∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  intro n α
  constructor
  · exact PEqualNP.Outside.L_gct_149.sum_bound Finset.univ α Fin.val
  · rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    calc
      2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by rw [pow_succ]; ac_rfl
      _ ≤ α j * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt j.isLt))
