import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

theorem OG.Sf9ce4ba0ab84ed3288ccf4dbc3c7021a : ∀ (Z : Finset (Fin 25 × Fin 30)) (m : Fin 25 × Fin 30 → ℕ) (k : ℕ), 1 ≤ k → k * (k+1) * (Z.filter (fun x => 0 < m x)).card + (2*k-1) * (∑ x ∈ Z, m x * (m x - 1)) ≤ k * (k+1) * (∑ x ∈ Z, m x) + (∑ x ∈ Z, m x * (m x - 1) * (m x - 2)) := by
  intro Z m k hk
  have atom (a : ℕ) :
      k * (k+1) * (if 0 < a then 1 else 0) + (2*k-1) * (a * (a-1)) ≤
        k * (k+1) * a + a * (a-1) * (a-2) := by
    by_cases small : a ≤ 1
    · have h : a = 0 ∨ a = 1 := by omega
      rcases h with rfl|rfl <;> simp
    rw [ite_eq_left (show 0 < a by omega)]
    have am : 2 ≤ a := by omega
    have ap : 1 ≤ a := by omega
    have kp : 1 ≤ 2*k := by omega
    zify [am,ap,kp]
    have adjacent : 0 ≤ ((a : ℤ)-k) * ((a : ℤ)-k-1) := by
      by_cases h : a ≤ k
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h := mul_nonneg (show 0 ≤ (a : ℤ)-1 by omega) adjacent
    linarith
  have h := Finset.sum_le_sum (s := Z) (fun x _ => atom (m x))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one] at h
  exact h
