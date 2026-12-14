import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

/-!
A quantitative gap for the integer lattice encoding of subset sum.
The all-odd first coordinates give a baseline n. Each non-Boolean
coordinate costs at least eight more, and missing the target by r
costs four times r squared. Consequently the points strictly below
n+8 correspond exactly to subsets with error at most one.
-/
namespace LatticeGap
variable {n : ℕ}

def normSq (a : Fin n → ℤ) (S : ℤ) (x : Fin n → ℤ) :=
  (∑ i, (2 * x i - 1)^2) + (2 * ((∑ i, x i * a i) - S))^2

def bad (x : Fin n → ℤ) :=
  univ.filter (fun i => x i ≠ 0 ∧ x i ≠ 1)

def error (a : Fin n → ℤ) (S : ℤ) (x : Fin n → ℤ) :=
  (∑ i, x i * a i) - S

private lemma unit (z : ℤ) :
    1 + (if z ≠ 0 ∧ z ≠ 1 then 8 else 0) ≤ (2*z-1)^2 := by
  by_cases a : z = 0
  · subst z
    decide
  by_cases b : z = 1
  · subst z
    decide
  rw [ite_eq_left ⟨a,b⟩]
  have h : z ≤ -1 ∨ 2 ≤ z := by omega
  rcases h with h | h <;> nlinarith

theorem lower (a : Fin n → ℤ) (S : ℤ) (x : Fin n → ℤ) :
    (n : ℤ) + (bad x).card * 8 + 4 * (error a S x)^2 ≤ normSq a S x := by
  have cmp : (∑ i, (1 + (if x i ≠ 0 ∧ x i ≠ 1 then (8 : ℤ) else 0))) ≤
      ∑ i, (2*x i-1)^2 := sum_le_sum (fun i _ => unit (x i))
  rw [sum_add_distrib, ← sum_filter] at cmp
  have aux : (n : ℤ) + (bad x).card * 8 ≤ ∑ i, (2*x i-1)^2 := by
    simpa [bad,nsmul_eq_mul] using cmp
  unfold normSq error
  nlinarith

lemma onBits (a : Fin n → ℤ) (S : ℤ) (x : Fin n → ℤ)
    (h : ∀ i, x i = 0 ∨ x i = 1) :
    normSq a S x = n + 4 * (error a S x)^2 := by
  have t (i : Fin n) : (2 * x i - 1)^2 = 1 := by
    rcases h i with q | q <;> rw [q] <;> decide
  unfold normSq error
  simp_rw [t]
  simp
  ring

theorem classify (a : Fin n → ℤ) (S : ℤ) (x : Fin n → ℤ) :
    normSq a S x < n + 8 ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧ -1 ≤ error a S x ∧ error a S x ≤ 1 := by
  constructor
  · intro hn
    have major := lower a S x
    have z := sq_nonneg (error a S x)
    have h (i : Fin n) : x i = 0 ∨ x i = 1 := by
      by_contra miss
      have ex : 0 < (bad x).card := card_pos.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,not_or.mp miss⟩⟩
      omega
    refine ⟨h,?_⟩
    rw [onBits a S x h] at hn
    constructor <;> by_contra fail
    · have h' : error a S x ≤ -2 := by omega
      nlinarith
    · have h' : 2 ≤ error a S x := by omega
      nlinarith
  · rintro ⟨bits,lo,hi⟩
    rw [onBits _ _ _ bits]
    nlinarith [mul_nonneg (show 0 ≤ error a S x + 1 by omega)
      (show 0 ≤ 1 - error a S x by omega)]

theorem exactTarget (a : Fin n → ℤ) (S : ℤ) :
    (∃ c : Fin n → Bool, (∑ i, if c i then a i else 0) = S) ↔
    ∃ x : Fin n → ℤ, normSq a S x ≤ n := by
  constructor
  · rintro ⟨c,h⟩
    let x := fun i => if c i then (1:ℤ) else 0
    have bits (i : Fin n) : x i = 0 ∨ x i = 1 := by
      unfold x
      split <;> simp
    have e (i : Fin n) : x i * a i = if c i then a i else 0 := by
      unfold x
      split <;> simp
    refine ⟨x,?_⟩
    rw [onBits _ _ _ bits,error]
    simp_rw [e]
    simp [h]
  · rintro ⟨x,h⟩
    have bits := ((classify a S x).mp (by omega)).1
    have eq : error a S x = 0 := by
      rw [onBits _ _ _ bits] at h
      by_contra ne
      nlinarith [sq_pos_of_ne_zero ne]
    unfold error at eq
    have sum := sub_eq_zero.mp eq
    refine ⟨fun i => decide (x i = 1), ?_⟩
    rw [← sum]
    apply sum_congr rfl
    intro i _
    rcases bits i with e | e <;> simp [e]

end LatticeGap
