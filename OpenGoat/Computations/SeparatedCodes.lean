import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/- A double count for 25 binary codewords of length 13.
   Suppose every row has at least three ones and every ordered pair
   of distinct rows has at least two coordinates of type (1,0).
   Then the total number of ones cannot be 77, 78, 79 or 80.
   We count the squared row intersections two ways. -/
namespace SeparatedCodes
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def degree (X : I → J → ℕ) (i : I) := ∑ a, X i a
def meet (X : I → J → ℕ) (i j : I) := ∑ a, X i a * X j a
def tr (X : I → J → ℕ) := fun j i => X i j

lemma first (X : I → J → ℕ) :
    (∑ i, ∑ j, meet X i j) = ∑ a, (degree (tr X) a)^2 := by
  unfold meet
  simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  exact sum_congr rfl fun a _ => by
    simp only [degree,tr,pow_two,sum_mul,mul_sum]
    exact sum_comm

lemma second (X : I → J → ℕ) :
    (∑ i, ∑ j, (meet X i j)^2) = ∑ a, ∑ b, (meet (tr X) a b)^2 := by
  simp only [meet,tr,pow_two,sum_mul,mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => by ring

omit [Fintype I] in
lemma self (X : I → J → ℕ) (hb : ∀ i j, X i j ≤ 1) (i : I) :
    meet X i i = degree X i := by
  refine sum_congr rfl fun a _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i a) with h|h <;> simp [h]

lemma lower (X : I → J → ℕ) [DecidableEq I] (hb : ∀ i j, X i j ≤ 1) :
    3 * (∑ j, (degree (tr X) j)^2) + (∑ i, (degree X i)^2) + 2*Fintype.card I ≤
    (∑ i, ∑ j, (meet X i j)^2) + 2*Fintype.card I*Fintype.card I + 3*(∑ i, degree X i) := by
  have one (i j : I) : 3*meet X i j + (if i=j then (degree X i)^2+2 else 0) ≤
      (meet X i j)^2 + 2 + (if i=j then 3*degree X i else 0) := by
    by_cases h : i=j
    · subst j
      simp only [ite_true,self X hb]
      omega
    · simp only [ite_eq_right h,add_zero]
      generalize meet X i j = z
      by_cases hz : 2 ≤ z
      · nlinarith
      · interval_cases z <;> decide
  have t := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => one i j))
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul,Nat.cast_id,first X] at t
  nlinarith

lemma upper (X : I → J → ℕ) [DecidableEq I] (hb : ∀ i j, X i j ≤ 1)
    (e : I → ℕ) (he : ∀ i, degree X i = 3+e i)
    (sep : ∀ i j, i ≠ j → meet X i j + 2 ≤ degree X i) :
    (∑ i, ∑ j, (meet X i j)^2) ≤
      (∑ a, (degree (tr X) a)^2) + 2*(∑ i, e i)^2 + 6*Fintype.card I + 4*(∑ i, e i) := by
  have one (i j : I) : (meet X i j)^2 ≤ meet X i j + 2*(e i*e j) +
      (if i=j then 6+4*e i else 0) := by
    by_cases h : i=j
    · subst j
      rw [self X hb,he,ite_eq_left rfl]
      have sq : e i ≤ e i ^ 2 := by
        by_cases z : e i = 0
        · simp [z]
        · have : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr z
          nlinarith
      nlinarith
    · simp only [ite_eq_right h,add_zero]
      have comm : meet X j i = meet X i j := sum_congr rfl fun _ _ => mul_comm _ _
      have l := sep i j h
      have r := sep j i (Ne.symm h)
      rw [comm,he] at r
      rw [he] at l
      by_cases z : meet X i j ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp z with v|v <;> simp [v]
      · obtain ⟨b,hb⟩ : ∃ b, meet X i j = b+2 := ⟨meet X i j-2, by omega⟩
        have m := Nat.mul_le_mul (show b+1 ≤ e i by omega) (show b+1 ≤ e j by omega)
        rw [hb]
        nlinarith
  have t := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => one i j))
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul,Nat.cast_id,first X,← sum_mul] at t
  nlinarith

lemma arithmetic (m s x y z : ℕ) (hm : m = 75+s) (b : 7*m ≤ x+25*12)
    (l : 3*x+y+2*13 ≤ z+2*13*13+3*m)
    (u : z ≤ y + 2*s^2+6*25+4*s) : m ≤ 76 ∨ 81 ≤ m := by
  by_contra no
  have h : 2 ≤ s := by omega
  have h' : s ≤ 5 := by omega
  interval_cases s <;> norm_num at u <;> omega

set_option maxHeartbeats 550000 in
theorem gap [DecidableEq I] [DecidableEq J] (X : I → J → ℕ)
    (hi : Fintype.card I = 25) (hj : Fintype.card J = 13)
    (hb : ∀ i j, X i j ≤ 1) (hd : ∀ i, 3 ≤ degree X i)
    (sep : ∀ i j, i ≠ j → meet X i j + 2 ≤ degree X i) :
    (∑ i, degree X i) ≤ 76 ∨ 81 ≤ ∑ i, degree X i := by
  let e := fun i => degree X i - 3
  have he (i) : degree X i = 3+e i := by unfold e; have := hd i; omega
  have total : (∑ i, degree X i) = 75 + ∑ i, e i := by
    simp [he,sum_add_distrib,hi]
  have bonus (i) : 7 * degree X i ≤ (degree X i)^2 + 12 := by
    rw [he]
    by_cases h : e i = 0
    · simp [h]
    · have hpos : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr h
      nlinarith only [hpos]
  have b := sum_le_sum (s:=univ) (fun i _ => bonus i)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,hi,nsmul_eq_mul,Nat.cast_id] at b
  have l := lower (tr X) (fun a i => hb i a)
  have u := upper X hb e he sep
  have sum : (∑ a, degree (tr X) a) = ∑ i, degree X i := sum_comm
  have rev : tr (tr X) = X := rfl
  rw [rev,← second X,sum,hj] at l
  rw [hi] at u
  exact arithmetic _ _ _ _ _ total b l u
end SeparatedCodes
