import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Separate the compulsory one copy of each of the 24 visible lines
from the excess multiplicities.  The first vector and its inner product
with the excess vector are known exactly.  The diagonal and off-diagonal
bounds for the Gram matrix control the remaining square norm.
-/

namespace TripleGram
open Finset

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev P := Fin 25
abbrev J := Fin 30
abbrev Col := Finset J

def T : Fin 25 → Fin 30 → ℚ := fun p j =>
  if j.val < 25 then
    (if p.val%5 = (j.val/5*(p.val/5)+j.val%5)%5 then -157 else 43)
  else (if p.val/5 = j.val-25 then -157 else 43)

def I : Fin 25 → Fin 30 → ℤ := fun p j =>
  if j.val < 25 then
    (if p.val%5 = (j.val/5*(p.val/5)+j.val%5)%5 then -157 else 43)
  else (if p.val/5 = j.val-25 then -157 else 43)

def vis (p : P) := univ.filter (fun j => I p j = 43)

theorem T_cast (p : P) (j : J) : T p j = (I p j : ℚ) := by
  unfold T I
  split <;> split <;> norm_num

theorem vis_iff (p : P) (j : J) : j ∈ vis p ↔ T p j = 43 := by
  simp only [vis,mem_filter,mem_univ,true_and,T_cast]
  norm_cast

theorem vis_size : ∀ p : P, (vis p).card = 24 := by decide +kernel

theorem col_int : ∀ j : J, (∑ i, I i j) = 75 := by decide +kernel

theorem row_int : ∀ p i : P, (∑ j ∈ vis p, I i j) =
    (if i = p then 1000 else 0) + 32 := by decide +kernel

theorem gram_int : ∀ j k : J, (∑ i, I i j * I i k) ≤
    225 + (if k = j then 160000 else 0) := by decide +kernel


theorem col_sum (j : J) : (∑ i, T i j) = 75 := by
  simp only [T_cast]
  exact_mod_cast col_int j

theorem row_eval (p i : P) :
    (∑ j ∈ vis p, T i j) = (if i = p then 1000 else 0) + 32 := by
  simp only [T_cast]
  have h := row_int p i
  by_cases he : i = p
  · rw [ite_eq_left he] at h ⊢
    exact_mod_cast h
  · rw [ite_eq_right he] at h ⊢
    exact_mod_cast h

theorem gram (j k : J) :
    (∑ i, T i j * T i k) ≤ 225 + (if k = j then 160000 else 0) := by
  simp only [T_cast]
  have h := gram_int j k
  by_cases he : k = j
  · rw [ite_eq_left he] at h ⊢
    exact_mod_cast h
  · rw [ite_eq_right he] at h ⊢
    exact_mod_cast h

theorem pointmass {α : Type} [Fintype α] [DecidableEq α] (p : α) (f : α → ℚ) :
    (∑ i, if i = p then f i else 0) = f p := by
  have he : univ.filter (fun i : α => i = p) = {p} := by ext; simp
  rw [← sum_filter,he,sum_singleton]

def vec (w : J → ℚ) (i : P) := ∑ j, w j * T i j

theorem vec_total (w : J → ℚ) : (∑ i, vec w i) = 75 * ∑ j, w j := by
  unfold vec
  rw [sum_comm]
  simp only [← mul_sum,col_sum,← sum_mul]
  ring


theorem correlation (w : J → ℚ) (hw : ∀ j, 0 ≤ w j) (j : J) :
    (∑ i, T i j * vec w i) ≤ 225 * (∑ k, w k) + 160000 * w j := by
  calc
    _ = ∑ k, w k * (∑ i, T i j * T i k) := by
      simp only [vec,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ k, w k * (225 + (if k = j then 160000 else 0)) :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (gram j k) (hw k))
    _ = _ := by
      simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_mul]
      rw [pointmass j (fun k => w k * 160000)]
      ring

theorem energy (w : J → ℚ) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, (vec w i)^2) ≤ 225 * (∑ j, w j)^2 + 160000 * (∑ j, (w j)^2) := by
  calc
    _ = ∑ j, w j * (∑ i, T i j * vec w i) := by
      symm
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [pow_two]
      simp only [← mul_assoc,← sum_mul]
      rfl
    _ ≤ ∑ j, w j * (225 * (∑ k, w k) + 160000 * w j) :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (correlation w hw j) (hw j))
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,
        show ∀ a : ℚ, a * (160000 * a) = 160000 * a^2 by intro a; ring,← mul_sum]
      ring


def flag (X : Col) (j : J) : ℕ := if j ∈ X then 1 else 0
def extra (D E F : Col) (j : J) := flag D j + flag E j + flag F j - 1
def excess (D E F : Col) := D.card + E.card + F.card - 24
def weight (D E F : Col) (j : J) : ℚ := extra D E F j

theorem flag_sum (X : Col) : (∑ j, flag X j) = X.card := by
  have he : univ.filter (fun j => j ∈ X) = X := by ext; simp
  unfold flag
  rw [← sum_filter,he]
  simp

theorem copies (p : P) (D E F : Col)
    (h : ∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) (j : J) :
    flag D j + flag E j + flag F j = flag (vis p) j + extra D E F j := by
  have hv := (vis_iff p j).trans (h j)
  by_cases hd : j ∈ D <;> by_cases he : j ∈ E <;> by_cases hf : j ∈ F <;>
    simp [extra,flag,hv,hd,he,hf]

theorem local_counts (D E F : Col) (j : J) :
    2 * flag (D ∩ E ∩ F) j ≤ extra D E F j ∧
    (extra D E F j)^2 = extra D E F j + 2 * flag (D ∩ E ∩ F) j := by
  by_cases hd : j ∈ D <;> by_cases he : j ∈ E <;> by_cases hf : j ∈ F <;>
    simp [extra,flag,hd,he,hf] <;> decide

theorem all_counts (p : P) (D E F : Col)
    (h : ∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) :
    (∑ j, extra D E F j) = excess D E F := by
  have hh : (∑ j, (flag D j + flag E j + flag F j)) =
      ∑ j, (flag (vis p) j + extra D E F j) := sum_congr rfl (fun j _ => copies p D E F h j)
  simp only [sum_add_distrib,flag_sum,vis_size] at hh
  unfold excess
  omega


theorem totals (p : P) (D E F : Col)
    (h : ∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) :
    2 * (D ∩ E ∩ F).card ≤ excess D E F ∧
    (∑ j, weight D E F j) = (excess D E F : ℚ) ∧
    (∑ j, (weight D E F j)^2) = (excess D E F : ℚ) + 2 * ((D ∩ E ∩ F).card : ℚ) := by
  have hs := all_counts p D E F h
  have hl : (∑ j, 2 * flag (D ∩ E ∩ F) j) ≤ ∑ j, extra D E F j :=
    sum_le_sum (fun j _ => (local_counts D E F j).1)
  have he : (∑ j, (extra D E F j)^2) =
      ∑ j, (extra D E F j + 2 * flag (D ∩ E ∩ F) j) :=
    sum_congr rfl (fun j _ => (local_counts D E F j).2)
  rw [← mul_sum,flag_sum,hs] at hl
  rw [sum_add_distrib,← mul_sum,flag_sum,hs] at he
  refine ⟨hl,?_,?_⟩
  · unfold weight
    exact_mod_cast hs
  · unfold weight
    exact_mod_cast he

theorem flag_value (X : Col) (i : P) :
    (∑ j ∈ X, T i j) = ∑ j, (flag X j : ℚ) * T i j := by
  have he : univ.filter (fun j => j ∈ X) = X := by ext; simp
  calc
    _ = ∑ j, if j ∈ X then T i j else 0 := by rw [← sum_filter,he]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      by_cases h : j ∈ X <;> simp [flag,h]


def full (D E F : Col) (i : P) :=
  (∑ j ∈ D, T i j) + (∑ j ∈ E, T i j) + (∑ j ∈ F, T i j)

theorem split_full (p : P) (D E F : Col)
    (h : ∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) (i : P) :
    full D E F i = (if i = p then 1000 else 0) + 32 + vec (weight D E F) i := by
  rw [← row_eval,full,flag_value D,flag_value E,flag_value F,flag_value (vis p),vec,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← add_mul,← add_mul,← add_mul]
  have hc : (flag D j : ℚ) + flag E j + flag F j = (flag (vis p) j : ℚ) + weight D E F j := by
    unfold weight
    exact_mod_cast copies p D E F h j
  rw [hc]

theorem vec_point (p : P) (D E F : Col)
    (h : ∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) :
    vec (weight D E F) p = 43 * (∑ j, weight D E F j) := by
  rw [vec,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hv : T p j = 43
  · rw [hv,mul_comm]
  · have hn := mt (h j).mpr hv
    have hd : j ∉ D := fun h => hn (.inl h)
    have he : j ∉ E := fun h => hn (.inr (.inl h))
    have hf : j ∉ F := fun h => hn (.inr (.inr h))
    simp [weight,extra,flag,hd,he,hf]


theorem expand_energy (p : P) (D E F : Col)
    (h : ∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) :
    (∑ i, (full D E F i)^2) = 1089600 + 90800*(∑ j, weight D E F j) +
      (∑ i, (vec (weight D E F) i)^2) := by
  let w := weight D E F
  have he (i : P) : (full D E F i)^2 =
      (if i = p then 1064000 + 2000 * vec w i else 0) +
      1024 + 64 * vec w i + (vec w i)^2 := by
    rw [split_full p D E F h]
    unfold w
    split <;> ring
  simp only [he,sum_add_distrib]
  rw [pointmass p (fun i => 1064000 + 2000 * vec w i),← mul_sum,vec_total]
  have hv : vec w p = 43 * (∑ j, w j) := vec_point _ _ _ _ h
  have hc : (∑ _ : P, (1024:ℚ)) = 25600 := by norm_num [P]
  rw [hv,hc]
  unfold w
  ring


theorem solution :
    let T : Fin 25 → Fin 30 → ℚ := fun p j =>
      if j.val < 25 then
        (if p.val%5 = (j.val/5*(p.val/5)+j.val%5)%5 then -157 else 43)
      else (if p.val/5 = j.val-25 then -157 else 43)
    ∀ (p : Fin 25) (D E F : Finset (Fin 30)),
      (∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) →
      let e := D.card + E.card + F.card - 24
      let t := (D ∩ E ∩ F).card
      let d : ℕ := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
      let V := fun i => (∑ j ∈ D, T i j) + (∑ j ∈ E, T i j) + (∑ j ∈ F, T i j)
      2*t ≤ e ∧ V p = 43*(24+(e:ℚ)) ∧ (∑ i, (V i)^2) ≤ (d:ℚ) := by

  intro T p D E F h e t d V
  obtain ⟨hl,hs,hsq⟩ := totals p D E F h
  refine ⟨hl,?_,?_⟩
  · change full D E F p = 43 * (24 + (excess D E F : ℚ))
    rw [split_full p D E F h,ite_eq_left rfl,vec_point p D E F h,hs]
    ring
  · change (∑ i, (full D E F i)^2) ≤ (d : ℚ)
    have he := energy (weight D E F) (fun _ => Nat.cast_nonneg _)
    rw [hs,hsq] at he
    rw [expand_energy p D E F h,hs]
    unfold d t e
    unfold excess at *
    push_cast
    linarith only [he]

end TripleGram

set_option maxHeartbeats 3200000 in
theorem OG.Sae08458582fc406c3f198259f739573f : let T : Fin 25 → Fin 30 → ℚ := fun p j =>
  if j.val < 25 then
    (if p.val%5 = (j.val/5*(p.val/5)+j.val%5)%5 then -157 else 43)
  else (if p.val/5 = j.val-25 then -157 else 43)
∀ (p : Fin 25) (D E F : Finset (Fin 30)),
  (∀ j, T p j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F) →
  let e := D.card + E.card + F.card - 24
  let t := (D ∩ E ∩ F).card
  let d : ℕ := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
  let V := fun i => (∑ j ∈ D, T i j) + (∑ j ∈ E, T i j) + (∑ j ∈ F, T i j)
  2*t ≤ e ∧ V p = 43*(24+(e:ℚ)) ∧ (∑ i, (V i)^2) ≤ (d:ℚ) := by
  exact TripleGram.solution
