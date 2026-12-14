import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

import Mathlib.Data.Fintype.Prod


import Mathlib.Data.Finset.Max


import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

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
    simp [extra,flag,hd,he,hf]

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
namespace TwinPoints
open Finset

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev P := Fin 25
abbrev J := Fin 30
abbrev Row := Finset P
abbrev Col := Finset J

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (i : P) (j : J) : Prop := (table.getD i.val 0).testBit j.val = false

instance (i : P) (j : J) : Decidable (free i j) := by
  unfold free
  infer_instance

def cols (s : Row) : Finset J := univ.filter (fun j => ∀ i ∈ s, free i j)


abbrev Pair := Row × Row
def B : Row := {2,3,5,6}
def cheap (h k : ℕ) := 500 * (h + k) ≤ 181 * h * k
instance (h k : ℕ) : Decidable (cheap h k) := by unfold cheap; infer_instance

def finalTest (h k x y t : ℕ) : Prop :=
  let e := x + y - 12
  let d := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
  500*(h+k)*d + 100*h*k*(43*(24+e))^2 ≤ 219*h*k*d

instance (h k x y t : ℕ) : Decidable (finalTest h k x y t) := by
  unfold finalTest
  infer_instance

def good (b : Pair) : Prop :=
  2 ∈ b.1 ∧ 2 ∈ b.2 ∧ 5 ∈ cols b.2 ∧
  (∀ j, free 2 j → j ∈ cols B ∨ j ∈ cols b.1 ∨ j ∈ cols b.2) ∧
  cheap b.1.card b.2.card ∧ finalTest b.1.card b.2.card
    (cols b.1).card (cols b.2).card (cols B ∩ cols b.1 ∩ cols b.2).card



/- Testing only the common coefficient already gives a powerful
   restriction. The bound 38/100 follows by completing a square. -/

def denom (e t : ℕ) := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
def amplitude (e : ℕ) := 43*(24+e)

theorem coarse_bound (e t : ℕ) (ht : 2*t ≤ e) :
    38 * (denom e t : ℚ) ≤ 100 * (amplitude e : ℚ)^2 := by
  have hh : 2*(t:ℚ) ≤ e := by exact_mod_cast ht
  unfold denom amplitude
  push_cast
  nlinarith only [hh,sq_nonneg ((352700:ℚ)*e-6735200)]

theorem extract (h k e t : ℕ) (hh : 0 < h) (hk : 0 < k) (ht : 2*t ≤ e)
    (bound : 5 * (1/4 + (1:ℚ)/h + 1/k) +
      (amplitude e : ℚ)^2 / (denom e t : ℚ) ≤ 86/25) :
    cheap h k ∧ 500*(h+k)*denom e t + 100*h*k*(amplitude e)^2 ≤ 219*h*k*denom e t := by
  have ha : 0 < (h : ℚ) := by exact_mod_cast hh
  have hb : 0 < (k : ℚ) := by exact_mod_cast hk
  have hd : 0 < (denom e t : ℚ) := by
    exact_mod_cast (show 0 < denom e t by unfold denom; omega)
  have he : 500*((h:ℚ)+k)*denom e t + 100*h*k*(amplitude e : ℚ)^2 ≤ 219*h*k*denom e t := by
    field_simp at bound
    linarith only [bound]
  have hc : 500*((h:ℚ)+k) ≤ 181*h*k := by
    apply le_of_mul_le_mul_right _ hd
    have hu := mul_le_mul_of_nonneg_left (coarse_bound e t ht) (mul_nonneg ha.le hb.le)
    linarith only [he,hu]
  exact ⟨by unfold cheap; exact_mod_cast hc,by exact_mod_cast he⟩

def vec (C : Col) (p : P) := ∑ j ∈ C, TripleGram.T p j
def value (D E F : Col) (u v w : ℚ) (p : P) :=
  u * vec D p + v * vec E p + w * vec F p
def gain (D E F : Col) (u v w : ℚ) :=
  2 * value D E F u v w 2 - ∑ q, (value D E F u v w q)^2

theorem same_coeff (D E F : Col) (u : ℚ) (q : P) :
    value D E F u u u q = u * TripleGram.full D E F q := by
  unfold value vec TripleGram.full
  ring

theorem gain_bound (D E F : Col) (a d : ℚ) (hd : 0 < d)
    (ha : TripleGram.full D E F 2 = a)
    (hn : (∑ q, (TripleGram.full D E F q)^2) ≤ d) :
    a^2/d ≤ gain D E F (a/d) (a/d) (a/d) := by
  unfold gain
  simp only [same_coeff, mul_pow, ← mul_sum, ha]
  have hu := mul_le_mul_of_nonneg_left hn (sq_nonneg (a/d))
  have he : a^2/d = 2 * (a/d * a) - (a/d)^2*d := by
    field_simp
    ring
  exact he.trans_le (sub_le_sub_left hu _)


theorem numerical (D E F : Col) (h k : ℕ) (hh : 0 < h) (hk : 0 < k)
    (hc : ∀ j, TripleGram.T 2 j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F)
    (hD : D.card = 12)
    (ht : ∀ u v w : ℚ, 5*(1/4 + (1:ℚ)/h + 1/k) + gain D E F u v w ≤ 86/25) :
    cheap h k ∧ finalTest h k E.card F.card (D ∩ E ∩ F).card := by
  let e := E.card + F.card - 12
  let t := (D ∩ E ∩ F).card
  have he : D.card + E.card + F.card - 24 = e := by unfold e; omega
  have ha := TripleGram.solution 2 D E F hc
  change 2*t ≤ D.card + E.card + F.card - 24 ∧
    TripleGram.full D E F 2 = 43*(24+((D.card + E.card + F.card - 24 : ℕ) : ℚ)) ∧
    (∑ i, (TripleGram.full D E F i)^2) ≤ (denom (D.card + E.card + F.card - 24) t : ℚ) at ha
  rw [he] at ha
  have hv : TripleGram.full D E F 2 = (amplitude e : ℚ) := by
    unfold amplitude
    push_cast
    exact ha.2.1
  have hd : 0 < (denom e t : ℚ) := by
    exact_mod_cast (show 0 < denom e t by unfold denom; omega)
  have hg := gain_bound D E F _ _ hd hv ha.2.2
  exact extract h k e t hh hk ha.1 ((add_le_add le_rfl hg).trans (ht _ _ _))

def inc (p : P) (j : J) :=
  if j.val < 25 then
    p.val%5 == (j.val/5*(p.val/5)+j.val%5)%5
  else p.val/5 == j.val-25

theorem inc_ok : ∀ p : P, ∀ j : J, inc p j = false ↔ free p j := by decide +kernel

theorem free_ok : ∀ p : P, ∀ j : J, free p j ↔ TripleGram.I p j = 43 := by
  decide +kernel

theorem free_iff (p : P) (j : J) : free p j ↔ TripleGram.T p j = 43 := by
  rw [free_ok,TripleGram.T_cast]
  norm_cast

def rect (s : Row) (c : Col) :=
  (∀ p, p ∈ s ↔ ∀ j ∈ c, TripleGram.T p j = 43) ∧
  (∀ j, j ∈ c ↔ ∀ p ∈ s, TripleGram.T p j = 43)
def closed (s : Row) : Prop := ∀ p, (∀ j ∈ cols s, free p j) → p ∈ s
instance (s : Row) : Decidable (closed s) := by unfold closed; infer_instance

theorem canonical {s : Row} {c : Col} (h : rect s c) : c = cols s ∧ closed s := by
  have he : c = cols s := by
    ext j
    simp only [cols,mem_filter,mem_univ,true_and,h.2,free_iff]
  refine ⟨he,?_⟩
  intro p hp
  exact (h.1 p).mpr (fun j hj => (free_iff _ _).mp (hp _ (he ▸ hj)))

def missing : List J := [0,1,3,5,8,9,13,14,18,21,23,26]
def fixedCols : Col := {4,6,10,11,15,16,19,20,24,27,28,29}

theorem fixed_cols : fixedCols = cols B := by decide +kernel
theorem fixed_size : (cols B).card = 12 := by decide +kernel
theorem visibility : ∀ j, free 2 j ↔ j ∈ cols B ∨ j ∈ missing := by decide +kernel

theorem necessary (x y : Row) (hx : 2 ∈ x) (hy : 2 ∈ y)
    (h₅ : 5 ∈ cols y) (hc : ∀ j ∈ missing, j ∈ cols x ∨ j ∈ cols y)
    (ht : ∀ u v w : ℚ, 5*(1/4 + (1:ℚ)/x.card + 1/y.card) +
      gain (cols B) (cols x) (cols y) u v w ≤ 86/25) :
    good (x,y) := by
  have hu : ∀ j, free 2 j ↔ j ∈ cols B ∨ j ∈ cols x ∨ j ∈ cols y := by
    intro j
    constructor
    · intro hj
      exact ((visibility j).mp hj).imp_right (hc j)
    · rintro (hb|hx'|hy')
      · exact (visibility j).mpr (.inl hb)
      · exact (mem_filter.mp hx').2 2 hx
      · exact (mem_filter.mp hy').2 2 hy
  refine ⟨hx,hy,h₅,fun j => (hu j).mp,?_⟩
  exact numerical _ _ _ _ _ (card_pos.mpr ⟨2,hx⟩) (card_pos.mpr ⟨2,hy⟩)
    (fun j => (free_iff _ _).symm.trans (hu j)) fixed_size ht

theorem swapped (D E F : Col) (u v w : ℚ) :
    gain D E F u v w = gain D F E u w v := by
  have he : value D E F u v w = value D F E u w v := by
    funext p
    unfold value
    ring
  unfold gain
  rw [he]

/-!
Two row sets through point 2 must cover the twelve lines missed by
the fixed block.  When a point goes into the first set, eliminate from
the second all points hitting any of the same required lines.  An upper
bound on both heights gives an early rejection by the reciprocal-height
condition.  Only surviving pairs reach the final numerical test.
For closed row sets the column masks identify both sets uniquely.

Sets are encoded by one bit every five positions, so reduction modulo
31 gives the cardinality without carries.  The search is split into
prefixes to keep individual kernel checks small.
-/
abbrev Word := ℕ × ℕ × ℕ
def start : ℕ := 1372106318229590578481349223515194401
def pivot : ℕ := 46040205615211218082865828579145165885702177
def initial : ℕ := 42878321206734665139240382655136800
def fixed : ℕ := 46038844444164593403584793941098150029688832

def order : List P := [0,24,12,7,21,14,16,20,3,5,6,11,15,22,1,4,8,9,10,13,17,18,23,19]
def keys : List Word :=
  [(1372106318229590578481349223515194400, 46040205616508024685547155704477108719879200, 42877053556096657976850028849824800),
   (42878322444674705577542163234849825, 1438757713205536263457411951455767206331425, 42878321206696886171348594114692128),
   (1372106318229590577328427718908347425, 45996690679611281544044948222032288257441825, 42837716773446104666223691347002400),
   (1372106318229590578481349189155456033, 46038886980799059217279364128724996037050401, 42878322444636926609614089703392289),
   (1372065753410383275140501329012622369, 1438757754742603905740136988338193230234625, 1372065713795093090999767600332801025),
   (1372106318229589397889728506103890977, 45996692008798711273022441211588021495825441, 1370806975087729797240145975721329665),
   (1372106318228381652661734594340488225, 44646450247668997683545614264050675612681217, 1370767679194540642376564193383941121),
   (1372105050578990350251947726811989025, 1438756425515914147565745901287827624199200, 1372105050540265764499670017634206752),
   (1372106318229590578481349223515161633, 46040205574970916229966465659753970061542433, 1049633),
   (1372106318229590578481349223481639969, 46038887022296908841746275828224304539010080, 1329227995786124835616909836874155008),
   (1372106318229590578481349222441452577, 46038887021039398247064315506130047997084673, 41538414482359878161538667312579584),
   (1372106318229590578445320426496230433, 45996691967300902461853382725878508390745089, 1299382717256450193275745684423681),
   (1372106318229552799549486266353484833, 44646451535358618637658385957173517322585120, 41578980579402954578502205474604064),
   (1370808244014956871574216599432889377, 1438757754703346351175396379063999897042977, 1370808242775768910051088787979633665),
   (1372106318229590578481349223515194369, 46040205616468727515768933670376140755207169, 1370767677956599422500724285318923265),
   (1372106318229590578481349223514145825, 46040204287281256937186852239235703688430625, 1329269869107954808456924592500409377),
   (1372106318229590578481348124003566625, 46038885693109477914685590418564815602582561, 1330567942123371881274200511212422177),
   (1372106318229590578481314039143105569, 46038887022336206047830087088324934425936929, 1370808244013747945753439751000556577),
   (1372106318229590578480223323608351777, 45996692007541163501454819763610807780279328, 1370806976363109938592176432080749600),
   (1372106318229590541587861076096091169, 45996692008838009640882748790251776386270241, 1329269867908700395435240148732740641),
   (1372106318190904952253681089924596769, 44646451576895724618606845845807115908710433, 1330566675672024922368386107048985633),
   (1372106316991650539195968948616070177, 44646451576856389073858551770714672987112481, 41872123821119718753823563449344),
   (1330567943361311957453105252881433633, 1438757753445836954579026515488330948281377, 1330567942084686255010538800407381025),
   (1372106278615509321349180426743219233, 44646451575598919292475590664169139164185633, 1372065713796302016855411027600213025)]


theorem low_bit (a b k : ℕ) (ha : a < 32) (hk : k < 5) :
    (a + 32*b).testBit k = a.testBit k := by
  have hm : (a + 32*b) % 2^5 = a := by
    change (a + 32*b) % 32 = a
    omega
  have h := Nat.testBit_mod_two_pow (a + 32*b) 5 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < 32) (hk : 5 ≤ k) :
    (a + 32*b).testBit k = b.testBit (k-5) := by
  have hm : (a + 32*b) >>> 5 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + 32*b) / 32 = b
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-5)) hm
  simpa [Nat.testBit_shiftRight, show 5+(k-5)=k by omega,
    show k-5+5=k by omega] using h


theorem and_digit (x y : ℕ) (c d : Prop) [Decidable c] [Decidable d] :
    ((if c then 1 else 0) + 32*x) &&& ((if d then 1 else 0) + 32*y) =
    (if c ∧ d then 1 else 0) + 32*(x &&& y) := by
  have hc : (if c then 1 else 0 : ℕ) < 32 := by split <;> decide
  have hd : (if d then 1 else 0 : ℕ) < 32 := by split <;> decide
  have he : (if c ∧ d then 1 else 0 : ℕ) < 32 := by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 5
  · rw [low_bit _ _ _ hc hk, low_bit _ _ _ hd hk, low_bit _ _ _ he hk]
    by_cases h : c <;> by_cases h' : d <;> simp [h,h']
  · have hl : 5 ≤ k := by omega
    rw [high_bit _ _ _ hc hl, high_bit _ _ _ hd hl, high_bit _ _ _ he hl,
      Nat.testBit_and]

def put {n : ℕ} (f : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | j :: js => f j + 32 * put f js

def code {n : ℕ} (X : Finset (Fin n)) :=
  put (fun i => if i ∈ X then 1 else 0) (List.finRange n)

theorem code_inter {n : ℕ} (X Y : Finset (Fin n)) :
    code X &&& code Y = code (X ∩ Y) := by
  unfold code
  induction List.finRange n with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [mem_inter] at ih ⊢
    rw [and_digit, ih]

theorem put_mod {n : ℕ} (f : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    put f l % 31 = (∑ j ∈ l.toFinset, f j) % 31 := by
  induction l with
  | nil => simp [put]
  | cons j js ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hl
    have hh := ih hs
    rw [put, List.toFinset_cons, sum_insert (by simpa using hj)]
    have he : (f j + 32 * put f js) % 31 =
        (f j + put f js) % 31 := by omega
    rw [he, Nat.add_mod, hh, ← Nat.add_mod]


theorem decode {n : ℕ} (X : Finset (Fin n)) (hn : n < 31)
    (hu : (List.finRange n).Nodup) (hs : (List.finRange n).toFinset = univ) :
    code X % 31 = X.card := by
  have he : univ.filter (fun i => i ∈ X) = X := by ext; simp
  rw [code,put_mod _ _ hu,hs,← sum_filter,he]
  have hb : X.card < 31 := lt_of_le_of_lt (by simpa using card_le_univ X) hn
  simpa using Nat.mod_eq_of_lt hb

theorem row_size (X : Row) : code X % 31 = X.card :=
  decode X (by decide) (by decide +kernel) (by decide +kernel)

theorem col_size (X : Col) : code X % 31 = X.card :=
  decode X (by decide) (by decide +kernel) (by decide +kernel)

def freeCols (p : P) : Col := univ.filter (fun j => free p j)

def mates (p : P) : Row := univ.filter
  (fun q => ∀ j, free 2 j → j ∉ cols B → ¬ free p j → free q j)

def allowed (X : Row) : Row := univ.filter
  (fun q => free q 5 ∧ ∀ p ∈ X, q ∈ mates p)

def word (p : P) : Word :=
  (code (univ.erase p), code (freeCols p), code (mates p))

theorem words_ok : order.map word = keys := by decide +kernel
theorem order_ok : ∀ p : P, p ≠ 2 → p ∈ order := by decide +kernel
theorem pivot_ok : code (cols {2}) = pivot := by decide +kernel
theorem start_ok : code (univ : Row) = start := by decide +kernel
theorem fixed_ok : code (cols B) = fixed := by decide +kernel
theorem initial_ok : code (allowed {2}) = initial := by decide +kernel


abbrev Slot := Fin 66

def samples : List Pair :=
  [({0,2,12,17,19,20,24}, {1,2,8,9,13,16,22}),
   ({0,2,12,19,20,24}, {1,2,8,9,13,16,22,23}),
   ({0,2,12,19,20,24}, {1,2,8,9,13,16,22}),
   ({0,2,12,19,20,24}, {1,2,8,9,13,22,23}),
   ({0,2,12,19,20,24}, {1,2,8,13,16,22,23}),
   ({0,2,12,19,24}, {1,2,8,9,13,14,16,17,22,23}),
   ({0,2,7,9,10,24}, {1,2,4,13,14,17,19,21,23}),
   ({0,2,7,9,10,24}, {1,2,4,13,14,17,21,23}),
   ({0,2,7,9,10,24}, {1,2,13,14,17,19,21,23}),
   ({0,2,7,9,10,24}, {1,2,4,13,14,21,23}),
   ({0,2,7,9,10,24}, {1,2,13,14,17,19,23}),
   ({0,2,7,9,10,24}, {1,2,13,14,17,21,23}),
   ({0,2,7,9,10,24}, {1,2,13,14,21,23}),
   ({0,2,17,19,20,24}, {1,2,8,9,13,16,22}),
   ({0,1,2,12,14,20,21}, {2,4,7,8,9,13,23}),
   ({0,2,12,14,20,21}, {2,4,7,8,9,13,23}),
   ({0,2,12,14,20,21}, {2,4,7,9,13,23}),
   ({0,1,2,12,20,21}, {2,4,7,8,9,13,23}),
   ({0,2,12,19,20,21}, {2,4,7,9,13,22,23}),
   ({0,1,2,12,14,20}, {2,4,7,8,9,13,23}),
   ({0,2,12,14,19,20}, {2,4,7,8,9,11,13,16,23}),
   ({0,2,12,14,19,20}, {2,4,7,8,9,11,13,16}),
   ({0,2,12,14,19,20}, {2,4,7,8,9,11,13,23}),
   ({0,2,12,14,19,20}, {2,4,7,9,11,13,16,23}),
   ({0,2,12,14,19,20}, {2,4,7,9,11,13,16}),
   ({0,2,12,14,19,20}, {2,4,7,9,11,13,23}),
   ({0,2,12,14,19,20}, {2,4,7,9,13,16,23}),
   ({0,2,12,14,19,20}, {2,8,9,11,13,16,23}),
   ({0,2,10,12,16,19}, {2,4,7,8,13,14,17}),
   ({0,2,12,17,19,20}, {1,2,8,9,13,16,22}),
   ({0,2,12,19,20}, {1,2,8,9,11,13,16,22,23}),
   ({0,2,12,19,20}, {2,4,7,9,11,13,16,22,23}),
   ({0,2,12,13,15,19}, {1,2,9,14,16,17}),
   ({0,2,10,16,19,21}, {2,4,7,8,13,14,17}),
   ({0,2,13,14,18,20}, {2,7,9,11,16,19,21}),
   ({0,2,10,13,18,22}, {2,7,11,17,19,21}),
   ({0,2,4,13,14,17,18,20,23}, {2,7,9,16,19,21}),
   ({0,2,4,13,14,17,18,20}, {2,7,9,16,19,21}),
   ({0,2,4,13,14,18,20,23}, {2,7,9,16,19,21}),
   ({0,2,4,13,14,18,20}, {2,7,9,16,19,21}),
   ({0,2,4,13,14,20,23}, {2,7,9,16,19,21}),
   ({0,1,2,12,14,20,21}, {2,4,7,8,9,13}),
   ({0,1,2,10,12,16,19}, {2,4,7,8,13,17}),
   ({0,1,2,10,12,14,20,21}, {2,4,7,8,13,23}),
   ({0,1,2,10,12,20,21}, {2,4,7,8,13,23}),
   ({0,1,2,12,14,20,21}, {2,4,7,8,13,23}),
   ({0,1,2,12,14,19,20,21}, {2,4,7,9,13,23}),
   ({0,1,2,12,14,20,21}, {2,4,7,9,13,23}),
   ({0,2,12,14,19,20,21}, {2,4,7,9,13,23}),
   ({0,2,7,9,10,13,15,24}, {1,2,14,17,19,21}),
   ({0,2,7,9,10,13,15}, {1,2,14,17,19,21}),
   ({0,2,7,9,10,13,24}, {1,2,14,17,19,21}),
   ({0,2,4,13,14,15,18,20,23}, {2,9,16,19,21}),
   ({0,2,7,9,10,20,24}, {1,2,4,13,21,23}),
   ({0,2,12,13,15,19,24}, {1,2,9,14,16,17}),
   ({0,2,7,9,10,12,19}, {1,2,4,13,14,17}),
   ({0,2,7,9,10,12,24}, {1,2,4,13,14,23}),
   ({0,2,7,9,10,12,19,24}, {1,2,13,14,17,23}),
   ({0,2,7,9,10,19,24}, {1,2,13,14,17,23}),
   ({0,2,10,16,19,21,24}, {2,4,8,13,14,17}),
   ({0,2,12,17,19,20,24}, {1,2,8,13,16,22}),
   ({0,2,12,17,19,20,24}, {1,2,8,9,13,16}),
   ({0,2,12,17,19,20,24}, {1,2,8,9,13,22}),
   ({0,1,2,12,14,20,21,24}, {2,4,8,9,13,23}),
   ({0,1,2,12,14,20,21}, {2,4,8,9,13,23}),
   ({0,1,2,12,14,20,24}, {2,4,8,9,13,23})]

def sample (s : Slot) : Pair := samples.getD s.val (∅,∅)

def sampleCodes : List (ℕ × ℕ) :=
  [(1361129508288187143594563068235270357024, 41538415720299954339316374129606657),
   (1361129508288187143594563103419642445856, 41538415720299954339281189757517825),
   (1361129508288187143594563103419642445856, 41538415720299954339316374129606657),
   (1361129508288187143594563103419642445856, 1393796616446579666645936731321712351641601),
   (1361129508288187143594563103419642445856, 41538415720299954339281189758566401),
   (1361129508289425083633848483694541570080, 41538414482359915053900914858393601),
   (1393797904176725788410415407219801478692896, 1361171006058622132474526674797251788801),
   (1393797904176725788410415407219801478692896, 1361171006058622170253458537754413498369),
   (1393797904176725788410415407219801478692896, 1362500234054407048347430481857532133377),
   (1393797904176725788410415407219801478692896, 1395157745914222568516235850578277007622145),
   (1393797904176725788410415407219801478692896, 1362500234094021129604562650654304108545),
   (1393797904176725788410415407219801478692896, 1362500234054407086126362344814693842945),
   (1393797904176725788410415407219801478692896, 1395159075142218353432108754385337287966721),
   (44917272474168311675832332434130776129568, 41538415720299954339316374129606657),
   (1395157745914222568479637510371221595783168, 1393796574948730003493361911756839448477729),
   (1395157745914222568479637546400018614747136, 1393796574948730003493361911756839448477729),
   (1395157745914222568479637546400018614747136, 1393796574948730003531140879648593629151265),
   (1395157745914222568479637510371221596831744, 1393796574948730003493361911756839448477729),
   (1361171046623441340958495207390523195392, 1393796574908165184286058606937741964869665),
   (1395157745914262182560894642540018367758336, 1393796574948730003493361911756839448477729),
   (1361171006098236214912286528292792598560, 40566057147379519716316854353921),
   (1361171006098236214912286528292792598560, 44601490397101812340218816065013039866314753),
   (1361171006098236214912286528292792598560, 1393796574948730003493361911756839448477697),
   (1361171006098236214912286528292792598560, 40566057147379555745113873317889),
   (1361171006098236214912286528292792598560, 44601490397101812340218816101041836885278721),
   (1361171006098236214912286528292792598560, 1393796574948730003493361947785636467441665),
   (1361171006098236214912286528292792598560, 40566057185158487608071035027457),
   (1361171006098236214912286528292792598560, 40605671228636651885113626329089),
   (44602851568107870962352434289854491903688704, 44601490397061246284280399258400599150952481),
   (1361171046663055422215591312205904117792, 41538415720299954339316374129606657),
   (1361171046663055422215627376187295170592, 40852021333311037219123757057),
   (1361171046663055422215627376187295170592, 1237940076214897219370745857),
   (44602851526569535708153889838188497161158688, 44601490438599660765470311122681312443400193),
   (1361171046624680489923564172398066434048, 44601490397061246284280399258400599150952481),
   (1361171006058623341437275841555203096608, 40566057148523253877683865550849),
   (1362500234055646197349428998993853022240, 1329268560605333282655891400914141185),
   (1361171006058622132511420162944637337632, 43556143006446180471835203664134568706049),
   (1361171006058623341437239777573812043808, 43556143006446180471835203664134568706049),
   (1361171006058622132511456191741656301600, 43556143006446180471835203664134568706049),
   (1361171006058623341437275806370831007776, 43556143006446180471835203664134568706049),
   (1395157745914222568478493848232264250425376, 43556143006446180471835203664134568706049),
   (1395157745914222568479637510371221595783168, 45995286972009976286564798457053562460438561),
   (44602851568067306143145130949006597401116672, 44601490397101811103487702599248493653524513),
   (1395157745914222568479637510370122084155392, 1393796574948730003493361911757938960105505),
   (1395157745914222568479637510370122085203968, 1393796574948730003493361911757938960105505),
   (1395157745914222568479637510371221595783168, 1393796574948730003493361911757938960105505),
   (1361171006058622133655118330699001659392, 1393796574948730003531140879648593629151265),
   (1395157745914222568479637510371221595783168, 1393796574948730003531140879648593629151265),
   (1361171006058622133655154359496020623360, 1393796574948730003531140879648593629151265),
   (1329268561842063252423558561473232928, 1362500234054407049528022102574943469569),
   (44601491726329808125134688968855284485193760, 1362500234054407049528022102574943469569),
   (1393797904176725788409234815599084067356704, 1362500234054407049528022102574943469569),
   (1361129467683753853890427947771022540832, 43556184544821048750456231908105202466817),
   (1393796574948728765554503218032466299224096, 1395157745914223806456275135958551906746369),
   (1361129508289425082453256862977130233888, 44601490438599660765470311122681312443400193),
   (44601490397101812340219959763180794197082144, 44602851568067304905241726897322624844562433),
   (1393796574948730003494505609924593779245088, 1395157745914222568516272744066424426725377),
   (40566057148523217884071185121312, 1362500234094021167420388001758884921345),
   (1329268561842064396121691131465465888, 1362500234094021167420388001758884921345),
   (1361129508249812211302535928427432673280, 44601490438599621152559020286644569784713249),
   (1361129508288187143594563068235270357024, 41538415720299954339316374130655233),
   (1361129508288187143594563068235270357024, 44601490438599662003371390884613097141567489),
   (1361129508288187143594563068235270357024, 1393796616446579666645936732482796630573057),
   (1395157704375847700201016482127250962022400, 1393796616487104871771982940000810082238497),
   (1395157745914222568479637510371221595783168, 1393796616487104871771982940000810082238497),
   (1395157704375887314282273614296047733997568, 1393796616487104871771982940000810082238497)]

def frame (s : Slot) := sampleCodes.getD s.val (0,0)
def recorded := (List.finRange 66).map frame
def freeWords : List ℕ := [46040205616508024685547155704477108719879200,46040205616468727515768933670376140755207169,46040205615211218082865828579145165885702177,46040205574970916229966465659753970061542433,46040204287281256937186852239235703688430625,46038887022296908841746275828224304539010080,46038887021039398247064315506130047997084673,46038886980799059217279364128724996037050401,46038885693109477914685590418564815602582561,46038887022336206047830087088324934425936929,45996692007541163501454819763610807780279328,45996691967300902461853382725878508390745089,45996690679611281544044948222032288257441825,45996692008838009640882748790251776386270241,45996692008798711273022441211588021495825441,44646451535358618637658385957173517322585120,44646450247668997683545614264050675612681217,44646451576895724618606845845807115908710433,44646451576856389073858551770714672987112481,44646451575598919292475590664169139164185633,1438756425515914147565745901287827624199200,1438757754742603905740136988338193230234625,1438757754703346351175396379063999897042977,1438757753445836954579026515488330948281377,1438757713205536263457411951455767206331425]
def freeWord (p : P) := freeWords.getD p.val 0

theorem freeWord_ok : ∀ p : P, freeWord p = code (freeCols p) := by decide +kernel

def hits (p : P) (x : ℕ) := x &&& freeWord p = x
instance (p : P) (x : ℕ) : Decidable (hits p x) := by unfold hits; infer_instance

def uncovered (x y : ℕ) :=
  (hits 0 x ∨ hits 0 y) ∧ (hits 13 x ∨ hits 13 y) ∧ (x,y) ∉ recorded

instance (x y : ℕ) : Decidable (uncovered x y) := by
  unfold uncovered
  infer_instance

def rare (b : Pair) : Prop := good b ∧ uncovered (code (cols b.1)) (code (cols b.2))

def right (h x : ℕ) : List Word → ℕ → ℕ → ℕ
  | [], u, y =>
    if cheap h (u%31) ∧ finalTest h (u%31) (x%31) (y%31) ((fixed &&& x &&& y)%31) ∧
        uncovered x y
      then 1 else 0
  | w :: ws, u, y =>
    if cheap h (u%31) then
      if u &&& w.1 = u then right h x ws u y
      else right h x ws (u &&& w.1) y + right h x ws u (y &&& w.2.1)
    else 0

def left : List Word → ℕ → ℕ → ℕ → ℕ
  | [], u, x, v => right (u%31) x keys v pivot
  | w :: ws, u, x, v =>
    if cheap (u%31) (v%31) then
      left ws (u &&& w.1) x v + left ws u (x &&& w.2.1) (v &&& w.2.2)
    else 0

def route (back : List Word) : List Word → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, u, x, v => left back u x v
  | w :: ws, m, u, x, v =>
    if cheap (u%31) (v%31) then
      if m%2 = 0 then route back ws (m/2) (u &&& w.1) x v
      else route back ws (m/2) u (x &&& w.2.1) (v &&& w.2.2)
    else 0

def combine : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | n+1, f => combine n (fun k => f (2*k)) + combine n (fun k => f (2*k+1))


theorem combine_zero (n : ℕ) (f : ℕ → ℕ) (h : ∀ m < 2 ^ n, f m = 0) :
    combine n f = 0 := by
  induction n generalizing f with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [combine]
    have h₀ := ih (fun k => f (2*k)) (fun k hk => h _ (by rw [Nat.pow_succ]; omega))
    have h₁ := ih (fun k => f (2*k+1)) (fun k hk => h _ (by rw [Nat.pow_succ]; omega))
    rw [h₀,h₁]

theorem gather (front back : List Word) (u x v : ℕ) (f : ℕ → ℕ)
    (h : ∀ m < 2 ^ front.length, route back front m u x v = f m) :
    left (front ++ back) u x v = combine front.length f := by
  induction front generalizing u x v f with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append, left]
    split
    next hc =>
      rw [List.length_cons, combine]
      apply congrArg₂ Nat.add
      · apply ih
        intro m hm
        have h' := h (2*m) (by rw [List.length_cons,Nat.pow_succ]; omega)
        rw [route, ite_eq_left hc, ite_eq_left (by omega : 2*m%2=0),
          show 2*m/2=m by omega] at h'
        exact h'
      · apply ih
        intro m hm
        have h' := h (2*m+1) (by rw [List.length_cons,Nat.pow_succ]; omega)
        rw [route, ite_eq_left hc, ite_eq_right (by omega : ¬ (2*m+1)%2=0),
          show (2*m+1)/2=m by omega] at h'
        exact h'
    next hc =>
      symm
      apply combine_zero
      intro m hm
      rw [← h m hm, route, ite_eq_right hc]


theorem allowed_sub (b : Pair) (h : good b) : b.2 ⊆ allowed b.1 := by
  intro q hq
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h.2.2.1).2 q hq, ?_⟩
  intro p hp
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j hj hb hn
  rcases h.2.2.2.1 j hj with h₁ | h₂ | h₃
  · exact (hb h₁).elim
  · exact (hn ((mem_filter.mp h₂).2 p hp)).elim
  · exact (mem_filter.mp h₃).2 q hq

theorem allowed_mono {X Y : Row} (h : X ⊆ Y) : allowed Y ⊆ allowed X := by
  intro q hq
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_univ _,h₁,fun p hp => h₂ p (h hp)⟩

theorem trim (p : P) (U : Row) :
    code U &&& (word p).1 = code (U.erase p) := by
  change code U &&& code (univ.erase p) = _
  rw [code_inter]
  refine congrArg code ?_
  ext i
  simp [and_comm]

theorem add_col (p : P) (X : Row) :
    code (cols X) &&& (word p).2.1 = code (cols (insert p X)) := by
  change code (cols X) &&& code (freeCols p) = _
  rw [code_inter]
  refine congrArg code ?_
  ext i
  simp [cols,freeCols,and_comm]

theorem add_mate (p : P) (X : Row) :
    code (allowed X) &&& (word p).2.2 = code (allowed (insert p X)) := by
  change code (allowed X) &&& code (mates p) = _
  rw [code_inter]
  refine congrArg code ?_
  ext i
  simp [allowed,and_comm,and_left_comm]


theorem price_mono (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (h : cheap a b) : cheap c d := by
  unfold cheap at *
  have ha' : 500 ≤ 181*a := by
    by_contra hn
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) hb
    nlinarith only [h,hh]
  have hb' : 500 ≤ 181*b := by
    by_contra hn
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) ha
    nlinarith only [h,hh]
  have hc : 500 ≤ 181*c := ha'.trans (by omega)
  nlinarith only [h,ha',hb',hc,hac,hbd]

theorem upper_price (b : Pair) (h : good b) {U W : Row} (hx : b.1 ⊆ U) (hy : b.2 ⊆ W) :
    cheap U.card W.card := price_mono _ _ _ _
    (card_pos.mpr ⟨2,h.1⟩) (card_pos.mpr ⟨2,h.2.1⟩)
    (card_le_card hx) (card_le_card hy) h.2.2.2.2.1

def spans (l : List P) (X U : Row) : Prop :=
  ∀ p ∈ U, p ∉ X → p ∈ l

theorem starts (U : Row) : spans order {2} U := by
  intro p _ h
  exact order_ok p (fun he => h (mem_singleton.mpr he))

theorem spans_out {p : P} {l : List P} {X U : Row} (h : spans (p::l) X U) :
    spans l X (U.erase p) := by
  intro q hq hn
  obtain ⟨he,hq⟩ := mem_erase.mp hq
  exact (List.mem_cons.mp (h q hq hn)).resolve_left he

theorem spans_in {p : P} {l : List P} {X U : Row} (h : spans (p::l) X U) :
    spans l (insert p X) U := by
  intro q hq hn
  have he : q ≠ p := fun h => hn (mem_insert.mpr (.inl h))
  exact (List.mem_cons.mp (h q hq (fun h => hn (mem_insert_of_mem h)))).resolve_left he


theorem ends {X U Y : Row} (h : spans [] X U) (hy : X ⊆ Y) (hu : Y ⊆ U) :
    Y = X ∧ Y = U := by
  have he : U ⊆ X := by
    intro q hq
    by_contra ht
    exact List.not_mem_nil (h q hq ht)
  exact ⟨Subset.antisymm (hu.trans he) hy,Subset.antisymm hu (he.trans hy)⟩

theorem partition (S : Finset Pair) (r : Pair → Prop) [DecidablePred r] (a b : ℕ)
    (hl : (S.filter (fun x => ¬r x)).card ≤ a) (hr : (S.filter r).card ≤ b) :
    S.card ≤ a+b := by
  have he : S.filter (fun x => ¬r x) ∪ S.filter r = S := by
    ext x
    by_cases h : r x <;> simp [h]
  have hd : Disjoint (S.filter (fun x => ¬r x)) (S.filter r) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2 (mem_filter.mp h').2
  have hh := card_union_of_disjoint hd
  rw [he] at hh
  omega

theorem trim_iff {p : P} {U : Row} (h : code (U.erase p) = code U) :
    U.erase p = U := by
  apply eq_of_subset_of_card_le (erase_subset _ _)
  rw [← row_size U, ← row_size (U.erase p),h]

theorem singleton_price (X : Row) (S : Finset Pair) (Y U : Row)
    (ht : spans [] Y U)
    (hs : ∀ b ∈ S, rare b ∧ b.1 = X ∧ Y ⊆ b.2 ∧ b.2 ⊆ U) :
    S.card ≤ right X.card (code (cols X)) [] (code U) (code (cols Y)) := by
  by_cases hn : S.Nonempty
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨hg,hx,hl,hu⟩ := hs b hb
    obtain ⟨he,hf⟩ := ends ht hl hu
    have hc : S ⊆ {(X,Y)} := by
      intro c h
      obtain ⟨_,hx,hl,hu⟩ := hs c h
      exact mem_singleton.mpr (Prod.ext hx (ends ht hl hu).1)
    have hh := card_le_card hc
    rw [card_singleton] at hh
    have hu' := hg.2
    rw [hx,he] at hu'
    have h₁ := hg.1.2.2.2.2.1
    have h₂ := hg.1.2.2.2.2.2
    rw [hx,hf] at h₁
    rw [hx,he] at h₂
    have h₃ : U = Y := hf.symm.trans he
    rw [right,row_size,col_size,col_size,← fixed_ok,code_inter,code_inter,col_size]
    rw [h₃] at h₁ ⊢
    rw [ite_eq_left ⟨h₁,h₂,hu'⟩]
    exact hh
  · rw [eq_empty_iff_forall_notMem.mpr (show ∀ x, x ∉ S from fun x h => hn ⟨x,h⟩),card_empty]
    exact Nat.zero_le _


theorem right_sound (X : Row) (l : List P) (S : Finset Pair) (Y U : Row)
    (ht : spans l Y U)
    (hs : ∀ b ∈ S, rare b ∧ b.1 = X ∧ Y ⊆ b.2 ∧ b.2 ⊆ U) :
    S.card ≤ right X.card (code (cols X)) (l.map word) (code U) (code (cols Y)) := by
  induction l generalizing S Y U with
  | nil => exact singleton_price _ _ _ _ ht hs
  | cons p l ih =>
    rw [List.map_cons,right,row_size,trim]
    split
    next hc =>
      split
      next he =>
        have ht' := spans_out ht
        rw [trim_iff he] at ht'
        exact ih S Y U ht' hs
      next _ =>
        rw [add_col]
        apply partition S (fun b => p ∈ b.2)
        · apply ih _ _ _ (spans_out ht)
          intro b hb
          obtain ⟨hb,hp⟩ := mem_filter.mp hb
          obtain ⟨hg,hx,hl,hu⟩ := hs b hb
          exact ⟨hg,hx,hl,fun q hq => mem_erase.mpr ⟨fun he => hp (he ▸ hq),hu hq⟩⟩
        · apply ih _ _ _ (spans_in ht)
          intro b hb
          obtain ⟨hb,hp⟩ := mem_filter.mp hb
          obtain ⟨hg,hx,hl,hu⟩ := hs b hb
          exact ⟨hg,hx,insert_subset hp hl,hu⟩
    next hc =>
      have he : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hg,hx,_,hu⟩ := hs b hb
        exact hc (upper_price b hg.1 (show b.1 ⊆ X from fun _ h => hx ▸ h) hu)
      rw [he,card_empty]


theorem left_sound (l : List P) (S : Finset Pair) (X U : Row)
    (ht : spans l X U)
    (hs : ∀ b ∈ S, rare b ∧ X ⊆ b.1 ∧ b.1 ⊆ U) :
    S.card ≤ left (l.map word) (code U) (code (cols X)) (code (allowed X)) := by
  induction l generalizing S X U with
  | nil =>
    rw [List.map_nil,left,row_size,← words_ok,← pivot_ok]
    by_cases hn : S.Nonempty
    · obtain ⟨b,hb⟩ := hn
      obtain ⟨_,hl,hu⟩ := hs b hb
      obtain ⟨he,hf⟩ := ends ht hl hu
      rw [show U = X from hf.symm.trans he]
      apply right_sound _ _ _ _ _ (starts _)
      intro c hc
      obtain ⟨hg,hl,hu⟩ := hs c hc
      exact ⟨hg,(ends ht hl hu).1,singleton_subset_iff.mpr hg.1.2.1,
        (allowed_sub c hg.1).trans (allowed_mono hl)⟩
    · rw [eq_empty_iff_forall_notMem.mpr (show ∀ x, x ∉ S from fun x h => hn ⟨x,h⟩),card_empty]
      exact Nat.zero_le _
  | cons p l ih =>
    rw [List.map_cons,left,row_size,row_size]
    split
    next _ =>
      rw [trim,add_col,add_mate]
      apply partition S (fun b => p ∈ b.1)
      · apply ih _ _ _ (spans_out ht)
        intro b hb
        obtain ⟨hb,hp⟩ := mem_filter.mp hb
        obtain ⟨hg,hl,hu⟩ := hs b hb
        exact ⟨hg,hl,fun q hq => mem_erase.mpr ⟨fun he => hp (he ▸ hq),hu hq⟩⟩
      · apply ih _ _ _ (spans_in ht)
        intro b hb
        obtain ⟨hb,hp⟩ := mem_filter.mp hb
        obtain ⟨hg,hl,hu⟩ := hs b hb
        exact ⟨hg,insert_subset hp hl,hu⟩
    next hc =>
      have he : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hg,hl,hu⟩ := hs b hb
        exact hc (upper_price b hg.1 hu ((allowed_sub b hg.1).trans (allowed_mono hl)))
      rw [he,card_empty]

def result (_ : ℕ) := 0

def verify (m : ℕ) := decide
  (route (keys.drop 8) (keys.take 8) m start pivot initial = result m)

def part0 : List ℕ := [0,1]
theorem part0_ok : part0.all verify = true := by decide +kernel

def part1 : List ℕ := [2]
theorem part1_ok : part1.all verify = true := by decide +kernel

def part2 : List ℕ := [3]
theorem part2_ok : part2.all verify = true := by decide +kernel

def part3 : List ℕ := [4]
theorem part3_ok : part3.all verify = true := by decide +kernel

def part4 : List ℕ := [5]
theorem part4_ok : part4.all verify = true := by decide +kernel

def part5 : List ℕ := [6]
theorem part5_ok : part5.all verify = true := by decide +kernel

def part6 : List ℕ := [7,8]
theorem part6_ok : part6.all verify = true := by decide +kernel

def part7 : List ℕ := [9]
theorem part7_ok : part7.all verify = true := by decide +kernel

def part8 : List ℕ := [10]
theorem part8_ok : part8.all verify = true := by decide +kernel

def part9 : List ℕ := [11]
theorem part9_ok : part9.all verify = true := by decide +kernel

def part10 : List ℕ := [12,13]
theorem part10_ok : part10.all verify = true := by decide +kernel

def part11 : List ℕ := [14]
theorem part11_ok : part11.all verify = true := by decide +kernel

def part12 : List ℕ := [15,16,17,18,19]
theorem part12_ok : part12.all verify = true := by decide +kernel

def part13 : List ℕ := [20]
theorem part13_ok : part13.all verify = true := by decide +kernel

def part14 : List ℕ := [21,22,23]
theorem part14_ok : part14.all verify = true := by decide +kernel

def part15 : List ℕ := [24,25,26,27,28,29,30,31]
theorem part15_ok : part15.all verify = true := by decide +kernel

def part16 : List ℕ := [32,33,34]
theorem part16_ok : part16.all verify = true := by decide +kernel

def part17 : List ℕ := [35,36,37,38,39,40,41]
theorem part17_ok : part17.all verify = true := by decide +kernel

def part18 : List ℕ := [42,43,44,45,46,47,48,49,50,51,52]
theorem part18_ok : part18.all verify = true := by decide +kernel

def part19 : List ℕ := [53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68]
theorem part19_ok : part19.all verify = true := by decide +kernel

def part20 : List ℕ := [69,70,71,72,73,74,75,76,77]
theorem part20_ok : part20.all verify = true := by decide +kernel

def part21 : List ℕ := [78,79,80,81,82,83]
theorem part21_ok : part21.all verify = true := by decide +kernel

def part22 : List ℕ := [84,85,86,87,88]
theorem part22_ok : part22.all verify = true := by decide +kernel

def part23 : List ℕ := [89,90,91,92,93,94,95,96,97,98,99]
theorem part23_ok : part23.all verify = true := by decide +kernel

def part24 : List ℕ := [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
theorem part24_ok : part24.all verify = true := by decide +kernel

def part25 : List ℕ := [128,129]
theorem part25_ok : part25.all verify = true := by decide +kernel

def part26 : List ℕ := [130]
theorem part26_ok : part26.all verify = true := by decide +kernel

def part27 : List ℕ := [131,132]
theorem part27_ok : part27.all verify = true := by decide +kernel

def part28 : List ℕ := [133,134,135,136]
theorem part28_ok : part28.all verify = true := by decide +kernel

def part29 : List ℕ := [137,138]
theorem part29_ok : part29.all verify = true := by decide +kernel

def part30 : List ℕ := [139,140,141,142,143,144]
theorem part30_ok : part30.all verify = true := by decide +kernel

def part31 : List ℕ := [145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160]
theorem part31_ok : part31.all verify = true := by decide +kernel

def part32 : List ℕ := [161,162]
theorem part32_ok : part32.all verify = true := by decide +kernel

def part33 : List ℕ := [163,164,165,166]
theorem part33_ok : part33.all verify = true := by decide +kernel

def part34 : List ℕ := [167,168,169,170,171,172,173,174]
theorem part34_ok : part34.all verify = true := by decide +kernel

def part35 : List ℕ := [175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196]
theorem part35_ok : part35.all verify = true := by decide +kernel

def part36 : List ℕ := [197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226]
theorem part36_ok : part36.all verify = true := by decide +kernel

def part37 : List ℕ := [227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246]
theorem part37_ok : part37.all verify = true := by decide +kernel

def part38 : List ℕ := [247,248,249,250,251,252,253,254,255]
theorem part38_ok : part38.all verify = true := by decide +kernel

def groups := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21 ++ part22 ++ part23 ++ part24 ++ part25 ++ part26 ++ part27 ++ part28 ++ part29 ++ part30 ++ part31 ++ part32 ++ part33 ++ part34 ++ part35 ++ part36 ++ part37 ++ part38

theorem groups_ok : groups.all verify = true := by
  simp only [groups, List.all_append, Bool.and_true,
    part0_ok,
    part1_ok,
    part2_ok,
    part3_ok,
    part4_ok,
    part5_ok,
    part6_ok,
    part7_ok,
    part8_ok,
    part9_ok,
    part10_ok,
    part11_ok,
    part12_ok,
    part13_ok,
    part14_ok,
    part15_ok,
    part16_ok,
    part17_ok,
    part18_ok,
    part19_ok,
    part20_ok,
    part21_ok,
    part22_ok,
    part23_ok,
    part24_ok,
    part25_ok,
    part26_ok,
    part27_ok,
    part28_ok,
    part29_ok,
    part30_ok,
    part31_ok,
    part32_ok,
    part33_ok,
    part34_ok,
    part35_ok,
    part36_ok,
    part37_ok,
    part38_ok]

theorem groups_full : ∀ i : Fin 256, i.val ∈ groups := by decide +kernel

theorem certificate : left keys start pivot initial = 0 := by
  have h : ∀ m < 2 ^ (keys.take 8).length,
      route (keys.drop 8) (keys.take 8) m start pivot initial = result m := by
    intro m hm
    have hm' : m < 256 := hm
    exact of_decide_eq_true ((List.all_eq_true.mp groups_ok) m (groups_full ⟨m, hm'⟩))
  have hc := gather _ _ _ _ _ _ h
  rw [List.take_append_drop] at hc
  rw [hc]
  decide +kernel


theorem frame_ok : ∀ s : Slot, ∀ p : P,
    (p ∈ (sample s).1 ↔ hits p (frame s).1) ∧
    (p ∈ (sample s).2 ↔ hits p (frame s).2) := by decide +kernel

theorem hits_iff {X : Row} (hc : closed X) (p : P) :
    hits p (code (cols X)) ↔ p ∈ X := by
  unfold hits
  rw [freeWord_ok,code_inter]
  constructor
  · intro h
    have hu : cols X ∩ freeCols p = cols X := by
      apply eq_of_subset_of_card_le (fun _ hj => (mem_inter.mp hj).1)
      rw [← col_size,← col_size,h]
    apply hc
    intro j hj
    have hh : j ∈ cols X ∩ freeCols p := by rw [hu]; exact hj
    exact (mem_filter.mp (mem_inter.mp hh).2).2
  · intro hp
    have hu : cols X ⊆ freeCols p :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2 p hp⟩
    apply congrArg code
    exact Subset.antisymm (fun _ hj => (mem_inter.mp hj).1) (fun _ hj => mem_inter.mpr ⟨hj,hu hj⟩)


theorem no_rare (b : Pair) (hr : rare b) : False := by
  have hh : ∀ c ∈ ({b} : Finset Pair), rare c ∧ ({2} : Row) ⊆ c.1 ∧ c.1 ⊆ (univ : Row) := by
    intro c hc
    rw [mem_singleton.mp hc]
    exact ⟨hr,singleton_subset_iff.mpr hr.1.1,subset_univ _⟩
  have hs := left_sound _ {b} _ _ (starts _) hh
  rw [words_ok,start_ok,pivot_ok,initial_ok,certificate,card_singleton] at hs
  exact Nat.not_succ_le_zero _ hs

theorem classify (X Y : Row) (hx : closed X) (hy : closed Y)
    (h₀ : 0 ∈ X ∨ 0 ∈ Y) (h₁ : 13 ∈ X ∨ 13 ∈ Y)
    (h : good (X,Y)) : ∃ s : Slot, sample s = (X,Y) := by
  have hmem : (code (cols X),code (cols Y)) ∈ recorded := by
    by_contra hn
    refine no_rare (X,Y) ⟨h,?_⟩
    change uncovered (code (cols X)) (code (cols Y))
    unfold uncovered
    rw [hits_iff hx, hits_iff hy, hits_iff hx, hits_iff hy]
    exact ⟨h₀,h₁,hn⟩
  change (code (cols X),code (cols Y)) ∈ (List.finRange 66).map frame at hmem
  obtain ⟨s,_,he⟩ := List.mem_map.mp hmem
  change frame s = (code (cols X),code (cols Y)) at he
  have hh := frame_ok s
  rw [he] at hh
  refine ⟨s,Prod.ext ?_ ?_⟩
  · ext p
    exact (hh p).1.trans (hits_iff hx p)
  · ext p
    exact (hh p).2.trans (hits_iff hy p)

end TwinPoints

/- 45 integer dual certificates are verified together.
Each 12-bit digit contains one price.  The 31 numbers assigned to a
row consist of its 30 cell prices followed by its independent row price.
One common branch-and-bound proof controls all digit positions. -/
namespace Channel
open Finset
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev P := Fin 25
abbrev J := Fin 30
abbrev Row := Finset P
abbrev Col := Finset J

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (i : P) (j : J) : Prop := (table.getD i.val 0).testBit j.val = false

instance (i : P) (j : J) : Decidable (free i j) := by
  unfold free
  infer_instance


abbrev L := Fin 31
def extended (p : P) (j : L) : Prop := (table.getD p.val 0).testBit j.val = false
instance (p : P) (j : L) : Decidable (extended p j) := by
  unfold extended
  infer_instance

def amount : List (List ℕ) :=
  [[0,10546045405375649181500255882091702947811999830464943051390777019695364742669218388486235287343516052857964676398942441730250712361051844517810031975586997469184,0,0,5273023121758576834207241854744027123241635718372185099188418873958387863215137527252868040097501862562352424914128345581323091767153197066374523120070711865349,0,0,4393685289371255925803594083942236033455212867396609827498056261037321402554611495251195962681926939393612638521156161152071537835133227230186658496892574396423,0,576244660636570166904002247593436673529829037704090422606227923437788504130611942923607963566541445327335581808006797045165492468177711977845399335469069,0,0,0,879123569459585378712633592121242579030834298046270605835042255445721936013252666294077696004068504910024569824355347384914605180384718711478010163969824686091,3307700939720182954119670447076211937542376041625770630713745116580467119198422687879918776075503047806322689845618515378176,0,0,6151931747220512157035677252932616601989835656007583218734346567479744711694689646983484309771184510262630181900332183200007475120771020428014787398765497053194,3516278338474159927749480038735456431480157092201316282880726006491114618690930578915629232975402965634672743477634878233267108328425487553790313000135997562889,2574299122548983979998415136078017894376385988289227729404650513832735790097706733372062417396166241018031671266004820379006208705770010265854765372551462912,0,8789729829016608495373544420023810142693120486547376465584056148599666403097199621959776851668054202723482829981580172458911679756262007810761978034083453730816,14062109323633075675398180202998449471536742430291668099576793832449785452101621892950308742226086131224174594667280926704095734080220832043163355578269836554246,0,5274095798716053392397005833382774578697431311238626631881220610183292911218216738866977346706389118926810914171528048974931792293434239544744992131477961461765,0,1861070675580737154222134561722859313559120459668231406280248237241283799462327726325104235569535014628200596908143714107556081138120261632,4394543808175069768816635406047921592243111521079855200100384530400412901456585515528716185826132067075338033720876047310853930308157055560029404600067923439627,0,10546046138794186998655827775012797456130627409802351767826398243474975741334208020502722761680450547356452402424695605679909430654083928380598203701701380206607,0],
   [1758675350554710577119071353131654719019141061086682990175279433323344520873574478152461436482978029318076359486484199151648014629738678477963107688887751802880,0,5272808544431868414122145828655656940008531081994460208509015180446170171194776196362482348400966194346995130671633539220853623280676247507174933522194416820229,314283895868249135799475806516041331098229896322061004673311733678771908870995591131461419836679352309636262357655197226961020537662132116428080443039750,9667566406101570758128130281235970879789614990549473374272792302332145231776383472327666323214464377407633580327717989305360273558696005515572543299527876075531,1757817250847194252428989899865750124613109997663366113915029698368282647993261080156763557607616169096892115302338076632625679893711262409866797483551948275712,0,7031054897558204798774687158594792801769012165394438903541519426345324127801150946063257220073344180889888578797567239683998998981273840805515904134812325146632,576231855232400372767706013477805907490671329765392161705925101386619566642287702826236058722286826629573833352999674482104224376881766432791143716507650,558257589868777159897219386252528170295176915094931027954567362844927796704675349459602980373326853105469643117110873988733056083919130624,879552200306559051337073140640303445185545542447919282344982192369939690479092579998603845378763777097560721076757166397835220395173371682330842915667078823944,0,7908890846011532440859336534375876367229457958636710748422976205104202994053740001928336633188689069888985829910015708580883912497304993694779521575128567672839,7909748578958615967107175864343522034343695104453442039832205052078053503316651104832870971472248158027292675826140699315487884553746874836072247537510658342912,261986344378994624645909601473005143230528118131372471520920983873928467108978418558783051222942380431203188273345143395734918894372776115542812683964423,4394543493840030289493867908653318312787744000121103245036125917087612959292897800344228997099923493936839807511701446697438949516291167065597134636789589360647,0,2636725876270791375214387672187427902137846944997372939431079902723238950671391960268919778179540900394162759908222378334726604372687982270828594390379396071424,6152574902892058957053645333449158603152138524679589115104228861217055642401092575711843030233367956274071701926173082377111881218128885564500020081379491446784,2788824049428065531731255887737112146061571414057052964242318562683742426371561656282098354821975891612871742839291912746273316722085434384757069778098585600,6152146219798727356511010054302446658279166665196032002945341576306299369155628608156808056678700728423600757203010467521627345909307713532056224928407478108168,0,3515205818524330563109728214708201872181493003756941305802072943096989036201039583984334546715289350220933070027956668567212990616349205687908815552174165590021,7909534054031736885553582679943534497998961802285689297231011665520150951842515357073997023435839193957485610681766250563766019755572133729676958057941834924032,6152575007653351337574700657727690862223375609047371555633141955779071496349039776737616439672732322425289746137211321002197941022122022194288621530400035987460,0,261884050922496195485196071679091537827512242474406244532816984678726062254538357434675787454225763761752059262458784128367882280260003828019794804744197,5274310323745241533855271197790789327766149040381496393123915924218269672507588723775330445648553513738015236821459852126479169539063029444537403548258216742921,89531751472761650255410214603936287983400984703634862881592762926986283606124488583046824487176402597102917999496693570669905295982415170004691480583,5273237751357229029518009520343008026945849381054830778723349494084195616574302882176166979852109485696251938195783562500181791083972915616819484207190124814344,9907893348170873785206756708081149536039404037551102043173719763608280245020958590899306606929065614263614177923416067181860926834470738198528],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [4394329073623299984250731362155607184371200514482076949626577886125454064592170443994890116023978495921737980667480470408309620555918067299180391353337524527108,4394757914044017625541566366003759261482947002628756533142027348611399340298478264677240924554522879955710291005667219344401449851365671697301348808985292095497,5273452119250865710303111547003973624592197914859249084831113014732506132901124714404156914322866213456252701376032825717271371116884483572493227224653598056456,0,0,11424739872581650181844809333404087042874359336613980359513825104801856196227643020382838610171084936954202360041246538734234730702837771986066272134030495330309,0,12304506859635183967059332277228896638534707031948730028695636633092297177417468545108018629178466427409201304350837780163527295729682301357766223960430197391374,0,11425812549551919660260051157188289399497389044841424400194365037526337884426009468861868022674297298327628832620789396970070289572326697806671872947385245130755,0,0,5273452119225276735912624220909682602582087849884174921978626761075244196906080018132353180504856786922218527237196649231759544216981788268187275861012433096712,0,7910178100282943221018464940391357305209800674730554403161681389254249365306360341336177584747748858355974130514997758296845337034247593821744885969505853935625,0,0,4394972491332341021642365119544501175502923258924160354265177300130667371974735622858635768453415125729239540490695446973861359539436750862640374760525533327369,0,0,0,2636082720573680570983048597609784594025395034155242324208112488539046393344220638325312101222106350941527664151893504552911128768920094498189424788962375933962,157122755424037690742393825554948965884540637437870839196904466760888786818105013363443707235830505415937599439864758187607883254287370536374541742002179,0,0,0,7910821413205102908830226496916291615709944751399141117872436085931082031566278300719142602895495900138529176312314317314591762614397237436998980295735086436356,0,0,0,0],
   [366683700225171523565463526203808491545005040694676824008096156395287006520364109353696236316774774273277639761908498007303386281567942251379809008521221,104838037444597447957696213058007957842085701916756678092677378685213900149658468443931544410791135945224564286049422671019728519913163880040034050514950,0,0,0,419147456725943337190652216453994761320025096753442609233288165950502448897830825023645238739361859956968403647645843222564410048755782244507387496042508,0,4394114182025513596987830209236004341672730264023296233714945507575346428959668902649105147581874392893064008600054660605354563918269297876756217869400767725568,0,0,9667566091715418892841855096438384695893931505121023282833660216509502443840648167595654794867301031992489696367912950729081150963149764056579746890798923264003,0,0,471496145575152736190753255042913314569321495923361823836832078739791101541614591227055064126131326458114576273966903550050877489635753889498471516381194,0,7909963470581985084502061943168466632507782146700495564400682047423639268527766308839903826493087530263193569206839630812258737785545262446578289703796097441798,0,6152360639900390021622986390987943828578730977505554876682771600548328940733374892427010726632564259850715008821520591181270877783411282668374409596741619822600,785805589838869700616059079307888161930961023617870772384996497620540436731060524524068708085338105453638748558744896818320135246893259896658986881048592,0,879766882368961502399750808296708095866887249983882903655774858908081677837038992113741687402700222376072215451476312193862509643347358799179516709449737719812,523806455655303774319022962056536141072836063385593818909312075300658836344742737512679826218868680036455150448771961345230331501721817943740805774577670,7032127522179804163045636175610887172078594776833322824028775368365995652021283234756650417383320426998635656674522144140388553536532823481661263959717023088643,0,0,0,4395187068620676908548278964394845932936608913646030736081260175446434177942500200620297260548209554786973961283279175600212238450909511725525055520568124657671,17577314618350953715623654122144470130830236368089942154542009307106503705217268055719295989269783294979579306791226710011670032753710477773574248921455912837128,0,13183629748076007782180187178247560637148068934722252742264612476672110649841592465134703256020650750425054506907258710654823703818225859285118548549848891699206,9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696],
   [0,6152360954209828034223068171989687209427882837003353039518854279543845341157475816867559427905823848944758018913115850872077170770264837041981777247689433448459,0,0,0,11426241966140531021808344062865465680265397703028675618770603044427178806473061432530947464067280128054268906028700487670287542191519087312904490393609927991310,0,8789730352848653126594702248596969087878289563442985257557392730381271175113003382840950757132631813715842363993982093252319280542462929733609552957097608511499,0,0,0,0,0,0,12304506702499620008721370291147653385809507263185716768938036685040750683299435891454240338044577418572874931980906824012067496571829931172970642771670042976266,0,0,0,5273237646736596399750524057669313077007852975453788930102756580882381217950311776128552126127121285534027371844936823536853426161947856635067315905518435844104,0,0,0,11425598181824528579823175973799062507660587667947791638250709527077983371305926262146977867145870373970728468188520289113323052442538173867671907781107075035146,0,0,7909319738640232364282290193942257743411175478614029041128183329368359882438663007345826492146315066373867399299035193815832169438781824117196700479906987929602,0,0,0,0,0],
   [7031913311613544160050264134973820417101095154738215327299197985870717283301350787753031112433428646084051774407317911207096840476474733230740588952164877008914,0,0,0,0,0,0,11425812340042130953383321858531147493925117405322016259354279952024767074254017704365259141152487270285881376549214832028829753069055017809616198399923635380229,0,14940374636160086481354385861926214873092253133223689087704580336934673750559817551488231962604108230092416015994070062043798581742667942341775087740273528197130,0,0,0,4394543912846852247056570183353108878356276263649711793693598971442875812157509092526556191325317438484849177592069602081559658823594010127705326583559042932750,0,0,0,7031698734261249897991409790789483023175687600287639700659469023644503716272975145483069655926032452833659963124555415293075768979050080355730116224798420951053,0,0,0,6153218844484275742121991103857198260582189006160236056427750048417823849617133158018874803574638012494473560503154377955706346762220667744907981488806688747531,0,0,0,6152360639862014362882479404821131885024923870037368416292666247409861458135548955855517415040368512362194977809577701597494296959372504845120793997125900849152,0,0,0,0,0],
   [5273881011969084893633798245115814111420730604922366584394858837647931551388501175532422112432442731027369789814828766801844351641375914757323948797684590071814,879552409790765030367509157425380931905513875125566326403739353193121324071968593795285773271788147916766682482580034971724990498056210193529619440150543089673,0,3515420448238075393882555427274569695110016644396242067306603985623320017227081540292548275792623122923866047090030392281858587466507854775391859772159736967178,3515419976818671755723758210471695858238261626429809788839010428238973726384581363936652078537700036076923974347223035117772604372394248332549889931170732331013,4393470711993375805766666855644897151769123015933926126787978764994776298443439743039327015193852163278712441724944656436373089858514157242857162012824275267586,0,186207073328770652541847124072758828898606352817966510371299197684699830287696019806537275577420117259219076538674567057662238418383405056,4394543650950024005458797092156637546939926514601688754091146922815813587325336959596423615158295131663789086115605885130522500291971099304545118274295412342795,879766725131113453572086150783245678705189039126414343279530743966863287511338404335364366561403368032638614348878083938172988139812805741693344315341522599936,0,8788657728239818585285195978604743001083821936674034378584538661225543559939879366661293290822561373307247769682961603263647498760948557911824608782569823043590,878694100496718049615593222240189093758284400338325389499584408079864871968205789335663708328740284466312296181633630177203953094346038208764447234113885175808,879123307498814363843872508972747437292185309322070872086288695848673205604160844823096567175707062062407525177075800655087915212888746886797297974009774755843,4394972700803775928115046114846420128589683811583493913637462339433348780842546622047571336744053628512446332806030950707047468897373097680678464166397474807816,1758031775774088940439642429492939724094815116379040455457131321538298208595346262057855536710081810393925773720115824778626867825237271070464257846056358772737,4394328602191106551425362095006774047568262516939727754516490544197419843326970106748852486242567369920979987858709884259672585983595033286194210220875364433920,44378961217422184530093562980911911127087056539044357809907056120874898462011985528211267448052017931320195087566247972414452400128,7031054583261553469760060567178835072833124702229425749884414162173872699736582292734352652372192375101870112551972450903037523720794225043809861055746049855494,0,3516064180192608543521573778775900994493221979269521504120676512027382656104765508641785832575334432329010780502411908368505511102519627924826662928954744152074,12303648602753731143989632493180984187102123032625732553520618564394892296104799728604791476662109020107252716908048579594728401397798995689768451117639970881543,1757388200993436087035366831701943421369432173921452387895965380735487618421453899126230518892682323499989139006884464194316673493932719158683881785536152600576,0,1757602987868302623144177656258503054729122717798478644651083177703986016227991887985686684085236923510047941966891258117281692053989235372183422554780536414212,2636082772973500538934625188129230357261124384934891115648518279806796591265344770198493174972044137756960853580342814005058658590099812393113624656077031235592,0,2636296826417033212108317909410970019208667310577633101002393104093857990061573223006746851976539623559255231332754318512140708546022991081244457086802072698880,13183844220539139729732466409787769070573742965888323459850379788382701132090740629900276263502789137132194538412392778747048983256502727418803545814182010040326,879766725131113452810871043893048370379462092429546447695658942606181374792667396359840770463173324460323825450613420330100769320665556534073739866444803342336,4395186963872180574569474022736009749545289116976255381749040967150612739108486911238307779416340462287856574204443418166318727964279188238371576784822187614213],
   [1302812996989242754702121067550577837901370846807062339544834423716514232876003772024371226067968844640360474708685517747712291223495507968,471483343284346587857079094737455193814065219801821087931316289439054207633911625228011917498465919761024189965675789937218388023934635812995012398993417,8789301093459511028811397653504174728887101814677027470664113165214961567961480783779321832215459038793075903543760232579903478203804101590579694599288714706950,0,429102330301346706589531213237151444137871918003168260396580820632330879914882344274473249357687710292784211409698908682850370172179748707509542526019190789,1302676781261680569074461502557863803365502069085315021940010934257858761733384375302887985853129971811790053443427416143473336248784912384,7030840320193151951153767531693275037968294792076795310124071842414975687318016143062130099563413365223480688092414071916685365659589981455139899664828024778756,0,7909320157710959628036025051680237260263499471614766269748061389461542179617544373233030577630497150531582521779689901089481281200242333876153223089747348451334,7909963103885495050185991141029684469941084563071878674069664791127797154616389816721094018338296172127725371115812989613624442222728033876308178960531958300672,7031483528417971399245502352786870753244470800214082705580413382537075496156488242134381414079931932782591048474871355977680859823197470122240809091716521934857,0,5272808387360253483980921482874080539066705076152064722711912354540690553922074825410129728231647941742354858813251983096666468688001945112907568089192399380482,181787326656079066653594611568327394852116358736685559881032544942581980082522507749615484475576966564598958343477555417131535449456640,7031269370110840400534391401028928942995244229893812326428730527028126576078883828577195103725100241403478559634787652582291664783336153165564341669438452424710,0,8789086673345071052218741965841899674326367451765995661684928755820138130714098504657626420502038748521094363129217428348005647774442875277586886363291217575942,4394114391535299187451586762905658350766381042403583110516375638914744168664071964025188576793330772001939595790155097007244996396341500258993965644467402711042,3049513058517320347026898134184324968522372449049980416013745217466670805570589305264075152385021986940397061329668614781363216072166885818368,5273451752541582753477358003919863232065756425783963662425830402835529248230873143936370804742099626530441091664577579651514705146569234199264156537006598389760,2637155292757093673045791303289021695149537225798137913762504740966135596642688749371570921024670701754066562733492751847106786838518835470513816056653120819201,419109087319846795148497211095025001829034268073740633056385130140254735060437828640669671039628883446499357388430047955328444385580687073680009027678211,471470559731654128103673939396777306687393353846296908502653304941473876380122558552346882195550986077364364523756859090391842110928258733313165457633284,1488747527966930688907239267520184742193563031040710401569831851607683803540483478006292916866235675023149626716933500913758237349206032384,0,2637155449969368359272441848921809873789501897720379302411041865155887080077881170748672549870402268608021322758611821669497732058441727960783937457863841058825,0,8789944720601630051289726307427027835092859604948421258124867234940378794895126087031457680814736445946590706301980499159058821247881356869296683246376951250954,115126970122123563326368765978940334767641436481050888595865416224883808414480181274193506053738397591678240338344490377193330311152564217803981250574,7910607097660161316940709639249089309653832163264637503088025887311785645198738070630858292541621925657527317002898465332528419179300770720251918585348193546248,136315557218856131273871256796558311656160402894034571264898472858795989306973619284989276738102958343966241763900741974329553424744448],
   [21856813842716376290443503721013269495947079535999464116795857125855193733107649344754637666273645804185753329836847288466692177506111273895460864,366709273593104579677523758950980911965382514656951174773583842830194551261592295544429063871809187047864697633160669425879645489116515578993978160209928,8789730248125692689660502784126172641689863328009311537315958983161020824523973627357537068171010854898361895009335623384672627810449631963493716681173783040008,7909749259977346304064540396304002371844466757367622086104182024434634056071958983998700057666838611072183196976008762099584327969079313530418670188527068696591,0,6251121162407139265103030235694957359306374816079638789701285655722683307412637463548638653132239811950265643440316816797537309068685865289515008,8789086673268335353389303502344462874663998130015879327401033247276684871486631650902934124710077473118701346573376331152425269454263969951888953206543749246980,4394972281771389969388858227972322020366262944131798624027790373579422020868216508528457182095062194632782528161946277340150552863619117481215655259288257966081,0,7909748578958625330828535527986219349310947578955814490628794984286947978027883784270749189688872918648900339836113504018101748863698326678676635666142361325568,5273237227755375905098290313951128735420216533448302790877527611978422122417397768681949224406566492393986323787675059576052487450482033081615781230037199507467,879552252642417512479451411272239070721478338969538088988051015347956740873230076705342854004687177304323612122175680311355957712169202165566906633276138471429,0,6248834353566359619827973561896903843902034821432262497772000046629802302049367883013429877248389876794427620695375402720685646419516531400507392,8788013891626280271934759986832192161352319045318914971935432546820972551619618116017562136744832332004732276345445383742350612710538620423599605639426535874570,5272593757608139241015317580643981815353056573183343323047043119693464988685252957548711668369669549827195901815076180125728751656380101151645917006862596714502,0,1758246667371847225866006182103890624101080962797447271295852517632032687961819153065967117204907426094520014575994105836114239983346300539217874588242389499904,21858337017349281579905691264949619576479733933269932536382385685326550428656989628258310308956737392189867701629585924477093524863850048804356096,10545830880448816922366236368095984722077201759108189060466483816486564436026400488960041224352017752285705250071160228396586328129478286375117682313271091134464,0,576244651278183826735528466061138366250627881850211286899691693245437170060703957598115461414880563118346306559089309756590406137977023079659663676960781,419032357856892442274227498264659209895908099864747368077699543280521177629079203999063996854123198819295835651738459734826129746053207563117551618621442,21852240782838199264202247538904576015075713270343477169046239348351242179152669437842166152440708837139357427168052379418564484241883863829184512,1758246667371859715908790378137958102215740520744855645884840132234416983231840309001900565211784195952721946085238378642784372928180267497520800635319463464966,2637155292769870987575239520850825851778414676730666517226401798077623981987561858371199500621572811081312583208790186177568195321996559621904174540300289589253,0,8788657518678858174647395741811637652250894851070159689442364076995068724047628021013487382675409033352582681257245524903900768381452449699489850434844115349505,166242482412079374657241449051536694982201343677590928403464714481678199435781329511642213783980323915123747615497697974550282207594486521797653078023,3516492758524666492509792340207675894286816789813163763606768889942307932518797056046873301334660536004966931668186326576606994834006016147055070039750565969922,15610267042864295137489715444488191473228220361291965981935353775733485936916857505948053343347435535544065358037090436377395784749309096097742848],
   [0,3514991136461896893036511501927692763726730203205835787493069625445831125249554336389217664710609079299905223858082039353741855606465936055269939160598817284098,214682049631383841988964528516493913930454483267600312130559778681546606402799351730270255453394614839556723137575002677839540199391948409790563973987303424,214629726531505975610873525460452824752172100634299924584849255246437878741108163744513859199039160081949896499952282260526569665560533231661043778267930629,314335026984704132180461959141480092904851606662485797761826167634447035325991177375286977853152209424368680198011384630294707510751949374812791286812676,2636297245474986293747286643533226717010330537271628643215988071187431247815909177917485745026117371393773236787281356058141948796732567486971247632839866343432,6152575164827262858156118330606333385456221371409995215940118945202055575028963723988300604390233866251798081804279552129708231074156724178146838191732405862406,12786682824426244230538615283444027800855660468689596035770298915169706052683058081816212105947189415493796561255543160851813079929666647988851703808,0,314335023862955581546477772341466583004904152711938561544421028595565152862818096035255009013167650910396148624605979896709189949763834949979187959566340,6860241405689999539746464750197895527512334018691201583484082770330129363399156065714793539148302885809556875867228619060804107822501579456512,0,5273666329842711567466200538661454490367448072636407853155807912031199575076310473697773835519302532401248881685976204070029741165746871171564341221817636098048,5272594124330208884476596902393736154807750702255200920289871382351909294099330354721821514176618217192947728458339470127781973504192045619993379112979926118408,209497011392347280944813066126000941659904266512837913921595206878063680074075106327642060672346643718727686577607295635913532526265053326899357056770052,1758246300700958660558685245326202402766205460226675399688170632680234008415825082707186725545587164142324950917906862338938617253694116005777335247857539624963,3514776611522240490857979780860280088467782209571688019060648910904595396775895975171273913612198115867436408048337023893189672527983842474108743575365973213193,52374249726339200364699539799137210899431226878339861344345685724376978516232629151693692969830513555475150963340463667288974456841220234566565091090435,7030840215470216488207598226574231968354338644172025846561032985229628004791617267354002855175012002200973712036857737941278456202873968385669745745399348477957,0,214577365062221252406077965692850615051060817783159426029623119362055535704847520057207826571420675405974156531267457272985126275864464025592878793362518021,3515634658893870258666682796410023614315632637602009571822809682928129657994402224551927466376012159350051451927957245129793885012793147625343426584995719835653,0,10546903767069500526036290599769937053616366229239327810672592058016444764228611262941111487709344562084212387912919497475006519912189199715263450248915693096966,3515420238741067120235242547855361246768290157812677621588103033753228279836638640990018621529149144269843303632535117243180212767100367277750718353550570721285,372232281688010735535410772659677854888402614007896512196078791133698220837851492800461025196364241163789362990958903157383590280412790784,2637369817735119479799365342835489922036712063230325572891843493563235067408103398477237117270023281407374182242720797855491768031332880254150046740398188027911,0,14063396420832877758248355612434377064579159528402184448805779989022540275044759788426687055908828884302195137851528270154657230097535941490869867581936997765124,3514991136410753291873379050782619051290322235986228646527416499684605354640136705595342546708578760143481640389925175456664627495139227564203686602355360411648,13184488004919103673950423349431665736872159499830665777301550429263500244064432342598446094072101136380662003884425687987466306243412580682953702300192748908552],
   [4394328811726471741125689628051160465884086228738117655214211073920666176250611817694832135765167021571758885032599129098172078005324759812135903802850394787841,0,7030625428620926446356431294213379659217350097595466942716826060976258520312988686655529681173236516275777754432307895896336300690341382725131887300532550778880,7029982534846226604710219772663383402951471292329959782242317355177264997017785999708573589414447968712898435015593570316752173162611211806962415732021537038348,429049892124453553832206985866856536013114730701727720011531914418473944544571737166651650003482024313238969035384862048162965197839408210574905860157358080,643627154896337769363847248279216754541076280613628989900863975350646927941257904358953486989972690099020725420744671844993123254905830050949280193396604928,879123307498811241331315616531158648213731795467462280823051362726570459629241148671108000626165820970212901197455014840005105525924442998929692664833754804226,214629675378534230133115676882128972073859451153286788641062484343255168098115468184568495499951065458543647923099124631377686543535363094832214616467058690,4394757914018441138905937516542652705822138839507472976662790080463638095107598934998073224282608473040747529678725158951579805503429356908189843640984291790860,0,7032127522192603327528499451402617562652412885454542178772358454678040507482692819778484355088372554601997370144330596075553128772221702903782126186644505669641,4394757809180416180542592503758152470515916927076497173170110275013025294493344550974121063149906191826174776546016679883637776847957047164053629892972288962565,0,4395616066049035485411444360310835141382803457255609648933321292521030036367087582670789809418105319050349457084343776421957751874841456420028637515632393338881,4395401541211666306138785197818921913474614623208705308718781805167855629327000070820270251877191832123134676354069851584326184234400314695651045336117755801608,0,214786836509623104565400858159680796184252401805735665710399282022316908035418060711582654912465745279911530395041837529504511612680201518814571658181885956,118578336384589116375950661835459460635989293671657540111657032123103539321896960,762331803735250503179489706740267557775765306520741562643451919836037684906895042370580949472005549049563487495317168787163617417888289259520,7908676897239766641757189837938792550187017023831283131668314175239563723282628203788356155703737585237196770029881735904084415345685445678340323041782951641102,4394972281822564800234429285409118855324714869966605297950070286232521627181988313296792510722670060876674569460151769396408172429688473272635423189106469908487,2637155030924220698570843929131934424303115927413026736108018380634044399039104419768014500612740865419933803214718131945889248560776471136454658985183397543944,1758031880586518681678103065952491020652006544633138841669598445774506722533352276810972833406508119806740880837228251541261894278400500267603699884639406538756,0,261871248631692652096049129719868738622073490713512279951992696512553409400751044851283086962412459927154885219452263994541495616740542358381205848592384,497323384652608888229441439173574397473150179946245585626796088408731423143317597061120,8788872305515380277884432344419778465665142402215970242763292921031127361729859633232840001974185704450276854713757310730561886629883619250545149863475699281931,0,15819282947261427690466883023918478364494397693660067637117583187857701469044423124120612687759189146658792595480950829857509069677935571036877861197986874273793,25573370221353745795216481073053208561572948453404608096310047595537313422743560313123507352267460243873051486997882217343426723900427284747430920192,14061466010762056474623015960587741302153579292578360375690566039914293881203753131827503378973724070049417763109870158463270323389817085702215143463374716719113],
   [11425383185452666253250153045281426841096403033036839322788769878168570914585612027183894694476995132029231651392210384998073480391386893738306073621434432761859,9667351304878931131885779583900212476504079055781392702126791715012455438261308665506900570277225598406810086397725397285314284140734384424674368137258638245888,0,12196749193946327513063463572381459292000007601082642536786502286698481663721741245054327674272433381680427390753342497845858997655187239206912,7031483737812673721778915138133724999488157356212742224367123422987969317668496096296807618170637899567544918389043050374401603662920555982901249852346246103040,0,7909534630289165475982281868018884269859431944331334053762095918564837571826466349078092696919504846651744319009226958148595789269694474818278286683254225387532,2636297035965197576199402021045980193014356544159354062768886958142586618198116271865042259717840516981834395477831603410878042421382405170196424036335229095939,1116696933784051673108409115821736427121967303472769585574457700881087558738889149889145348652363486630860748914714754248450736587511169024,523870389064089768121321774121396856450897525866931050199038784609432307841708043651078202080380459264787064472365878792851167882435500212629541415288840,7030840686889616996998435937936598612690239500930791644903207104358652340316156787261239054878335768044145805482877632952488165920100348156549656135543403081738,1757388777263657606834174874059407876990154810376260869529496077780070640227733874882499555412390511290875435301765455556662784586485307679177371014899020390410,2636297245590085156699900407210441224884748514815910425288708962826206246041691085561294321389661719408908227354634274476102420992675169063029954862752605450254,0,8124378018059213557620449989354082876218765618955444064269626827433417115830434394121624980855206490546367081204989593244401664,7031054845158387947997484808602959351335485032916305021127666260648936171636713693987958953369415454609836348269455229576361936575386208987509857768175919222793,0,1758461139911717994756187940704461799863066796791058437135712971127208727510298860311037478464345956640559401608011860809552110444935152671555125113443825238021,8789515356515135239751275165000659552259689857565747208904095786025877874031238074264486609700913863671862303913378411296859977394010885784184657920436870352898,3217873903186227114812365639712064789674076819968085977012315953553262090572136564416479869636935560852786902645007806179698584033551204672650330984725610496,7030196693063838337417176468107353893282753123008022650898579537761573523623747864295485831156449015308197379044829343372979061135790809769200544423131108904967,5273451752541582750428775344374863928653550243278684231499112811989395777814468460647819374932374862720464815571751351004177057101996805012105211708914213584896,5273451752567156114551847801040521472688589978363844583184521355830308460421059352228752054610120981547908676181421031228068855923371114664411739146795630997507,11425813021086428400297177209838137888660710380930368312100405458172506097169628181074328287904144463317407324572454899881315635282369886062666933314623646023698,0,878694100496718043517683438575769816013262955854873076682496622755509392206455914922648880752581408718528275508036555895187897213402360034549599883109446189056,6097723758422796129677254558728534222355577819422986358828194731560293436148609411479472798788645798789860204193763367907773051779817676996608,0,733341805240073194316643032468444936523903289605515110488872937489405177457484216973204571255751166868942059701946399440855098504661269582641381265932293,314309438014123628782360020717066864331743127488061220185711152271172981244184013196510698561654290146083621085937978192682359599907811053762087458189317,3129372425656936625277156104543986228892867209767034242014092754750854521907487803989851310514359030575391676809821420134841640499342024711864320],
   [662024548954666520135119655903697480909112350580121655921262653872761274836631832259352308981422273684853477149245909762048,418994000932455640440194223016043290504601355670771618478171998549637091286148783618136574997492591982371580019621148252848811137317781059277264080883712,6152575426762441772311107393219672753836319384992013695527907647663029248551274173096404653754793635410088753174793633860454996132578727774750732091621797568520,0,879123883679479156655550043546522883558522523595807591827958290811966676315950159645309098660784204545234497117327137936165427996653420523966273478510730313739,5289254821634148800571110817643424449046177249481778008857578487673981131695855728788175158435619198983116887259257723944960,0,2636082458689629646199857882851101114323136274865405651599608351358228724600461668598468600270918416386267407002989963973677154858630283709937026606172855087104,6151717065170893253328206404195260114495468662143267549495600695112682943809529182821544091579735307511617752628938717723947518514615521495431337724141518213125,3515849026621267584126066547524238818922381271337069213607128068627429765387473810564181748169641686410234127702666818778027172687161864600888863458690125041664,5273451752541604606478611711483231242247020305068250720752142847450631202003169228009904724939689278975414371344114549903670211920277739904384177702485064941571,8788872462689273063399627217886614559736633673922085983316357517777358703084676323642208054116819666231816960717715819254481480338238185962841523169962051526664,7910177890722004658810905310665868927778956676983168532285713193048547086577538000855399026677422504462192841757909228447197783630414594982297938156580933488644,32492222977978299135684541220426762149645746977060350490279057585327593450847175269999700071532886473245884762056564469154185216,0,10546689189742804592942976509362856114166348837094584134814167856524900172217924570433606700491263613218900129332884997599735583701043633833303457317939344072712,6152575217278238913503069019491872935888350121813443880542488262649125821563533686102372432010635961861725418558084625458748567057670824200247917738441016631303,0,8384346937357942182217758890218945456530604457128089091966450985237098433625732011200880430738358659208607590819923373012890904005175249207296,14940159482639876642225161207654051463711219178036011085022646302466333999464675628541874101057199089035141361223471450712880612313751280193785165894357075623936,0,471470556612955463396616866864867743279612245807700232187957395985557356293208415943752441729756989012180207866163643067522825424564292758823310580535305,1758461297098384983723994251655770080924316626474302112947302378017861203848670956738748083860547483288335417127299987972106573208274566604352326837975990153222,7934124338126420940826449995811062940509709418876949194700684908087808234304157910132063552533006244294031138764822411214848,879123412260094252796735928513985443795536719073408563858109470015166392713328360422762084419571571212877014380322208602361293951986219812802341145246965981188,4394543389027603672291324550239928160281369858473786127202303466508317751136507494699670366720460110060117068249338607968389264442348600966380034666494643159043,4394972177022918615497481431528890400665952421159299262050055222547540364331867833712600694699301275223797299876285889778578576079823743109600381569816768569352,0,191856430029009520875914651063187966359137168436190258119637821781287022752948884673969458761118465765300302688434488111620380344428203780952702382096,7910606992911661864265286313829281333914382753805475465695685025001555876558826982946164062104820449953405505894178769440928806817514601733888592445220117856267,0],
   [9666708306304572624606514026623885220535530728697373327390889380757658577379107361503749681117055437424866499497722454592896961256006493507197054210019929677836,8788228573573630680940479099775213647109129256350670043114768548284141942756131710123660901033995427883772007979470278249725516390055910694405804446966737821700,0,0,0,3516493177646546732578343692378321935179468063708209846942502161349793264086665485861178044592952233391642644015990684232729619799640645196964608291239710728207,0,0,0,576244645033926441668345958770166808599613337023039516681574411470691474069255211406554076567484517939789858771594943046684206512277456106369573690851339,0,0,0,4393899761923879034471745218252231543869116890569743557304223687502378206251354327185846700300621211795116466356318609392593291728297756929433053005773646364683,419134682535451295680142410143954849055117913857923730612701066023915224203434754101865156364908545525773504721356433229265657436552880824989982937636876,17578173189567374209409905900737275298183980165158739443305867141892807966996155289264299022006206393902793548258894122296063554515697624160238487706045318733833,0,7031483842573944248538804142996957192714460661616337492958376034527100734750596057003280243479856300698936112541519848515951788421569325621369278071225458900992,0,2574823044094139274939173381086612763991472357262652150951400388752519973545248443309864983859685808312080129514051662358565497095649420881245567728329220112,12303862708622675882779347292043080799230894393355888949156737743303498691958508449002748939887230932217850946699822474387002095896390374124307099805684590460931,0,8788228468863481914539776744414952310214405429698106102064372923577336758933919698991460087672237625006670110120613640365230835165329840150904942135645615161352,0,8789086620919677728525276608492458546267724808834990147459069471124106420422306826086981696654044518253871517525404846049395374314853531206699666019240141422599,2637369503425690838543774510781892430435872089089337833169463688641685358733451151904150834495316748682517410575952467827687993383487708028522711696602193461248,366670916670191138365310786333160157143740375811822845167464185165297320295340969275884569933822524843597572602515916791737041888332842564721330635169792,0,0,7910177838501182627174239197630194045130428175498423608234217445554767795337746805154832407972510645567011095921284633894989425613270521190676742697908879507462,3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290176],
   [0,2637369817747931139661520875637390630992185874345501962228896420311534769618283537028672953457279501627972469380197146279526339435746982081654381795734219411463,3125560022945974213026207365393974398062557268021237949989493493012922079032554659582380087231416802759676129641129886122813341075898326073737216,10547332869259160850192685900934862724882173719598186098072498114676522206819922151290317126203212086016583013561902805269651763282598193988462012404672770367493,7910392363287436307114720370244981087418261819803318319806862585546215953519709315029385501129594723499068570614603896532149440798822934854716410269180392112135,5273022859823363570909375251014461781113137638337196540666002728488957890402025560750710165275811895172028986066290045675480648255698502335396125653265650032642,5273666434616784379693496967639518564466547838350071466739317722065151150104695913749418883875308600649003000309236977335506229231776888073524717357401152430084,0,2637369974870655345449515583753529938228935646807831259726861977456250676460302074017981899496764666539225768058735904467166662684453387284689057771397285175303,7031269527271940258966843973465149603017887774263014782220488176126245021918002867456358010461820404323327257096215469114709929413922077806048189662034076397577,7031484261708617413405149480832017345377521748819593697631317983982524329193248937928549843083638161864655860035869860517204661353367110846558797130276915949577,7030625690504971121544053835423836466268882224578355791630123374884979086243639312374151317347586016588443989540784234889306077251822261680647260758905448333312,1758675455316006076341582990452883614453645049953249362522262989630403879582876962283218609086215904879769000009249392962714099318515992909814071715208621993987,5272593809956815603228096079465272224973764356743982578372877722066352364283826727162923298169842615524300473372889378051672716941049620902017385488999610580994,0,215101145938261312131558425352697163155501800798244958401392217207614110372567280368371499761692688518438241413231295574664292716095565808462582729939120138,0,8192,878694100496718047328411513117369786134049305552965169621592183815129065899666610844524243089998513242375604772514031214036163348541260951432683167998069968896,5272165388837054188135553472955587190803002344467254610892150609196744986440156293021183444228764540533844924390055566925912684506707257989709234640413639385106,7909963575253745708979714885459378061023171599867257159324949876790415870944552590766874570624307960682996222720295815607649353260638311819899999846500227100678,2636726242954497843880965091798899241307698596746873274072049231437143063470528315732686337166568347632301490680333391159626977614749262364964962896827390124038,0,0,2636511456130778042882075430172461219985899879583397030111135482982019888516533362555580445984110292921900730236281646203930924941934259295129168313375459901442,3515634501707190794900680314303210365862924552365292957986166541589941710829067529303597791162359895250302548252783755893290014546401349157273678979201784365062,16777216,4394757652057667002288067632674947934605178687335733224832521335809203150580251410632092171610544706473442461199798890470745636023869137085118704658583203610624,0,7909748578984192452981217647252718284271322840459628086031193635513889101812422755037702366365305377447083348476679145582329976124060968381820693358807124803584,1757388253546736826275445638949621732478471173528260241395397856535216275429762440251341406984101768763698887548973990900085405538070166182327272850538876690440],
   [5273666382216961289993928000670274303014270320185249680678825367604226762845071584745053799179578640205050402114676198706316427919095026246524148613338489683968,0,1758246457964376955571040906267150480165358636516611517331366283691011105728208673977552093320939510904401174368738414266185047053393258407991560505277036920840,8789515827972898910378292765381490928204822987367160553097223331860675423772719695681887519342919562029359652813212764472272826766018083796396481194417044094987,2636940715596609001828982974652886338457964733179394183541811945142123441280373866217770833827927493804647132798278760929031134304611170542542856291631128150026,3516492601401904832597946680123036715977406057973526663720888853646093781996394073460803860042405517310831711702359599589821767890811674889803977221309533782016,7031483999837378149245701138312214073393918373434139136367713004405198928037365742367190002922335519707422453445210599365986027278796259096946656951949399744525,25573364124188608359478047150689493537696305962843755203255219443315930738473466965840095777641112538891544057703382134609171891814833584277892890624,0,1757817512718442881835205069447167468468033733006294665830288102093912681194749825298291045635424335286960338312632239257338440135999031734670646747101988442112,0,5273666434693545055560478967119919683368239641561318748042156742656750228171264297000791380251168814834612484813737704766912229603709692495819127350219354697735,1758675455367174662926605369576943435798536189866527169460908256341790003603451214441288104051985180705859605744688052412017739099581456050713033282660432093185,4394757652044864712244995340117955511024456973971420847477601409536773024615909086552559758481903340771581419654538283764910912901451775636197964570252573409280,3515419976869809118725367918640077430041951362547709003950829290672518707029590233668083335908107055016904850464420784052691083707956242460509301641045801455620,1758031985347820431257770533874850742012079301001018194617428008622211746022854431815272311121021111558599255072079950933230823248073732705503415216811595005955,11425168817635759033132966512092811041146848726528147735750034928856134657444887341948066267286371048960207658793531679501570966193307855765353804350234208264199,0,7909534368277235239011631070405397616298508711315277216807714982693707198662884827006253490100365934344888899936286490161183657632107714890161565919716189405184,3514776978103619166840843293980051916417718010031283837688255903543887102297925663187405301966646694205480276933155553195541411518419980448718951696735217385472,5273237751421159319605524322900983730055737833643563431223769221390061375635345043842348599654961151327174799178021588103410742929989287384526483906054473166854,2637155083362381977643782855230366641870593692059554881963622377767174061996750359115800433184578633572322452472437334843466242903896550113325699182491741466630,25582729369839556347262874024464875866940261840514261290974647067230504491806231836322388911593473227933549771359662090026406337718413790768888025091,7909534420651484973734061448314364866877274497661674776632388271638155745699798150214778572273482304497491202678879429762580916040093659106026180186157891977216,0,2286809067927810225966128451892555978366941039084029042622638322626547100920596924696768936755470444414653250736551043347906408057281271824384,3515420029141765388566883496256950262737978632527872334059611668315143181099902283810075533179372710466633042927823471879997777622326665529806630317674186428417,3514991293635820902134746995833650850093832771240211374571808640059390948590723124251125511728043711386904484896513484674049275517167161930706937081027551600652,0,3515420343387285609507324573584474301406799763298852948010363456340692160424957722226829423456972439650488969797635800201668840052040767925488026858959822417928,261871248631692280363646529061212590263962343627888116566513735122737194040396573063939534277629758452200297652715077761747506893914682074007094010314752],
   [6152789846940840130915828379815924748898937412886124151741177875555880611708460517740374348106249901459343583565388017928707933448908750377893124953886087495691,1501674488153570875710639299953641686230373522394640050015838547213471730388847379691702774570447344746195454347403586825686534339186918539228232322513895424,0,6152574902892058961628007661492180417625980601293118258648578873701201498494369097573218957970496406289882144756055313660338986281123202893646226454750320152576,7910177995470507234757867741240484040694033011966664053300173593129725368662186700918982367206268253124444117226089457438360718657484416720492297641584387690499,7031269265311184847504140384048962196708429925423172473346212237193620221095395633784068033232096850738097426957307877739936941008976039646245066489138899861510,9667137041925615993046579708766548584232076153191923010837986993266836143469555396849983057405744200849929864608420825106693868090608354640836493706914508578824,1757602987893872868569514396411894721449478544203280382699377473637848404288087017977409303145916938459687954668307588314792202689875128633213496692740821364741,8788442679455334006051985813325616166757724317102241153126099381018324365212924824194374024024067793753211925744588256800284620048356415737008580713861875765248,0,1758032247219059697702538651732008990309316455990058935126804456157350006129484324300573093172257635423637137807890275659012590978465507018932861263766894936071,0,471432202803406969927656926219817050167768013108438829111100698413887474908330165227764237963425087677362544089688993904634957386977705409791328897757192,5273880959556462625730139453172651389188691271333846227416214539768507180914426540902233803709555292896978055577084585321061417005115870801199098908907902345221,7910392153739253214818770880299674976279020487138599190820116495694288735817724818187533571945558766798861003181461052069732368931492041065944078874453733294080,215258307059976555077983154363922519953644304010210132028724185223848224492338433784985494721212505639777087758907635999242843630204548462366784311766581253,7030840791676495226352188581773237094460410309334308444987135779265423563783695259391934373535511203060012047535447144925039818490501626184310680914438914076685,762517783593832349278664211766884911799528613854111369208502965189644526887194948950505703338314550532013070249347100529807121279451196817408,0,1757388200993436096181114628605038286858551112200012164845449204139626127034839859890893330871599967908870223564260305892720180106304309923408705721427772379136,0,2637583975978307713624579477425638316411172195449162951345958532951501764040680574176132729790304093843486652357876657423805711226348929898634649461767836569600,38375657216215701910476942678775320058232359979091635558170676638510196137776791452717113468064010530175146158902510587239933488182761988777419210756,1758032247283018075903317663806643577986233137987775852038359669429988930254314747558666562590592729943933096032219171857194638401516663993755000583406856753165,4394972281809765625079666039503160446636826735937673808257284858614419050184456694938898747994252612663940023710526251478836431818208119315892512394421555167240,157161109229775455091903805727823049877670803143933658567350158073647250768351914437384156482878688463571742425845365866096430515135453928205980274790403,1757817250847194254715427053503822338262094640286487355009409411779915885029939434376519942126848947412801411807911068129813842139438567350307839567419249000448,429416550248192087866034177683416529473909517446618598047676394924036284081344558097398130323785350735731741956756116718686666037833596732967608329500110853,0,4395187225794591535632170680649617303991941198990868567750931430113155390405234383245654566086924429665676528825216260272850639934670049583341624362580695842822,7029981853827502511248652877914156856685435991881606389962911665271703232900350273285510078109230095339937937054552926416933241299024511417069488091797779435520],
   [5272379494590887575452115409204639517544353448011434754222130763681077601327762487746021268832329467628833330383633535069331002373456698535510225812315753713672,879123150350482453933628912907395291218205173247943468608192662717831798908925652824472198778206777354559651555230561698170472933706639666846080548021624401921,209573753337722775068470417269777994609192003813663269431178837577641677620189936363342913490802598634964844976041137770357872294558405228472265061957637,0,5273237594400703594801404346980463822523940082107635575462981035166800209924670163492579000802651996855479529257180348903833148587430903218309362245436214112262,0,7031484104611460330530121054471726482625601896063249528912543749039111722536099265559920586116081042186181900123570167624405096927343349922453493858120046280716,214524926879084603292268314205958935604961817081578776898180265834315259165265743263431178063111031793581233175547770819350560240227200103585830835337560064,2637369555825513925194760681979319140239472932685584889410912496186855356682312585263115184368546058178165704366663086142344635655008480064420864783130361356291,7031698053293691264030923458925091327143031141339676052062069193193558187702527081069494103230445443734858139019330370175623567025788079039211117682666806198275,7030196640715161977491206991775368170477077311814905839802952658049873399458583741039967858890694243017173561316797948255874566175525139779896782200533864714244,10546689556413718131477671755639569668841986645722600810144703847466970590133090074829834881235700383372715763156118645786887849941347656607148964624804450680839,0,3515420238728283557635633638322541126855503812851411792613875093631773494209016944799511568575916924142401616299676199093675895469853326218728614881825073942532,5273666591713972681578132995176680153521277631038764373743650619215361268987421599756508511060301489588496750789361204593860424971375129625351423314803944329216,419045157031285059832605576646916597902821998493085516665350956280875896446568790194235014114144384089183716095706155637457175823532540115912606921797635,8788872096005560354283787588409399678221381434212513044627962356035294018464453735597614343772606644620729358613377710646407155188727589759806154790074608283654,22184065238214723136894816912725584136714808461841915219650833743379121671370785371810988418942397774687873839311258767686046318592,7909748945629526389229828492151456626701112888717253535684210371007280798525152269141297995326901311154133469121910104858166790776959703683449897974763853197318,0,1757817722304954805118743198216423428059485338216563920680999106242769622074772190873143854735487747041110909085821745098659867505598644833353623942301252333574,0,4697085445584110813155448848468134142432445356129726104097032958569855460128360077691565968932696701561479168,2638013183018757826728894096324315477507430506200413665638959982484306491586968835456135226260899823436268148270012377895654012406245513383217986611832072196096,8788657623452952845212267505140918407937587347191299270856682043470322394051332999133322502096172983675610371844026940620195561879907023390412071489414111469574,25573364124188653786898312982057668355669832028973198439666783790992531398181753597952102050476527680801046129629418761851017724145691660955320057856,3516063551560936467203309213410582479215897386367708506211277056269626294820056228320462165364970995720648964110039477623738739896540440795245254739674410254336,2636297035952392163646191755344003630704235865513994609593536120457726100168475157009388445777608184939274283560438722604449201832441888932560159706500099473408,0,6152146167386114469096100897440616694788767785003726058989172836341025339249106256735577250243247394739375636766080869576996386810303129393424463056817228894215,1287149586854103804392156539590553275572383608095277199781356767863781938621321342822924669389243531600194454796331710728140463348350183344283491642923560971],
   [157173899035109832784324959204248381035733638493945788651522068219985792914573487132784869427142191830991995442879475252050337909062826979023567634567171,7030410903681260680453004474904840648792927385004701394866426899999433885996563276144105608742646619202967484429770064359561459439642113787924490878550194257920,2636297297913153820892433175799047480499211074886275756457251626668497963180286485286040988226620397597702597522562148450678761044343555794176070489847525044230,10547118030010044582408911569717711680907521559969746707045602165968929184615339931948314812024611082709946957435259002528160047417137231944609601598393501614080,0,879552304978307188819965698073968355310807799742179604489792132490040018354205604200512953601074857887177467106119115210457704388799476879537031850335070584833,0,51146728249679802578825037576587953442898770447446205968499274583955976093774985597549201033280318544909969509656168743430409272430297715985992413184,10546474455229407346895926318770526146509768452645472496609947271996474272534653454921802797524246664909982498150996367261311854791315460623529808379862954541056,4394114496411699796934540961218493445228730554149780620306171014229744309406921937466430206490697906413394443957819001299524396779183895367013272837616578854925,2636726557238350009935344782727462006581489670986842011233959813716597147975502217603400960460244308438962864112305806195917215827665587265694927081314694750217,3516278757417017257516207587186769052425371489832529961862498880723181975199178561100280789955213891722588848181409522879493460759857622857440103363389392191500,1758031775825238800344648972197248445057030369647588613508841487220327896527552064378973781386183909446891385605755295291364145252055176650385305037049140629511,0,3515205451840630337177919986776406453652650641949057188923045546764284588793884966284661006507717551782529934538323911703640355935720836439019420787625959620608,0,2638013497353803534304918074609888168094165317915934148335888072063965756059604415200440747796516799979661928918261433712910347619141388551441930723433037991946,6243497100632017734799525200686635119516604889481969859743029689961017308726526016333250221927379391772748542231684928450752200652303347623149568,858361655503780769590195969154979632088426249556589429418350986433595591984194952319749748472744493862328496556574797368686971054878896561732257972970622981,2636082301490154134364522400613533445040682630437528927353338586578622490346748048559589108111265435910169898350735232276888490153475947052073125294721931935744,5272593862407816642473389603939218321960372170539629349609691451585181001482051447140583987939797111544855518166927416616142749425039095892414287071590851047430,3516063551548146663392292678948876774700843493115406017166248329107281745941464649247465529377446535924476544679565751572697145459447420987548904472680513667072,0,11425383918871207201298161389943419156887751058830364117573129239169565851325877859778411443109809394531925757301774232065328653741852204753414621299755014238227,5272808439683359600770781933679339137334758263794191825502032076466123317291726590856086048415786164552161845529698194257156549615507522743813376053802073874437,214682113577280383771733509520684019523726050446120279312299492703206179779026697435591395108685038274992080653765949546772413567033345500788356894603350021,3516278076475025744946629873704549236127544551342960693782136860702259892173679236608876230632922327873088396329813099154263388770082899360254099445688454610944,366658129986605683448411533302356449633170322690290720388036346052100991916353558474931277225665709208439878654511249753486143743560638141890852376580103,0,4393900233394426276846724060582975144531295234811591309329280839888354125683085662949657120888771750030266259172383820439817785379491804126827699650556267110411,8789300779162850332266358460070671624784174805428587582636659517466441608251977129875831022610219259480792270592913323341598380912338687352065415915523396337664],
   [0,8789086254235971259097669879995473937959083975970630845801625839553569148030083980192805990366035263771250124445380883552781119524796246491401717158012812001280,3515205766086144305474582236110952849254794079750536787755654543048816853963325593469271995133873354963366607168681570214169814115552548369611304930557495889923,4572874261870905524969555520307720590722104687213072702320219397253975878631664257354858138123883546007857916678270082351743055091791080456192,9667780511906610179294998733903126937960060461206818705100610413661355912136834410527088274495363772017767251092318024851241622379233952504552332789915217571845,879123359847478235251349209842582258322826101302097529086483096838801746114058099676260587078893399009107033187895060923905096690064650310245496224715624157185,0,314283870891210103697774367028346489053713336295104463528821202607591477611604049910332229197346980993317497992462383711549785842305968270949938718846980,3811286831921830667165360012162317211309159293236729430831805472473387642948525546437811138216513627953913062850829106712802256947578018988032,366683697108757062936268715773825438149121111286821871977897190480989029742982562574465072867799446293481538905175574025662800519625606042189856027705349,3515634815939902470868577491084648326270023616003415861421914982900507359634524695033863902344165153266674936116679204350399279620528404770512833833472240939014,6151931747246088640621793043721119765359273484453264019271421940197497594892768358349331660020280857425853757404085682663741529728808011094326186708477398786055,0,7031483790186923448879516725731205773824041963810421164313547976276352629188391225254160153535949929679843234379084778921608700479867469956717088706147454582791,7622014679259763561428518399030684441104866793116838676282604952012588130138581870809891745457320515675032724793500765930711633983626635378688,14062109323645874845217552039467932736426434257501711149075093128508433299247099054578382685620788309079893669580682077392387316916497254106947081206031175430153,6151932166304054205445909376498913538636843000137048309883888532287669629756589189764929024488443085528662895385732005597828440496829999671027152197029363507214,4394114234476492780944316993334840492999042277301324988195267829034261522117628923491405316263487708107092176389021935310973423514383983459709123117249500037124,0,1287149561274489322117318584460336472869849204977319464422454606448968789327506880122843084020586788164479813662257265679984215111595349214254075421946544128,5273451909728287195804264907293665593047406635477057541131282827820817006138174583312587704800231351332376552822868945141590399917016700641635009529249934639108,4395186701898622878401508378740944860204078151364199636053397648026056675207640604979361977632795311023220371372536766895711119559272582943050568250698862952448,4394972386507127713991519994246540769812788616755723683320538368111248783216535489771299919151392263161502678066095311851617458945721633410283150152712392310792,15819712416275463603862694553716653953606563744177481164743341722561720538594277692886378693516687016509210257579879584308756955382770836427757311602259679858706,0,429049892118209293469281350250332612261026709616084386892201956501643790601821421218306087498071680094708567827951152807861106051373455135759510977466335232,2287739466966718660576298855794301345951297963610273152147143755637463418480391242355990499002695176935207159606093431816615305169827725836288,1758246719861198945289972145125286436382317927430041382596384453409987387511948798126290573873415553384849198049568785969983637350573684240394204122189402247176,628567719931704833401815835380570974478889135727223997926003871623242059704265859773025438843810033565677088179660942306137074882409021860582333515587587,0,2288298133425516009676644045120842042483701142461094322799963090515791064395648579569027976062264389083687314904262102525812453756860603826176],
   [2637584342674803977716338700721811906114205367101753626172712510163392564195198697525326151483144261889328819779960399199381212971452834909274658161984500961285,0,0,0,879767144150697120731654880002142634344570477249436579354456127223804365355082150915777976886980073733380209448055585508557219744056097918055878332726250594309,7031269684420290894030950778409425700044922091618327733235693576032088946411494758344038378181721412807153796104620793872385221930453772527808258450532740419594,0,0,0,6150858965386659956491306950431287346626702256761211245419272228008309598631754492094533775902921826679757382373458229044351572004954428335228812925356021407747,5273452014412837628665436095565937142027146413257913547645390340979348617101292883005469738134648127543848122480744987131221067938698590722326407608154028265473,0,0,0,1757388724812678416781267190039846933520933286963007063882112549917270308725973943920137710954504178603940377408313929725676561907063984681868968998242787291146,7032341942319833109457766588673116909530379370928470593848615510822660822917462436036443570911256588481890306481346979517482472562417414331724031193982403878917,0,5273452014502353771394888226162433900093181325213838627781092455193426387156496110977204721734712201048084080572203277812487143704287770859983133293837134352392,9667781035738623578546537382680695259503271145895974631426041934952157203275422493160857803240149166770486759688403409518305807061994947651407083115335940886541,0,0,9667995193943454875738571722058827658695466416406369861468409749764744043730208218345219313375710785790889186274790616237045513457165546287291663778309275152391,7032341732822831080830914408784465764309065145780485387383247380331485561664989793813258836436702154615796033341352935393784006374398388062159546655126373535747,0,6153004214757747361706775090484801012313043131480460204462467864973960649251625847205530754504465304581869323215761897587089613155237729992574961375614093791240,25573370221725887133341237619234398500132581647773385239483691050397049466387187156743694972122234753958489042075840473205588104983535959013050023936,9665635524624145008449242782281464119692483939638223657510256581787656810038042117924859002713378366014407384683098997131325195300739818136549801450228779339787,5273666696577571009404593914651930396830317315159885356162649337738905206439433208335384313011943489711077421447647457579317564050103061777808006041806928121866,0,0,0],
   [6151931328252075220411480561081963746127366860996013415552066510141926141086243378086961330405700046054604944677298837605340121440791435020665828112349561618432,7909534734922575420281075710381539780355464254680737528397112926573585873130862908980231217959861672551656192129999180334415173270353027883038278157101242032136,0,1758032299554949378617043624662994032924875371355761843242330914220675870093360888307379536464071035961223345176640321294979897849300537829251919145172482420743,1757603144952673025481402063247759611734144175253865786480691179988110891152101596404652689977145246059049903233940858979617548651069770025799976476982315610118,3516492601555345021916138299467057512849399107824507642493579471678599170554463931237523878589926112214194034874455706174911877093110397500240404231200698269696,4395186963808259650491988522755771403655735112209649952763959674441539865485884287025999305311227830963894874651652840285283339001090275526239323390565693808646,4627391781531740192663407156229397279793965128313738482546313708491380338755918003914726517335556751643802464977628442918912,0,5273451752554369432489753269745870591311300191172468902495244426304247254811547251308943389682960220195658611270900940343193134504095145997142911608324186189824,643574780652854166049234802309242490927753050100208256408975382768873742043575287320584325194697702286563452674017047488387492034356664430669075192517500931,2637369974819530468678658684434457079586613542256293318426157129346681813667667518544225556245503870250927330149764617253441442464001805247443298182482800717836,5274095798716062750784276264413528189984486887500371656172819599792479135898683005066819995430946226555317418021328726240387559810931631508144306302499260772359,5273666277545181931213873082817474151164015514239510022175622007968656271948661205133408949068002869330236224997119135288208144653486006627069373983058236014592,0,0,3515420343438441706050493791553071889432383733399913510341730551816975615977752574796564762817440431436901322160727992553503782222224918360441967755954424406023,261871264240434101362726016435781052102979374448983717364909259293401823212891903370375883716870140830110318147189050651403803291660874375320124235194368,25573364886334341414580908651424476546713087941354575805885526937675317618037868813179403827724734299579608337083131938095213994916304080339178881024,6150858703668826540129932420563204070007384438247853552572881993030326597326077638651570896271915198880751666057503961453142956570445869299265430121387086839808,104748499453439057669509864281210112220070794896917921202721820687973403757566885168801860688041337889692891265866214418152263535936316361336765108191232,0,261871251753439899917047409835490410135375169999926510767667510069042143215883738683061701408576871759125287940003449526104150048021933556491145336324100,8788871729309092169160102217700715247359679223260341492329256209222428962804852483390424487032566180331825490297804570386691767070200805858571277181493236989952,5273452223973773063792775323165346206967630973875808449923242670213771723709699792271669203028921310548545070624614313279524368552326524492012736749882434420744,52374259091583920868209910651586242333841817295956609296273605963612026151191373174936817101944041183303764703555215798548512542287082874969534658256900,3515420500561181512959597314638139531218571133529359818497819563343946036544925775452447766814674500222309452837608734240606516676614032723244682243869149011976,7909963627691953817328933044328851615958763912962580049145727451725842767164887682931199427803855711708959767104353208975980390270063145188918814799918662705160,13183414856516625153968177784362437716444794018533044268373694138253374231867348813756030481754426694735273926678826873155316185580752643639008722214574295666703,0,9667565829972037085583665677064651675240018065725480137125698893533451723555620324162115566706751724633084291639656763771498712300145604273570458313695076286464],
   [52425402700370184695481968951991398056266751148326770831691965534920501108405564839028030510598157388430732468603013211241861418226478510425121174323203,314335005133990804237715806441108792692165198531903634497471431422119945977461107178907990179017920121467652157499391931640364922714084933438369821638662,7031483580728268977160915121042919923035137329674618689047410343554209217075037974126665412447893171673754565540809823824271972669424348391851941665030782652416,0,4394328602191109673173726522039648501232166283612702347330126262261843895102234784455664658914314732021964282709229452754963766340680697029349206734222122831872,104786871989667752227864980460894012380715159132194176979936109592581199734123251002874476384486195540034286246779397597813601192563467305172030925570049,9667995246394409091041488902929282584900847938645814030067869256991744356189263835050403012843242624595570470030259384264303702794100514799393153324026853093382,879123255098988146295610820900777012234089761064749280504460258719216880212844931983245623849265810942941842829857499727407278775827880825280969895458346397699,15820141361406270707475476655508131226053804791895482355143817364005029079175560664432805775646780870544879166148628529744882020524248307971917413012139216506890,0,0,8789729933841837413291432409594756455829163441475388322671325023310273025809633764788258365640494889048623148112854195629446275139607228281153509030604962836485,4395186754272872596357851189572198264537495508414044597955045258257983811601642285763649927819003607220366349315878310254759568425124402850153871637397752520704,12792930132068789221610462945043155424684929996347513692533987847947901921588837805654205943853453531068388553870342849605333487084779325585159618562,5272379180358172773925311165456268296492895843726577567049565328496388121655643513150265492181318648284383301636939643340120890733216045033505656472500382478340,7909319529104857801713552569131317763402248223398065239943697770220776555016597815421236590472990914954612463395000918375068470439426550394747748183080597200896,0,878694100496718049615965318173074937397380909620232218313738604011688237721816985345313039567332371156362452922216583391907609920677049731148483668444278960128,52412622263330785211472484095280845823883831181593430478275871739912842474129362837550875691655819720954159179799870007874731901921558312178171475132418,7909105632860822493378868320410894729621128460223174099897871539004222530549139246219043838174766426296164196571485565570074761274800418271226819436909932052497,878908625436383807895516932730755433427665997748493555567352697653702599086562740938689833976598575155834540539278767661490286161638773658515388556484831870976,104812432864513163670825260880623173999608019850404879687166346054486682749358709531230723748827333801322624999229646578167462613089943775802618726604802,0,366696505642295932911542033262595547878435381351918527236913765302845104984984613687282595894311089473893529221307261489150504919347531063812381334306823,4393899604762757325325034167837417083321575502913179463661709680312142816072501934788900487351543306427014724016695359277386533331931696074237110172145340657666,879552200255384219730472138300848381467820388691499182279297869442203951739229545604035517640146551338930347491424567247172873745493614741575661758272210231297,4394972438868581393784004233810145097266327179788384001949093981094506763308549088596937840261527722355162974880754715945120566920654658895467172163308075630595,14941661523811742919929902181222129607034716629266051617112010287779710466319627291116403567804610049722083069995823287079284565687947650782086065180677098217479,314258297533945411939631207741866970931742700251940161127520655687854575842265029697962310096549093048243903738832965556373545719011454195684466281701380,0,1099961581417890855392640203824552882437250972224136555930223612198424227813967692441336145807182175017935861273262435510679968820533432949163292446687249],
   [879766777505372543631715916391040882414109593204259108228333312862234128984412447420757900073931181760319640113462038825879420483634209641071588162942145667073,2637369451051428621398900297625426054817041790273521046235080734292871614562717725321206311608345985692157324832199874486186715126210499018003879345396874477568,4394114234476492787804930358741973932472486097248952867308238517845857818943337204441051288160424999696606498256547932051014830045344996111221792762476185530374,66544076627979482864092068797320174769778790305767056608680826803262784705765362870280195301293488859320932759097555324984746835968,0,0,3515849445743163440561245411212309210579507595144204655418019720587692773009871997336261654500188310760180018195087562806643362773133437896534049077071030808583,1758032142496149214844356748821477045610245197021978791278107056932033100155191174532507077892652921906825900722128637798477280935710101073938956070253496401929,3811844907757650243252546106650317083558602925728572559466212907097965787768974672823290052453357462613924863297825913959437807346757442469888,680967561751134115608193532863989162583155156478076436142102424931048320175008751842853510684704482233604664373086571649058517132045557880887693285523466,7909963680053413740618704168155865002929229827635396479379457714379041698339285987544526136078473716389945710127483689683925766967669363782716780067664773021703,0,7909320052911307211233975354733015761462289061305011702173307815789080126834479731760269889886657427244244958729731364673454065120015700204640897544545816842249,4394114077264227463011714120836900868075930091404298024628606727485451084834351884018242665548357731962213741554379074359334229240039434649572447879345570054144,99816112295566142195638552866044106848087981638330356797812719375544449094130614047510843357340716325603024991594866384737082015744,11425383395013604816222463579670884376739109800185937545250215885115715915001872152941173773761278985908443753291607360349744504682806176188002423639603723411462,5273666853725881054878607564619073352178301475234284109875814282053089580562014536565130886608607399519266269338629747421337576613270135796516059251352713338891,0,6152360744623297371298758708891911884761230279892522761818934433299437854092005979448992725732759673357020205357843583062697988733998845219352931985046768746500,1716199415032654717601366402633516540008721822407239696404040924243598111403091840061439174915756221866178995823000250312991335132123868085886391222452355072,9667780564319219951818063364354306757841324398540599350090585717210897962749827756026663013765416490588877605008752069181566448098343421787454727405044290846727,10546045405375649174640945102588790330691226185047443409587180541064442935971608182115771578819639592589151564455891636311744921272805192866393869407194313654272,4394757756793376646580902883771175457467771991014797786295284457014912007527024208045406335597433678966565846460807440612625294048054425227180333731090870054914,0,4394543755698510978760173261760248459878416962841827069498307531783924801115168192115505362459634154588218462727491119040281617864310901920746010473155807698951,157199481760669316316669338048909858863262783728995942798796860459107489302969989096261681415439230918420936834937729794995994912523588403058803268923395,558621009233631326317291296914324433583073764252588681734448960551175497306317405661068577133792504476890364849385091583866191498497228800,8788443046241321451844619601934708532582573639526960893803958290717692398524499489838644306151113904290097915244966490757275555445730825956831214813165771612168,733341798998864205247513719434382645174852291549045663662219166276634735288909187440569842594038644158483862088750605385174983072211152823362447300673542,0,88725437483482205023336996613734555921177160547882572891057086093799194708726132549694985518509496211258791452380582023273669197824]]

def perm : List P := [11,15,8,23,18,24,22,13,19,12,20,16,17,10,1,14,7,9,21,4,0,3,6,5]
def modulus : ℕ := 3599131035634557106248430806148785487095757694641533306480604458089470064537190296255232548883112685719936728506816716098566612844395439751206812144692131084107775
def topMask : ℕ := 3375009322792844758972887495875784193027523699004514748934193191468514053192383574510401218000281492836277664826905052458729131458480705407725069263887126584364800
def base : ℕ := 3599131035634557106248430806148785487095757694641533306480604458089470064537190296255232548883112685719936728506816716098566612844395439751206812144692131084107776


def repeatMask : ℕ := 1552518092662182721947793502516357996422126032118227843314987992653396267087903883915705626082434299594108995559518746101625158394627394963752187559400456400005056983679316831320150549810371495443241789839027540716509867635086721025
def sentry : ℕ := 3334007215663668090708834534386732147314200162946891064139014984224524622582117902216764158477924332330247805499662122443185027776247103342867980544289321243347350589754478787391880727295831737459296760346322406071331603660483296828038578175
def panel : ℕ := 846732015724120890640598333321598797939143994839360753047609988143487289700902079696480617332638530686085520184150846753294091834466070742972398892629964846445637880828906241654475161480933454975111337465493909489809293685415058162439980065
def signal (d : ℕ) := ((d * repeatMask) &&& panel) + sentry

abbrev WordP := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Only maximal row sets need to be tested.  Every excluded row must
    still meet the remaining columns somewhere forbidden, or it should
    have been included.  The high bits of the packed flags keep
    track of those already excluded. -/
def test : List WordP → ℕ → ℕ → ℕ → ℕ → Bool
  | [], v, _, _, _ => decide (v % modulus &&& topMask = 0)
  | w :: ws, v, y, d, e =>
    if v % modulus &&& topMask = 0 then true
    else
      (if d &&& w.2.2.2.1 = 0 then true
        else test ws (v - (w.1 &&& y)) y d (e + w.2.2.2.2)) &&
      (if signal (d &&& w.2.2.1) &&& e = e then
          test ws (v &&& w.2.1) (y &&& w.2.1) (d &&& w.2.2.1) e
        else true)

def troute (back : List WordP) : List WordP → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, v, y, d, e => test back v y d e
  | w :: ws, m, v, y, d, e =>
    if m%2 = 0 then troute back ws (m/2) (v - (w.1 &&& y)) y d (e + w.2.2.2.2)
    else troute back ws (m/2) (v &&& w.2.1) (y &&& w.2.1) (d &&& w.2.2.1) e

namespace Tiny

theorem low_bit (a b k : ℕ) (ha : a < 2) (hk : k < 1) :
    (a + 2*b).testBit k = a.testBit k := by
  have hm : (a + 2*b) % 2^1 = a := by
    change (a + 2*b) % 2 = a
    omega
  have h := Nat.testBit_mod_two_pow (a + 2*b) 1 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < 2) (hk : 1 ≤ k) :
    (a + 2*b).testBit k = b.testBit (k-1) := by
  have hm : (a + 2*b) >>> 1 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + 2*b) / 2 = b
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-1)) hm
  simpa [Nat.testBit_shiftRight, show 1+(k-1)=k by omega,
    show k-1+1=k by omega] using h


theorem and_digit (x y : ℕ) (c d : Prop) [Decidable c] [Decidable d] :
    ((if c then 1 else 0) + 2*x) &&& ((if d then 1 else 0) + 2*y) =
    (if c ∧ d then 1 else 0) + 2*(x &&& y) := by
  have hc : (if c then 1 else 0 : ℕ) < 2 := by split <;> decide
  have hd : (if d then 1 else 0 : ℕ) < 2 := by split <;> decide
  have he : (if c ∧ d then 1 else 0 : ℕ) < 2 := by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 1
  · rw [low_bit _ _ _ hc hk, low_bit _ _ _ hd hk, low_bit _ _ _ he hk]
    by_cases h : c <;> by_cases h' : d <;> simp [h,h']
  · have hl : 1 ≤ k := by omega
    rw [high_bit _ _ _ hc hl, high_bit _ _ _ hd hl, high_bit _ _ _ he hl,
      Nat.testBit_and]

def put {n : ℕ} (f : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | j :: js => f j + 2 * put f js

def code {n : ℕ} (X : Finset (Fin n)) :=
  put (fun i => if i ∈ X then 1 else 0) (List.finRange n)

theorem code_inter {n : ℕ} (X Y : Finset (Fin n)) :
    code X &&& code Y = code (X ∩ Y) := by
  unfold code
  induction List.finRange n with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [mem_inter] at ih ⊢
    rw [and_digit, ih]

theorem nz_aux (X : Finset L) (j : L) (hx : j ∈ X) (l : List L) (hj : j ∈ l) :
    put (fun i => if i ∈ X then 1 else 0) l ≠ 0 := by
  induction l with
  | nil => exact (List.not_mem_nil hj).elim
  | cons i l ih =>
    rw [put]
    rcases List.mem_cons.mp hj with he | h
    · subst i
      rw [ite_eq_left hx]
      omega
    · have hp := ih h
      omega

theorem nz (X : Finset L) (j : L) (hx : j ∈ X) : code X ≠ 0 := by
  have hh : ∀ i : L, i ∈ List.finRange 31 := by decide +kernel
  exact nz_aux X j hx _ (hh j)

end Tiny


def money (p : P) (j : L) : ℕ := (amount.getD p.val []).getD j.val 0

def loadSum (s : Row) (j : L) := ∑ p ∈ s, money p j

def put (f : L → ℕ) : List L → ℕ
  | [] => 0
  | j :: js => f j + base * put f js

def pack (f : L → ℕ) := put f (List.finRange 31)
def shade (D : Finset L) (j : L) : ℕ := if j ∈ D then modulus else 0
def mask (D : Finset L) := pack (shade D)
def clip (D : Finset L) (f : L → ℕ) (j : L) : ℕ := if j ∈ D then f j else 0
def val (S : Row) (D : Finset L) := pack (clip D (loadSum S))
def freeLines (p : P) : Finset L := univ.filter (fun j => extended p j)

def forbidden (p : P) := (univ : Finset L).filter (fun j => ¬ extended p j)

def stream (f : P → ℕ) : List P → ℕ
  | [] => 0
  | p :: ps => f p + 4294967296 * stream f ps
def bundle (f : P → ℕ) := stream f (List.finRange 25)
def marker (E : Row) (p : P) := if p ∈ E then 2147483648 else 0
def flags (E : Row) := bundle (marker E)
def wordP (p : P) : WordP := (pack (money p), mask (freeLines p),
  Tiny.code (freeLines p), Tiny.code (forbidden p), flags {p})

def data := perm.map wordP
def verify (m : ℕ) := troute (data.drop 9) (data.take 9) m
  (val (univ.erase 2) univ) (mask univ) (Tiny.code (univ : Finset L)) 0

def amountOf (f : P → L → ℕ) (S : Row) (D : Finset L) : ℕ :=
  ∑ j ∈ D, ∑ p ∈ S, f p j

def score (S : Row) (D : Finset L) := amountOf money S D

theorem monotone (f : P → L → ℕ) {S T : Row} {D E : Finset L}
    (hs : S ⊆ T) (hd : D ⊆ E) : amountOf f S D ≤ amountOf f T E := by
  unfold amountOf
  refine le_trans (sum_le_sum (g:=fun j => ∑ p ∈ T, f p j) ?_) ?_
  · intro j _
    exact sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  · exact sum_le_sum_of_subset_of_nonneg hd (by intros; omega)

theorem score_small : score univ univ < modulus := by decide +kernel
theorem score_bound (S : Row) (D : Finset L) : score S D < modulus :=
  lt_of_le_of_lt (monotone money (subset_univ S) (subset_univ D)) score_small

theorem weight_bound (p : P) (j : L) : money p j < base := by
  have h := score_bound {p} {j}
  simpa [score,amountOf,base,modulus] using Nat.lt_succ_of_lt h

theorem col_bound (S : Row) (D : Finset L) (j : L) : clip D (loadSum S) j < base := by
  have h := score_bound S {j}
  unfold clip
  split
  · simpa [score,amountOf,loadSum,base,modulus] using Nat.lt_succ_of_lt h
  · decide +kernel


theorem low_bit (a b k : ℕ) (ha : a < base) (hk : k < 540) :
    (a + base*b).testBit k = a.testBit k := by
  have hm : (a + base*b) % 2^540 = a := by
    change (a + base*b) % base = a
    unfold base at *
    omega
  have h := Nat.testBit_mod_two_pow (a + base*b) 540 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < base) (hk : 540 ≤ k) :
    (a + base*b).testBit k = b.testBit (k-540) := by
  have hm : (a + base*b) >>> 540 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + base*b) / base = b
    unfold base at *
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-540)) hm
  simpa [Nat.testBit_shiftRight, show 540+(k-540)=k by omega,
    show k-540+540=k by omega] using h

theorem and_digit (a x y : ℕ) (c : Prop) [Decidable c] (ha : a < base) :
    (a + base*x) &&& ((if c then modulus else 0) + base*y) =
    (if c then a else 0) + base*(x &&& y) := by
  have hc : (if c then modulus else 0 : ℕ) < base := by split <;> decide +kernel
  have hd : (if c then a else 0) < base := by split <;> first | assumption | decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 540
  · rw [low_bit _ _ _ ha hk, low_bit _ _ _ hc hk, low_bit _ _ _ hd hk]
    have hall : ∀ i : Fin 540, (modulus : ℕ).testBit i.val = true := by decide +kernel
    have h : (modulus : ℕ).testBit k = true := hall ⟨k,hk⟩
    by_cases h' : c <;> simp [h', h]
  · have hl : 540 ≤ k := by omega
    rw [high_bit _ _ _ ha hl, high_bit _ _ _ hc hl, high_bit _ _ _ hd hl,
      Nat.testBit_and]


theorem and_pack (f : L → ℕ) (D : Finset L) (hf : ∀ j, f j < base) :
    pack f &&& mask D = pack (clip D f) := by
  unfold pack mask pack
  induction (List.finRange 31) with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [shade, clip] at ih ⊢
    rw [and_digit _ _ _ _ (hf j), ih]

theorem pack_add (f g : L → ℕ) :
    pack (fun j => f j + g j) = pack f + pack g := by
  unfold pack
  induction (List.finRange 31) with
  | nil => rfl
  | cons j js ih =>
    rw [put, put, put, ih]
    ring

theorem put_mod (f : L → ℕ) (l : List L) (hl : l.Nodup) :
    put f l % modulus = (∑ j ∈ l.toFinset, f j) % modulus := by
  induction l with
  | nil => simp [put]
  | cons j js ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hl
    have hh := ih hs
    rw [put, List.toFinset_cons, sum_insert (by simpa using hj)]
    have he : (f j + base * put f js) % modulus =
        (f j + put f js) % modulus := by unfold base modulus; omega
    rw [he, Nat.add_mod, hh, ← Nat.add_mod]

theorem decode (S : Row) (D : Finset L) : val S D % modulus = score S D := by
  have hn : (List.finRange 31).Nodup := by decide +kernel
  have hu : (List.finRange 31).toFinset = univ := by decide +kernel
  rw [val,pack,put_mod _ _ hn,hu]
  have hD : univ.filter (fun j => j ∈ D) = D := by ext; simp
  simp only [clip,← sum_filter,hD]
  exact Nat.mod_eq_of_lt (score_bound S D)


theorem erase_val (S : Row) (D : Finset L) (p : P) (hp : p ∈ S) :
    val S D - ((wordP p).1 &&& mask D) = val (S.erase p) D := by
  have he : clip D (loadSum S) =
      fun j => clip D (loadSum (S.erase p)) j + clip D (money p) j := by
    funext j
    by_cases hj : j ∈ D
    · simp only [clip, hj, ite_true, loadSum]
      exact (sum_erase_add _ (fun q => money q j) hp).symm
    · simp [clip, hj]
  change pack (clip D (loadSum S)) - (pack (money p) &&& mask D) = pack (clip D (loadSum (S.erase p)))
  rw [and_pack _ _ (weight_bound p), he, pack_add, Nat.add_sub_cancel]

theorem restrict_val (S : Row) (D : Finset L) (p : P) :
    val S D &&& (wordP p).2.1 = val S (D ∩ freeLines p) := by
  change pack (clip D (loadSum S)) &&& mask (freeLines p) = pack (clip (D ∩ freeLines p) (loadSum S))
  rw [and_pack _ _ (col_bound S D)]
  refine congrArg pack ?_
  funext j
  by_cases hj : j ∈ freeLines p <;> simp [clip, hj]

theorem restrict_mask (D : Finset L) (p : P) :
    mask D &&& (wordP p).2.1 = mask (D ∩ freeLines p) := by
  have h : ∀ j, shade D j < base := by
    intro j
    unfold shade
    split <;> decide +kernel
  change pack (shade D) &&& mask (freeLines p) = pack (shade (D ∩ freeLines p))
  rw [and_pack _ _ h]
  refine congrArg pack ?_
  funext j
  by_cases hj : j ∈ freeLines p <;> simp [clip, shade, hj]


abbrev Slot := Fin 45
def step (s : Slot) : ℕ := 2 ^ (12*s.val)
def limit (s : Slot) : ℕ := 2 ^ (12*s.val+12)
def low (s : Slot) (p : P) (j : L) := money p j % limit s
def price (s : Slot) (p : P) (j : L) : ℕ := low s p j / step s

theorem clear_bits : ∀ s : Slot, ∀ b : Fin 4,
    topMask.testBit (12*s.val+8+b.val) = true := by decide +kernel

theorem upper_digit (s : Slot) (n : ℕ) (h : n &&& topMask = 0) :
    n % limit s < step s * 256 := by
  let a := 12*s.val
  have he : n % (2^(a+12)) = n % (2^(a+8)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hk : k < a+8
    · simp [hk, show k < a+12 by omega]
    by_cases hl : k < a+12
    · let b : Fin 4 := ⟨k-(a+8),by omega⟩
      have hb : topMask.testBit k = true := by
        have hh := clear_bits s b
        change topMask.testBit (a+8+(k-(a+8))) = true at hh
        rwa [show a+8+(k-(a+8))=k by omega] at hh
      have ht := congrArg (fun m : ℕ => m.testBit k) h
      simp [Nat.testBit_and,hb] at ht
      simp [ht]
    · simp [hk,hl]
  change n % (2^(a+12)) < 2^a * 2^8
  rw [he,← pow_add]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))


theorem low_total : ∀ s : Slot, amountOf (low s) univ univ < limit s := by
  decide +kernel

theorem mod_sum {α : Type} (D : Finset α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ x, f x % m = g x % m) :
    (∑ x ∈ D, f x) % m = (∑ x ∈ D, g x) % m := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [sum_insert hx,sum_insert hx,Nat.add_mod,h,ih,← Nat.add_mod]

theorem low_amount (s : Slot) (S : Row) (D : Finset L) :
    score S D % limit s = amountOf (low s) S D := by
  have hh : amountOf (low s) S D < limit s :=
    lt_of_le_of_lt (monotone _ (subset_univ S) (subset_univ D)) (low_total s)
  calc
    _ = amountOf (low s) S D % limit s := by
      apply mod_sum
      intro j
      apply mod_sum
      intro p
      simp [low]
    _ = _ := Nat.mod_eq_of_lt hh

theorem bounded (s : Slot) (S : Row) (D : Finset L)
    (h : score S D &&& topMask = 0) : amountOf (price s) S D ≤ 255 := by
  have hh := upper_digit s _ h
  rw [low_amount] at hh
  have he : step s * amountOf (price s) S D ≤ amountOf (low s) S D := by
    unfold amountOf
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_sum]
    exact sum_le_sum (fun p _ => Nat.mul_div_le (low s p j) (step s))
  have hl := lt_of_le_of_lt he hh
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hl)


/- Pack the 25 tests for a forbidden intersection into 25 fields of
   width 32. The carry into bit 31 says the intersection is nonempty. -/

namespace Tiny

theorem upper (D : Finset L) : code D < 2147483648 := by
  have hh (l : List L) :
      put (fun i => if i ∈ D then 1 else 0) l < 2 ^ l.length := by
    induction l with
    | nil => simp [put]
    | cons i l ih =>
      rw [put,List.length_cons,Nat.pow_succ]
      split <;> omega
  have hn := hh (List.finRange 31)
  have he : (List.finRange 31).length = 31 := by decide +kernel
  rw [he] at hn
  exact hn

end Tiny

theorem chunk (n a b c x y : ℕ) (hn : n = 31 ∨ n = 32) (ha : a < 2^n) (hb : b < 2^n)
    (hc : c < 2^n) (he : a &&& b = c) :
    (a + 2^n * x) &&& (b + 2^n * y) = c + 2^n * (x &&& y) := by
  have lo (r u k : ℕ) (hr : r < 2^n) (hk : k < n) :
      (r + 2^n*u).testBit k = r.testBit k := by
    have hm : (r + 2^n*u) % 2^n = r := by
      rcases hn with h | h <;> subst n <;> omega
    have h := Nat.testBit_mod_two_pow (r + 2^n*u) n k
    rw [hm, decide_eq_true hk, Bool.true_and] at h
    exact h.symm
  have hi (r u k : ℕ) (hr : r < 2^n) (hk : n ≤ k) :
      (r + 2^n*u).testBit k = u.testBit (k-n) := by
    have hm : (r + 2^n*u) >>> n = u := by
      rw [Nat.shiftRight_eq_div_pow]
      rcases hn with h | h <;> subst n <;> omega
    have h := congrArg (fun x : ℕ => x.testBit (k-n)) hm
    simpa [Nat.testBit_shiftRight, show n+(k-n)=k by omega,
      show k-n+n=k by omega] using h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < n
  · rw [lo _ _ _ ha hk, lo _ _ _ hb hk, lo _ _ _ hc hk, ← he, Nat.testBit_and]
  · have hl : n ≤ k := by omega
    rw [hi _ _ _ ha hl, hi _ _ _ hb hl, hi _ _ _ hc hl, Nat.testBit_and]

theorem bundle_and (f g h : P → ℕ)
    (hf : ∀ p, f p < 4294967296) (hg : ∀ p, g p < 4294967296)
    (hh : ∀ p, h p < 4294967296) (he : ∀ p, f p &&& g p = h p) :
    bundle f &&& bundle g = bundle h := by
  unfold bundle
  induction (List.finRange 25) with
  | nil => simp [stream]
  | cons p l ih =>
    rw [stream,stream,stream,← ih]
    exact chunk 32 _ _ _ _ _ (.inr rfl) (hf p) (hg p) (hh p) (he p)

theorem bundle_add (f g : P → ℕ) :
    bundle f + bundle g = bundle (fun p => f p + g p) := by
  unfold bundle
  induction (List.finRange 25) with
  | nil => rfl
  | cons p l ih =>
    rw [stream,stream,stream,← ih]
    ring

theorem bundle_const (d : ℕ) :
    d * repeatMask = bundle (fun _ => d) := by
  have he : repeatMask = bundle (fun _ => 1) := by decide +kernel
  rw [he]
  unfold bundle
  induction (List.finRange 25) with
  | nil => simp [stream]
  | cons p l ih =>
    rw [stream,stream, mul_add, mul_one, mul_left_comm, ih]

theorem marker_lt (E : Row) (p : P) : marker E p < 4294967296 := by
  unfold marker
  split <;> decide

theorem add_flags (E : Row) (p : P) (h : p ∉ E) :
    flags E + (wordP p).2.2.2.2 = flags (insert p E) := by
  change bundle (marker E) + bundle (marker {p}) = bundle (marker (insert p E))
  rw [bundle_add]
  refine congrArg bundle ?_
  funext q
  by_cases hh : q = p <;> simp [marker,hh,h]

theorem gate (a : ℕ) (hl : a ≠ 0) (hu : a < 2147483648) :
    (a+2147483647) &&& 2147483648 = 2147483648 := by
  have he := chunk 31 (a-1) 0 0 1 1 (.inl rfl) (by omega) (by decide) (by decide) (by simp)
  rw [show a-1+2^31*1 = a+2147483647 by omega] at he
  exact he

theorem gate_ok (E : Row) (D : Finset L)
    (he : ∀ p ∈ E, Tiny.code D &&& Tiny.code (forbidden p) ≠ 0) :
    signal (Tiny.code D) &&& flags E = flags E := by
  have hm : panel = bundle (fun p => Tiny.code (forbidden p)) := by decide +kernel
  have ht : sentry = bundle (fun _ => 2147483647) := by decide +kernel
  have hh (L' : Finset L) : Tiny.code L' < 4294967296 :=
    lt_trans (Tiny.upper _) (by decide)
  have hi := bundle_and (fun _ => Tiny.code D) (fun p => Tiny.code (forbidden p))
    (fun p => Tiny.code (D ∩ forbidden p)) (fun _ => hh _) (fun _ => hh _)
      (fun _ => hh _) (fun p => Tiny.code_inter D (forbidden p))
  rw [signal,bundle_const,hm,ht,hi,bundle_add,flags]
  refine bundle_and _ _ _ ?_ (marker_lt E) (marker_lt E) ?_
  · intro p
    have h := Tiny.upper (D ∩ forbidden p)
    omega
  · intro p
    by_cases hp : p ∈ E
    · have h := he p hp
      rw [Tiny.code_inter] at h
      rw [marker,ite_eq_left hp]
      exact gate _ h (Tiny.upper _)
    · simp [marker,hp]


def maximal (X : Row) (Y : Finset L) (S : Row) :=
  ∀ p ∈ S, (∀ j ∈ Y, extended p j) → p ∈ X

def excluded (Y : Finset L) (S E : Row) :=
  ∀ p ∈ E, p ∉ S ∧ ∀ D : Finset L, Y ⊆ D →
    Tiny.code D &&& Tiny.code (forbidden p) ≠ 0

theorem hits {p : P} {X S : Row} {Y : Finset L} (h : maximal X Y S)
    (hp : p ∈ S) (hx : p ∉ X) (D : Finset L) (hd : Y ⊆ D) :
    Tiny.code D &&& (wordP p).2.2.2.1 ≠ 0 := by
  have hh : ¬ ∀ j ∈ Y, extended p j := fun he => hx (h p hp he)
  push Not at hh
  obtain ⟨j,hj,hf⟩ := hh
  change Tiny.code D &&& Tiny.code (forbidden p) ≠ 0
  rw [Tiny.code_inter]
  exact Tiny.nz _ j (mem_inter.mpr ⟨hd hj,mem_filter.mpr ⟨mem_univ _, hf⟩⟩)

theorem restrict_tiny (D : Finset L) (p : P) :
    Tiny.code D &&& (wordP p).2.2.1 = Tiny.code (D ∩ freeLines p) :=
  Tiny.code_inter D (freeLines p)

theorem sound (s : Slot) (X : Row) (Y : Finset L)
    (hz : ∀ p ∈ X, ∀ j ∈ Y, extended p j)
    (l : List P) (S : Row) (D : Finset L) (E : Row)
    (hs : X ⊆ S) (hd : Y ⊆ D) (hm : maximal X Y S) (he : excluded Y S E)
    (hn : l.Nodup) (hl : ∀ p ∈ l, p ∈ S)
    (hc : test (l.map wordP) (val S D) (mask D) (Tiny.code D) (flags E) = true) :
    amountOf (price s) X Y ≤ 255 := by
  induction l generalizing S D E with
  | nil =>
    simp only [List.map_nil, test, decode, decide_eq_true_eq] at hc
    exact le_trans (monotone _ hs hd) (bounded s S D hc)
  | cons p l ih =>
    obtain ⟨hp, hnl⟩ := List.nodup_cons.mp hn
    have hps := hl p (List.mem_cons_self ..)
    have hls : ∀ q ∈ l, q ∈ S := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, test] at hc
    split at hc
    next h =>
      rw [decode] at h
      exact le_trans (monotone _ hs hd) (bounded s S D h)
    next _ =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨hlc,hrc⟩ := hc
      by_cases hx : p ∈ X
      · have ht : Y ⊆ D ∩ freeLines p :=
          fun j hj => mem_inter.mpr ⟨hd hj, mem_filter.mpr ⟨mem_univ _, hz p hx j hj⟩⟩
        rw [restrict_val, restrict_mask, restrict_tiny] at hrc
        have ha := gate_ok E (D ∩ freeLines p) (fun q hq => (he q hq).2 _ ht)
        rw [ite_eq_left ha] at hrc
        exact ih S _ E hs ht hm he hnl hls hrc
      · have hpe : p ∉ E := fun h => (he p h).1 hps
        rw [ite_eq_right (hits hm hps hx D hd),erase_val _ _ _ hps,add_flags E p hpe] at hlc
        refine ih (S.erase p) D _ ?_ hd ?_ ?_ hnl ?_ hlc
        · intro q hq
          exact mem_erase.mpr ⟨fun h => hx (h ▸ hq), hs hq⟩
        · intro q hq
          exact hm q (mem_of_mem_erase hq)
        · intro a ha
          rcases mem_insert.mp ha with h | h
          · rw [h]
            exact ⟨notMem_erase _ _, hits hm hps hx⟩
          · exact ⟨fun h' => (he a h).1 (mem_of_mem_erase h'), (he a h).2⟩
        · intro q hq
          exact mem_erase.mpr ⟨fun h => hp (h ▸ hq), hls q hq⟩


theorem gatherP (front back : List WordP) (v y d : ℕ) (e : ℕ)
    (h : ∀ m < 2 ^ front.length, troute back front m v y d e = true) :
    test (front ++ back) v y d e = true := by
  induction front generalizing v y d e with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append, test]
    split
    · rfl
    · rw [Bool.and_eq_true]
      constructor
      · split
        · rfl
        · apply ih
          intro m hm
          have h' := h (2*m) (by rw [List.length_cons, Nat.pow_succ]; omega)
          rw [troute, ite_eq_left (by omega : 2*m%2=0), show 2*m/2=m by omega] at h'
          exact h'
      · split
        · apply ih
          intro m hm
          have h' := h (2*m+1) (by rw [List.length_cons, Nat.pow_succ]; omega)
          rw [troute, ite_eq_right (by omega : ¬ (2*m+1)%2=0), show (2*m+1)/2=m by omega] at h'
          exact h'
        · rfl


def fullTest := test data (val (univ.erase 2) univ) (mask univ) (Tiny.code (univ : Finset L)) (flags ∅)
def rowFee (s : Slot) (p : P) := price s p 30
def cellFee (s : Slot) (p : P) (j : J) := price s p j.castSucc

theorem row30 : ∀ p : P, extended p 30 := by decide +kernel
theorem perm_ok : perm.Nodup ∧ (∀ p ∈ perm, p ≠ 2) := by decide +kernel

theorem cap (hc : fullTest = true) (s : Slot) (X : Row) (D : Col)
    (hx : 2 ∉ X) (hz : ∀ p ∈ X, ∀ j ∈ D, free p j) :
    (∑ p ∈ X, (rowFee s p + ∑ j ∈ D, cellFee s p j)) ≤ 255 := by
  let Y : Finset L := insert 30 (D.image Fin.castSucc)
  have he : ∀ p ∈ X, ∀ j ∈ Y, extended p j := by
    intro p hp j hj
    rcases mem_insert.mp hj with h|h
    · rw [h]; exact row30 p
    · obtain ⟨k,hk,hk'⟩ := mem_image.mp h
      rw [← hk']
      exact hz p hp k hk
  have hs : X ⊆ univ.erase 2 :=
    fun p hp => mem_erase.mpr ⟨fun h => hx (h ▸ hp),mem_univ _⟩
  let X' := (univ.erase (2 : P)).filter (fun p => ∀ j ∈ Y, extended p j)
  have he' : ∀ p ∈ X', ∀ j ∈ Y, extended p j := fun _ h => (mem_filter.mp h).2
  have hm : maximal X' Y (univ.erase 2) := fun _ hp h => mem_filter.mpr ⟨hp,h⟩
  have hee : excluded Y (univ.erase 2) ∅ := by intro p h; exact (notMem_empty _ h).elim
  have h' := sound s X' Y he' perm (univ.erase 2) univ ∅
    (filter_subset _ _) (subset_univ _) hm hee
    perm_ok.1 (fun p hp => mem_erase.mpr ⟨perm_ok.2 p hp,mem_univ _⟩) hc
  have hxx : X ⊆ X' := fun p hp => mem_filter.mpr ⟨hs hp,he p hp⟩
  have h := le_trans (monotone (price s) hxx (Subset.refl Y)) h'
  have h30 : (30 : L) ∉ D.image Fin.castSucc := by
    intro hm
    obtain ⟨k,_,he⟩ := mem_image.mp hm
    have hh := congrArg Fin.val he
    change k.val = 30 at hh
    exact Nat.ne_of_lt k.isLt hh
  have hi : Set.InjOn (Fin.castSucc : J → L) ↑D := by
    intro a _ b _ he
    have he' := congrArg Fin.val he
    exact Fin.ext he'
  apply le_trans _ h
  apply le_of_eq
  unfold amountOf
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show Y = insert 30 (D.image Fin.castSucc) from rfl, sum_insert h30, sum_image hi]
  rfl


def initialAmount : ℕ := 0x4304203604004404704304103d03e04603e04004a04504904104a03a05104b04c03e04903903d04404404004204504904704b04f04f03d04204504203504003d03c03a06306306205105804f06306c04505b06106905a06c06205f06506204005905f05606e06305805b06606906905806606305106206105d05f06606206007205305105705d04003f04005505404f05803a05f03f04604405105204c03d03603705704804c05304c05105d05e05605704b05e06103f04a04504404104b04903b04506106304c06205806e06c06806906b05b06206206206e05b06206a06606506906605f05d05a05c05605406905a05e05406005f05a05206906706506706906a06706506e05f06c06306f06804204604103a04304503e04504604604804804404f03a04003e04304103b03903d04903b04e04203e03c03a04204303f04703e03b03e03b04503b04404c04204403d04102702c03303503103d03402b02902403c03703002f03102902902c02d03d03803d04203f03703803d03303603103d02b02c02b03502d03002802802903202903103403104f05005904c04b05e03e06005d06306203d03903b05405205205505606006006604906105404b05105006504f05304e05804d04e05203c04805d03a06d04d05705405105905404e05105605104604b05c04e05604a04e04a05005805904f04e05505d05804c04704e05b05305704b04f04d05405105505705805004004604d04505305505305105105605304a04a04204204604304204704f04c04d04004d04904b04b04204804104305104504304504104805404305904605704c05404903b04804004004703f03f04e05806005505d04f05d05804e05405505a05305304e05505405405305d05b04f05305805806605a05705c05c06306104b06105705304e04f05504d05205605405605305d05304d05005405104004b04d05105004f04604a04704f04705505704c04804a05204f04c05805a05205404d05b05204c04704a04804a04d04905204805505c05405705004b06004204d04605704e05405005205905a05a05905c05504905005305905404804b05b05903803a04a04c05304b04706205305505404d04305105802d04404104104105004f04b04d04c04804605104904f04204504904404c04705004704504204403f05e04204f04f04d04604605204c04304f04603f04105004d05704e05605705505004c03b03e04703b03504804604c04c04b04304105704b04f05205805104a03e03d04005004204f05504e04905303d04904f05504e04f05205104703e04803d03704a04303e04d04805e05a06104405c04d05205505c05805405605804a05105105105b05306103a05705905305505705305904e04b05604304b04505605b05705805205505105105e07006c06006105706505105f05006006906606006405606606e06305706506806e04f06004f05505e05706105e06406605906f06906905507705607705c05805e05805a05204a05006005005605f04e05404f04f06305805c04e05305104a05604a05605105205005506206405905b05a05905204f05705105006005e05505d05a05304f05d05c04804404604404e04c04d04d04f05803c04504303e03d04704d04b04604304003e04004a03903c03e03703a03a03604903f04403c04005b04a05604803b04904404304e04204204103f04e05105b04f04d03503604e04504d03b03b04b04e05f03f03a03e04d02804103d02e04003503c03f03703c03b03a03504705004804205a04904804604604e05105b05405704804c04a04605503b04b05604b04405205305405203f03c03a05a03602a05e05303d03303a03306103b05c04c05904304804a04c04b06006206205405805a05a05405b05805005406305305405a05505405605304a04b05904b04d05005305504f04e04904a05f04f04c05505105205305604d05304d04f04d04c05a05206305904f06a05d06104e04905605505505c05205a04f05c04e05e05205b05305e05904d05705905b05304f04d05405005d05605705605405a05505905805b06206206005c04804204304303f03f04404604d04604304e04504804904804d04b04c04904a04603d04c04004204f04805404404d05504404f05505103903a04103904a04504103803804704204804d05003f04e04905205605304003c03f05505604c04704704c04b04905404c05805804f05504e05105004605004b04604b04905604a05005004d04d05204805805805205205505d05005a04604c04c05305305205205004c04c05604e04b04906404505304d05404e05104705005205205005305205b05305a05706305105105305404804f05305304705705705205105705905f05505105905905205906005c05405405b05705204f05505d05305105705305505105005404c04f05505104704704f04d04d04c04f05705a04804905005405105504d05305d04e05605604c06806105205905805405905b04c05305a05605005c05a05004f05e05f06305205505205304705405405304003f04503b04204e04404404704204305304c04f04204103c03c04204704404704604504f04203c04b04605b05203e04b03b04404004c04b04204404803e03503c04704504204304803e04004a03d03804704903e03d03b04203e04403b03504104604603505404404104d04004104004203b03e04403f03d03b03b04f04203a04805304b03f05405105404905205405805405d05304604a05604b05304f05705405705005405505104305105505505705e04e04b05105605105304c06106004f05d05405605b05405005005305005605805005405705504905205204905104f04b04504404c05105005105c05105805805d05605305404e04b04e04d04704a05705205505605105504a057050
def initialMask : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem start_ok : val (univ.erase 2) univ = initialAmount ∧
    mask univ = initialMask ∧ Tiny.code (univ : Finset L) = 2147483647 ∧ flags ∅ = 0 := by
  decide +kernel

def part (m : ℕ) := troute (data.drop 9) (data.take 9) m initialAmount initialMask 2147483647 0
def slice0 : List ℕ := [0,101]
theorem slice0_ok : slice0.all part = true := by decide +kernel

def slice1 : List ℕ := [32,65,231]
theorem slice1_ok : slice1.all part = true := by decide +kernel

def slice2 : List ℕ := [1,24,311]
theorem slice2_ok : slice2.all part = true := by decide +kernel

def slice3 : List ℕ := [16,257,361]
theorem slice3_ok : slice3.all part = true := by decide +kernel

def slice4 : List ℕ := [256,320,39]
theorem slice4_ok : slice4.all part = true := by decide +kernel

def slice5 : List ℕ := [8,33,263]
theorem slice5_ok : slice5.all part = true := by decide +kernel

def slice6 : List ℕ := [2,5,58]
theorem slice6_ok : slice6.all part = true := by decide +kernel

def slice7 : List ℕ := [4,48,416,510]
theorem slice7_ok : slice7.all part = true := by decide +kernel

def slice8 : List ℕ := [128,260,148,415]
theorem slice8_ok : slice8.all part = true := by decide +kernel

def slice9 : List ℕ := [64,20,28,470]
theorem slice9_ok : slice9.all part = true := by decide +kernel

def slice10 : List ℕ := [144,136,12,485]
theorem slice10_ok : slice10.all part = true := by decide +kernel

def slice11 : List ℕ := [130,34,68,106]
theorem slice11_ok : slice11.all part = true := by decide +kernel

def slice12 : List ℕ := [160,40,66,332]
theorem slice12_ok : slice12.all part = true := by decide +kernel

def slice13 : List ℕ := [264,9,288,281,463]
theorem slice13_ok : slice13.all part = true := by decide +kernel

def slice14 : List ℕ := [132,3,272,386]
theorem slice14_ok : slice14.all part = true := by decide +kernel

def slice15 : List ℕ := [96,17,192,81]
theorem slice15_ok : slice15.all part = true := by decide +kernel

def slice16 : List ℕ := [18,258,36,289,383]
theorem slice16_ok : slice16.all part = true := by decide +kernel

def slice17 : List ℕ := [6,72,80,268,414]
theorem slice17_ok : slice17.all part = true := by decide +kernel

def slice18 : List ℕ := [10,129,384,196,337,471]
theorem slice18_ok : slice18.all part = true := by decide +kernel

def slice19 : List ℕ := [13,276,56,67,322,295]
theorem slice19_ok : slice19.all part = true := by decide +kernel

def slice20 : List ℕ := [97,21,76,168,265,308,381]
theorem slice20_ok : slice20.all part = true := by decide +kernel

def slice21 : List ℕ := [176,84,259,208,146,22,359]
theorem slice21_ok : slice21.all part = true := by decide +kernel

def slice22 : List ℕ := [388,328,134,280,138,200,443]
theorem slice22_ok : slice22.all part = true := by decide +kernel

def slice23 : List ℕ := [98,352,70,262,273,193,496]
theorem slice23_ok : slice23.all part = true := by decide +kernel

def slice24 : List ℕ := [25,162,133,336,52,73,38]
theorem slice24_ok : slice24.all part = true := by decide +kernel

def slice25 : List ℕ := [224,448,88,37,7,321,49]
theorem slice25_ok : slice25.all part = true := by decide +kernel

def slice26 : List ℕ := [392,41,296,400,152,44,261,297,375]
theorem slice26_ok : slice26.all part = true := by decide +kernel

def slice27 : List ℕ := [304,292,137,26,385,82,145,164]
theorem slice27_ok : slice27.all part = true := by decide +kernel

def slice28 : List ℕ := [324,50,290,131,100,161,14,69,284]
theorem slice28_ok : slice28.all part = true := by decide +kernel

def slice29 : List ℕ := [112,178,140,456,42,74,266,344,194,29]
theorem slice29_ok : slice29.all part = true := by decide +kernel

def slice30 : List ℕ := [19,35,135,201,11,228,390,45,86,464,274]
theorem slice30_ok : slice30.all part = true := by decide +kernel

def slice31 : List ℕ := [354,78,53,170,23,89,270,104,204,57,300,269,358]
theorem slice31_ok : slice31.all part = true := by decide +kernel

def slice32 : List ℕ := [240,165,212,15,209,330,225,166,452,323,169,116,313,139]
theorem slice32_ok : slice32.all part = true := by decide +kernel

def slice33 : List ℕ := [277,480,198,312,75,184,83,404,102,267,353,99,393,340,401,217]
theorem slice33_ok : slice33.all part = true := by decide +kernel

def slice34 : List ℕ := [113,147,92,368,197,305,326,150,396,77,424,387,114,241,118,278,46,188]
theorem slice34_ok : slice34.all part = true := by decide +kernel

def slice35 : List ℕ := [54,329,389,90,141,177,210,232,216,71,420,394,450,91,291,418,294,338,85,417,214]
theorem slice35_ok : slice35.all part = true := by decide +kernel

def slice36 : List ℕ := [202,395,195,154,422,432,149,108,449,142,120,402,27,226,425,60,105,408,293,334,275,472,302,151,370]
theorem slice36_ok : slice36.all part = true := by decide +kernel

def slice37 : List ℕ := [79,360,172,298,61,230,87,233,457,345,301,426,271,186,391,143,331,180,229,242,203,309,433,153,30,121,356,488,163,110,497,348]
theorem slice37_ok : slice37.all part = true := by decide +kernel

def slice38 : List ℕ := [316,94,244,117,173,282,460,182,211,458,376,372,205,346,484,167,306,482,43,181,441,430,115,468,310,31,398,403,51,236,47,206,355,283,421,436,174,285,122,317,434,199,427,504]
theorem slice38_ok : slice38.all part = true := by decide +kernel

def slice39 : List ℕ := [362,179,185,62,325,279,155,55,246,342,109,454,171,369,428,95,156,406,59,249,374,213,465,126,299,481,124,314,93,245,405,459,500,119,440,409,243,347,220,486,366,286,419,219,505,103,364,438,399,466,498,227,183,490,333,339,397,123,218,303,377,318,489,234,335,451,429,327,378,431,175,423,215,237,63,469]
theorem slice39_ok : slice39.all part = true := by decide +kernel

def slice40 : List ℕ := [248,207,437,107,187,412,315,341,453,473,442,307,350,435,462,407,380,125,410,411,157,287,159,492,238,158,382,502,247,373,111,235,501,127,494,483,499,190,476,250,363,474,189,357,371,379,221,444,491,251,319,506,222,445,439,446,343,461,475,467,455,191,223,349,507,252,351,254,365,493,447,508,367,487,239,253,509,413,495,503,255,477,478,479,511]
theorem slice40_ok : slice40.all part = true := by decide +kernel

def groups := slice0 ++ slice1 ++ slice2 ++ slice3 ++ slice4 ++ slice5 ++ slice6 ++ slice7 ++ slice8 ++ slice9 ++ slice10 ++ slice11 ++ slice12 ++ slice13 ++ slice14 ++ slice15 ++ slice16 ++ slice17 ++ slice18 ++ slice19 ++ slice20 ++ slice21 ++ slice22 ++ slice23 ++ slice24 ++ slice25 ++ slice26 ++ slice27 ++ slice28 ++ slice29 ++ slice30 ++ slice31 ++ slice32 ++ slice33 ++ slice34 ++ slice35 ++ slice36 ++ slice37 ++ slice38 ++ slice39 ++ slice40

theorem groups_ok : groups.all part = true := by
  simp only [groups, List.all_append, Bool.and_true,
    slice0_ok,
    slice1_ok,
    slice2_ok,
    slice3_ok,
    slice4_ok,
    slice5_ok,
    slice6_ok,
    slice7_ok,
    slice8_ok,
    slice9_ok,
    slice10_ok,
    slice11_ok,
    slice12_ok,
    slice13_ok,
    slice14_ok,
    slice15_ok,
    slice16_ok,
    slice17_ok,
    slice18_ok,
    slice19_ok,
    slice20_ok,
    slice21_ok,
    slice22_ok,
    slice23_ok,
    slice24_ok,
    slice25_ok,
    slice26_ok,
    slice27_ok,
    slice28_ok,
    slice29_ok,
    slice30_ok,
    slice31_ok,
    slice32_ok,
    slice33_ok,
    slice34_ok,
    slice35_ok,
    slice36_ok,
    slice37_ok,
    slice38_ok,
    slice39_ok,
    slice40_ok]

theorem groups_full : ∀ i : Fin 512, i.val ∈ groups := by decide +kernel

theorem finish (h : ∀ m < 512, part m = true) : fullTest = true := by
  have hn : (data.take 9).length = 9 := by decide +kernel
  have hh : ∀ m < 2 ^ (data.take 9).length,
      troute (data.drop 9) (data.take 9) m initialAmount initialMask 2147483647 0 = true := by
    intro m hm
    rw [hn] at hm
    exact h m hm
  have hc := gatherP _ _ _ _ _ _ hh
  rw [List.take_append_drop] at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := start_ok
  unfold fullTest
  rw [h₁,h₂,h₃,h₄]
  exact hc

theorem certificate : fullTest = true :=
  finish (fun m h => List.all_eq_true.mp groups_ok m (groups_full ⟨m,h⟩))

end Channel


namespace TwinPoints
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/- 21 remaining supports have direct rational witnesses.
   The rest are excluded by pricing rows and cells. -/
abbrev Coeff := ℤ × ℤ × ℤ
def direction (a : Coeff) (X Y : Row) (p : P) :=
  a.1 * (∑ j ∈ cols B, TripleGram.I p j) +
  a.2.1 * (∑ j ∈ cols X, TripleGram.I p j) +
  a.2.2 * (∑ j ∈ cols Y, TripleGram.I p j)

def net (a : Coeff) (X Y : Row) :=
  2*100000*direction a X Y 2 - ∑ p, (direction a X Y p)^2

def improves (a : Coeff) (X Y : Row) : Prop :=
  let h := (X.card : ℤ)
  let k := (Y.card : ℤ)
  219*h*k*100000^2 < 500*(h+k)*100000^2 + 100*h*k*net a X Y

instance (a : Coeff) (X Y : Row) : Decidable (improves a X Y) := by
  unfold improves
  infer_instance

def fails (X Y : Row) : Prop :=
  ∀ u v w : ℚ, 5*(1/4 + (1:ℚ)/X.card + 1/Y.card) +
    gain (cols B) (cols X) (cols Y) u v w ≤ 86/25

theorem real_direction (a : Coeff) (X Y : Row) (p : P) :
    value (cols B) (cols X) (cols Y) (a.1/100000) (a.2.1/100000) (a.2.2/100000) p =
      (1/100000) * (direction a X Y p : ℚ) := by
  simp only [value,vec,TripleGram.T_cast,direction]
  push_cast
  ring

theorem real_gain (a : Coeff) (X Y : Row) :
    gain (cols B) (cols X) (cols Y) (a.1/100000) (a.2.1/100000) (a.2.2/100000) =
      (net a X Y : ℚ) / 100000^2 := by
  unfold gain net
  simp only [real_direction,mul_pow,← mul_sum]
  push_cast
  ring

theorem direct (a : Coeff) (X Y : Row) (hx : 2 ∈ X) (hy : 2 ∈ Y)
    (hf : fails X Y) (hc : improves a X Y) : False := by
  have hh : 0 < (X.card : ℚ) := by exact_mod_cast (card_pos.mpr ⟨2,hx⟩)
  have hk : 0 < (Y.card : ℚ) := by exact_mod_cast (card_pos.mpr ⟨2,hy⟩)
  have he := hf (a.1/100000) (a.2.1/100000) (a.2.2/100000)
  rw [real_gain] at he
  have hu : 219*(X.card:ℚ)*Y.card*100000^2 <
      500*((X.card:ℚ)+Y.card)*100000^2 + 100*X.card*Y.card*(net a X Y:ℚ) := by
    unfold improves at hc
    exact_mod_cast hc
  field_simp at he
  linarith only [hu,he]


def openCols (X : Row) : Col := univ.filter (fun j => ∀ p ∈ X, inc p j = false)
def anchor : Row := {0,4,5,6,14,21}
def fee (r : P → ℕ) (v : P → J → ℕ) (X : Row) :=
  ∑ p ∈ X, (r p + ∑ j ∈ openCols X, v p j)
def demand (r : P → ℕ) (v : P → J → ℕ) :=
  ∑ p, (3*r p + ∑ j, if inc p j = false then v p j else 0)

def budget (X Y : Row) :=
  ∀ (r : P → ℕ) (v : P → J → ℕ) (k : ℕ),
    (∀ s e, rect s e → 2 ∉ s → fee r v s ≤ k) →
    demand r v ≤ 10*k + fee r v anchor + fee r v B + fee r v X + fee r v Y

def excessPrice (s : Channel.Slot) (X Y : Row) : Prop :=
  let r := Channel.rowFee s
  let v := Channel.cellFee s
  10*255 + fee r v anchor + fee r v B + fee r v X + fee r v Y < demand r v

instance (s : Channel.Slot) (X Y : Row) : Decidable (excessPrice s X Y) := by
  unfold excessPrice
  infer_instance

theorem open_cols (X : Row) : openCols X = cols X := by
  ext j
  simp only [openCols,cols,mem_filter,inc_ok]

theorem priced (hc : Channel.fullTest = true) (s : Channel.Slot)
    (X Y : Row) (hb : budget X Y) (he : excessPrice s X Y) : False := by
  have ha : ∀ T e, rect T e → 2 ∉ T → fee (Channel.rowFee s) (Channel.cellFee s) T ≤ 255 := by
    intro T _ _ h
    rw [fee,open_cols]
    exact Channel.cap hc s T (cols T) h (fun p hp j hj => (mem_filter.mp hj).2 p hp)
  exact (not_lt_of_ge (hb _ _ _ ha)) he


abbrev Label := Channel.Slot ⊕ Coeff
def labels : List Label := [.inl 0, .inl 1, .inr (63,49,50), .inl 2, .inl 3, .inl 4, .inr (72,66,84), .inr (63,62,66), .inl 5, .inl 6, .inl 7, .inl 8, .inr (48,43,34), .inr (57,47,58), .inl 9, .inl 10, .inr (48,41,36), .inl 11, .inl 12, .inl 13, .inr (72,66,83), .inr (63,62,66), .inr (63,62,66), .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inr (62,59,41), .inr (65,50,48), .inl 19, .inl 20, .inr (46,40,39), .inr (62,59,41), .inl 21, .inl 22, .inr (72,83,66), .inr (63,66,62), .inl 23, .inl 24, .inl 25, .inr (62,60,52), .inl 26, .inl 27, .inl 28, .inr (63,50,49), .inr (66,77,56), .inl 29, .inl 30, .inl 31, .inl 32, .inl 33, .inl 34, .inl 35, .inr (58,60,46), .inl 36, .inl 37, .inr (68,82,61), .inl 38, .inl 39, .inl 40, .inl 41, .inl 42, .inl 43, .inr (65,48,50), .inl 44]
def label (s : Slot) := labels.getD s.val (.inl 0)

def action (b : Pair) : Label → Prop
  | .inl t => excessPrice t b.1 b.2
  | .inr a => improves a b.1 b.2

instance (b : Pair) (l : Label) : Decidable (action b l) := by
  cases l <;> unfold action <;> infer_instance

theorem checked : ∀ s : Slot, action (sample s) (label s) := by decide +kernel

theorem verdict (hc : Channel.fullTest = true) (X Y : Row)
    (hx : 2 ∈ X) (hy : 2 ∈ Y) (hf : fails X Y) (hb : budget X Y)
    (hs : ∃ s : Slot, sample s = (X,Y)) : False := by
  obtain ⟨s,hs⟩ := hs
  have ha := checked s
  rw [hs] at ha
  cases he : label s with
  | inl t =>
    rw [he] at ha
    exact priced hc t X Y hb ha
  | inr a =>
    rw [he] at ha
    exact direct a X Y hx hy hf ha


theorem finish (hcap : Channel.fullTest = true)
    (hclass : ∀ X Y : Row, closed X → closed Y → (0 ∈ X ∨ 0 ∈ Y) →
      (13 ∈ X ∨ 13 ∈ Y) → good (X,Y) → ∃ s : Slot, sample s = (X,Y)) :
    let T : Fin 25 → Fin 30 → ℚ := fun p j =>
      if j.val < 25 then
        (if p.val%5 = (j.val/5*(p.val/5)+j.val%5)%5 then -157 else 43)
      else (if p.val/5 = j.val-25 then -157 else 43)
    let inc := fun (p : Fin 25) (j : Fin 30) =>
      if j.val < 25 then
        p.val%5 == (j.val/5*(p.val/5)+j.val%5)%5
      else p.val/5 == j.val-25
    let rect := fun (s : Finset (Fin 25)) (c : Finset (Fin 30)) =>
      (∀ p, p ∈ s ↔ ∀ j ∈ c, T p j = 43) ∧ (∀ j, j ∈ c ↔ ∀ p ∈ s, T p j = 43)
    let cols := fun s : Finset (Fin 25) => Finset.univ.filter fun j => ∀ p ∈ s, inc p j = false
    let vec := fun (c : Finset (Fin 30)) (p : Fin 25) => ∑ j ∈ c, T p j
    let f : Finset (Fin 30) := {4,6,10,11,15,16,19,20,24,27,28,29}
    ∀ (x y : Finset (Fin 25)) (c d : Finset (Fin 30)),
      (0 ∈ x ∨ 0 ∈ y) → (13 ∈ x ∨ 13 ∈ y) →
      rect x c → rect y d → 2 ∈ x → 2 ∈ y → x.card ≤ y.card →
      (∀ j ∈ ([0,1,3,5,8,9,13,14,18,21,23,26] : List (Fin 30)), j ∈ c ∨ j ∈ d) →
      (∀ (r : Fin 25 → ℕ) (v : Fin 25 → Fin 30 → ℕ) (k : ℕ),
        let fee := fun s : Finset (Fin 25) => ∑ p ∈ s, (r p + ∑ j ∈ cols s, v p j)
        (∀ s e, rect s e → 2 ∉ s → fee s ≤ k) →
        (∑ p, (3*r p + ∑ j, if inc p j = false then v p j else 0)) ≤
          10*k + fee {0,4,5,6,14,21} + fee {2,3,5,6} + fee x + fee y) →
      ∃ u v w : ℚ, 86/25 < 5*(1/4 + (1:ℚ)/x.card + 1/y.card) +
        (2*(u * vec f 2 + v * vec c 2 + w * vec d 2) -
          ∑ q, (u * vec f q + v * vec c q + w * vec d q)^2) := by

  intro T₀ inc₀ rect₀ cols₀ vec₀ f₀ X Y C D h₀ h₁ hX hY hx hy _ hc hb
  have hp : budget X Y := hb
  obtain ⟨he,hxx⟩ := canonical hX
  obtain ⟨hd,hyy⟩ := canonical hY
  subst C D
  change ∃ u v w : ℚ, 86/25 < 5*(1/4 + (1:ℚ)/X.card + 1/Y.card) +
    gain fixedCols (cols X) (cols Y) u v w
  rw [fixed_cols]
  by_contra hn
  have hf : fails X Y := by
    intro u v w
    exact le_of_not_gt (fun h => hn ⟨u,v,w,h⟩)
  have hc' : ∀ j ∈ missing, j ∈ cols X ∨ j ∈ cols Y := hc
  rcases hc' 5 (by decide +kernel) with h | h
  · have hf' : fails Y X := by
      intro u v w
      rw [swapped]
      have he := hf u w v
      linarith only [he]
    have hb' : budget Y X := by
      intro r v k h
      rw [add_right_comm _ (fee r v Y) (fee r v X)]
      exact hp r v k h
    have hg := necessary Y X hy hx h (fun j hj => (hc' j hj).symm) hf'
    exact verdict hcap Y X hy hx hf' hb'
      (hclass Y X hyy hxx h₀.symm h₁.symm hg)
  · have hg := necessary X Y hx hy h hc' hf
    exact verdict hcap X Y hx hy hf hp (hclass X Y hxx hyy h₀ h₁ hg)


theorem solution :
    let T : Fin 25 → Fin 30 → ℚ := fun p j =>
      if j.val < 25 then
        (if p.val%5 = (j.val/5*(p.val/5)+j.val%5)%5 then -157 else 43)
      else (if p.val/5 = j.val-25 then -157 else 43)
    let inc := fun (p : Fin 25) (j : Fin 30) =>
      if j.val < 25 then
        p.val%5 == (j.val/5*(p.val/5)+j.val%5)%5
      else p.val/5 == j.val-25
    let rect := fun (s : Finset (Fin 25)) (c : Finset (Fin 30)) =>
      (∀ p, p ∈ s ↔ ∀ j ∈ c, T p j = 43) ∧ (∀ j, j ∈ c ↔ ∀ p ∈ s, T p j = 43)
    let cols := fun s : Finset (Fin 25) => Finset.univ.filter fun j => ∀ p ∈ s, inc p j = false
    let vec := fun (c : Finset (Fin 30)) (p : Fin 25) => ∑ j ∈ c, T p j
    let f : Finset (Fin 30) := {4,6,10,11,15,16,19,20,24,27,28,29}
    ∀ (x y : Finset (Fin 25)) (c d : Finset (Fin 30)),
      (0 ∈ x ∨ 0 ∈ y) → (13 ∈ x ∨ 13 ∈ y) →
      rect x c → rect y d → 2 ∈ x → 2 ∈ y → x.card ≤ y.card →
      (∀ j ∈ ([0,1,3,5,8,9,13,14,18,21,23,26] : List (Fin 30)), j ∈ c ∨ j ∈ d) →
      (∀ (r : Fin 25 → ℕ) (v : Fin 25 → Fin 30 → ℕ) (k : ℕ),
        let fee := fun s : Finset (Fin 25) => ∑ p ∈ s, (r p + ∑ j ∈ cols s, v p j)
        (∀ s e, rect s e → 2 ∉ s → fee s ≤ k) →
        (∑ p, (3*r p + ∑ j, if inc p j = false then v p j else 0)) ≤
          10*k + fee {0,4,5,6,14,21} + fee {2,3,5,6} + fee x + fee y) →
      ∃ u v w : ℚ, 86/25 < 5*(1/4 + (1:ℚ)/x.card + 1/y.card) +
        (2*(u * vec f 2 + v * vec c 2 + w * vec d 2) -
          ∑ q, (u * vec f q + v * vec c q + w * vec d q)^2) := by
  exact finish Channel.certificate classify

end TwinPoints

set_option maxHeartbeats 3200000 in
theorem OG.S0485672a6e0459cf523468d9d1c98758 : let T : Fin 25 → Fin 30 → ℚ := fun p j =>
  if j.val < 25 then
    (if p.val%5 = (j.val/5*(p.val/5)+j.val%5)%5 then -157 else 43)
  else (if p.val/5 = j.val-25 then -157 else 43)
let inc := fun (p : Fin 25) (j : Fin 30) =>
  if j.val < 25 then
    p.val%5 == (j.val/5*(p.val/5)+j.val%5)%5
  else p.val/5 == j.val-25
let rect := fun (s : Finset (Fin 25)) (c : Finset (Fin 30)) =>
  (∀ p, p ∈ s ↔ ∀ j ∈ c, T p j = 43) ∧ (∀ j, j ∈ c ↔ ∀ p ∈ s, T p j = 43)
let cols := fun s : Finset (Fin 25) => Finset.univ.filter fun j => ∀ p ∈ s, inc p j = false
let vec := fun (c : Finset (Fin 30)) (p : Fin 25) => ∑ j ∈ c, T p j
let f : Finset (Fin 30) := {4,6,10,11,15,16,19,20,24,27,28,29}
∀ (x y : Finset (Fin 25)) (c d : Finset (Fin 30)),
  (0 ∈ x ∨ 0 ∈ y) → (13 ∈ x ∨ 13 ∈ y) →
  rect x c → rect y d → 2 ∈ x → 2 ∈ y → x.card ≤ y.card →
  (∀ j ∈ ([0,1,3,5,8,9,13,14,18,21,23,26] : List (Fin 30)), j ∈ c ∨ j ∈ d) →
  (∀ (r : Fin 25 → ℕ) (v : Fin 25 → Fin 30 → ℕ) (k : ℕ),
    let fee := fun s : Finset (Fin 25) => ∑ p ∈ s, (r p + ∑ j ∈ cols s, v p j)
    (∀ s e, rect s e → 2 ∉ s → fee s ≤ k) →
    (∑ p, (3*r p + ∑ j, if inc p j = false then v p j else 0)) ≤
      10*k + fee {0,4,5,6,14,21} + fee {2,3,5,6} + fee x + fee y) →
  ∃ u v w : ℚ, 86/25 < 5*(1/4 + (1:ℚ)/x.card + 1/y.card) +
    (2*(u * vec f 2 + v * vec c 2 + w * vec d 2) -
      ∑ q, (u * vec f q + v * vec c q + w * vec d q)^2) := by
  exact TwinPoints.solution
