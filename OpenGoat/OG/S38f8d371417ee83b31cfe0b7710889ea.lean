import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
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
namespace LargeRows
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
def cheap (h k : ℕ) := 10 ≤ k ∧ 500 * (h + k) ≤ 182 * h * k
instance (h k : ℕ) : Decidable (cheap h k) := by unfold cheap; infer_instance

def finalTest (h k x y t : ℕ) : Prop :=
  let e := x + y - 12
  let d := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
  10725*(h+k)*d + 2145*h*k*(43*(24+e))^2 ≤ 4709*h*k*d

instance (h k x y t : ℕ) : Decidable (finalTest h k x y t) := by
  unfold finalTest
  infer_instance

def good (b : Pair) : Prop :=
  3 ∈ b.1 ∧ 3 ∈ b.2 ∧ 10 ≤ b.2.card ∧
  (∀ j, free 3 j → j ∈ cols B ∨ j ∈ cols b.1 ∨ j ∈ cols b.2) ∧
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

theorem extract (h k e t : ℕ) (hlarge : 10 ≤ k) (hh : 0 < h) (hk : 0 < k) (ht : 2*t ≤ e)
    (bound : 5 * (1/4 + (1:ℚ)/h + 1/k) +
      (amplitude e : ℚ)^2 / (denom e t : ℚ) ≤ 29561/8580) :
    cheap h k ∧ 10725*(h+k)*denom e t + 2145*h*k*(amplitude e)^2 ≤ 4709*h*k*denom e t := by
  have ha : 0 < (h : ℚ) := by exact_mod_cast hh
  have hb : 0 < (k : ℚ) := by exact_mod_cast hk
  have hd : 0 < (denom e t : ℚ) := by
    exact_mod_cast (show 0 < denom e t by unfold denom; omega)
  have he : 10725*((h:ℚ)+k)*denom e t + 2145*h*k*(amplitude e : ℚ)^2 ≤ 4709*h*k*denom e t := by
    field_simp at bound
    linarith only [bound]
  have hc : 500*((h:ℚ)+k) ≤ 182*h*k := by
    apply le_of_mul_le_mul_right _ hd
    have hu := mul_le_mul_of_nonneg_left (coarse_bound e t ht) (mul_nonneg ha.le hb.le)
    linarith only [he,hu,mul_nonneg (mul_nonneg ha.le hb.le) hd.le]
  exact ⟨⟨hlarge,by exact_mod_cast hc⟩,by exact_mod_cast he⟩

def vec (C : Col) (p : P) := ∑ j ∈ C, TripleGram.T p j
def value (D E F : Col) (u v w : ℚ) (p : P) :=
  u * vec D p + v * vec E p + w * vec F p
def gain (D E F : Col) (u v w : ℚ) :=
  2 * value D E F u v w 3 - ∑ q, (value D E F u v w q)^2

theorem same_coeff (D E F : Col) (u : ℚ) (q : P) :
    value D E F u u u q = u * TripleGram.full D E F q := by
  unfold value vec TripleGram.full
  ring

theorem gain_bound (D E F : Col) (a d : ℚ) (hd : 0 < d)
    (ha : TripleGram.full D E F 3 = a)
    (hn : (∑ q, (TripleGram.full D E F q)^2) ≤ d) :
    a^2/d ≤ gain D E F (a/d) (a/d) (a/d) := by
  unfold gain
  simp only [same_coeff, mul_pow, ← mul_sum, ha]
  have hu := mul_le_mul_of_nonneg_left hn (sq_nonneg (a/d))
  have he : a^2/d = 2 * (a/d * a) - (a/d)^2*d := by
    field_simp
    ring
  exact he.trans_le (sub_le_sub_left hu _)


theorem numerical (D E F : Col) (h k : ℕ) (hlarge : 10 ≤ k) (hh : 0 < h) (hk : 0 < k)
    (hc : ∀ j, TripleGram.T 3 j = 43 ↔ j ∈ D ∨ j ∈ E ∨ j ∈ F)
    (hD : D.card = 12)
    (ht : ∀ u : ℚ, 5*(1/4 + (1:ℚ)/h + 1/k) + gain D E F u u u ≤ 29561/8580) :
    cheap h k ∧ finalTest h k E.card F.card (D ∩ E ∩ F).card := by
  let e := E.card + F.card - 12
  let t := (D ∩ E ∩ F).card
  have he : D.card + E.card + F.card - 24 = e := by unfold e; omega
  have ha := TripleGram.solution 3 D E F hc
  change 2*t ≤ D.card + E.card + F.card - 24 ∧
    TripleGram.full D E F 3 = 43*(24+((D.card + E.card + F.card - 24 : ℕ) : ℚ)) ∧
    (∑ i, (TripleGram.full D E F i)^2) ≤ (denom (D.card + E.card + F.card - 24) t : ℚ) at ha
  rw [he] at ha
  have hv : TripleGram.full D E F 3 = (amplitude e : ℚ) := by
    unfold amplitude
    push_cast
    exact ha.2.1
  have hd : 0 < (denom e t : ℚ) := by
    exact_mod_cast (show 0 < denom e t by unfold denom; omega)
  have hg := gain_bound D E F _ _ hd hv ha.2.2
  exact extract h k e t hlarge hh hk ha.1 ((add_le_add le_rfl hg).trans (ht _))

theorem free_ok : ∀ p : P, ∀ j : J, free p j ↔ TripleGram.I p j = 43 := by
  decide +kernel

theorem free_iff (p : P) (j : J) : free p j ↔ TripleGram.T p j = 43 := by
  rw [free_ok,TripleGram.T_cast]
  norm_cast

theorem fixed_size : (cols B).card = 12 := by decide +kernel

theorem necessary (x y : Row) (hx : 3 ∈ x) (hy : 3 ∈ y)
    (hlarge : 10 ≤ y.card)
    (hc : ∀ j, free 3 j → j ∈ cols B ∨ j ∈ cols x ∨ j ∈ cols y)
    (ht : ∀ u : ℚ, 5*(1/4 + (1:ℚ)/x.card + 1/y.card) +
      gain (cols B) (cols x) (cols y) u u u ≤ 29561/8580) :
    good (x,y) := by
  have hu : ∀ j, free 3 j ↔ j ∈ cols B ∨ j ∈ cols x ∨ j ∈ cols y := by
    intro j
    refine ⟨hc j,?_⟩
    rintro (hb|hx'|hy')
    · exact (mem_filter.mp hb).2 3 (by decide)
    · exact (mem_filter.mp hx').2 3 hx
    · exact (mem_filter.mp hy').2 3 hy
  refine ⟨hx,hy,hlarge,hc,?_⟩
  exact numerical _ _ _ _ _ hlarge (card_pos.mpr ⟨3,hx⟩) (card_pos.mpr ⟨3,hy⟩)
    (fun j => (free_iff _ _).symm.trans (hu j)) fixed_size ht

/-!
The left set is V and the right set is U.  Row inclusion on the left
imposes visibility constraints on all rows on the right, since B, V
and U cover the lines visible from point 3.  Prune using the upper
bounds on the two heights.  Surviving pairs must pass the exact
integer test from the Gram estimate.  Record row masks directly so
there is no closure assumption on either set.
-/
abbrev Word := ℕ × ℕ × ℕ
def start : ℕ := 1372106318229590578481349223515194401
def pivot : ℕ := 46040205574970916229966465659753970061542433
def initial : ℕ := 1372106318229590578481349223515194401
def fixed : ℕ := 46038844444164593403584793941098150029688832

def order : List P := [19,17,14,23,9,2,5,6,11,15,18,22,0,1,4,7,8,10,12,13,16,20,21,24]
def keys : List Word :=
  [(1372106278615509321349180426743219233, 44646451575598919292475590664169139164185633, 1330567903747230700319810555128872993),
   (1372106318190904952253681089924596769, 44646451576895724618606845845807115908710433, 1329269869107992623129354159188377633),
   (1372106318229589397889728506103890977, 45996692008798711273022441211588021495825441, 1370767677957770569424503655912996865),
   (1330567943361311957453105252881433633, 1438757753445836954579026515488330948281377, 1330567903708545074056113624484708385),
   (1372106318229590578481314039143105569, 46038887022336206047830087088324934425936929, 1372105049341050310930502335543148577),
   (1372106318229590578481349223515193377, 46040205615211218082865828579145165885702177, 1081377),
   (1372106318229590578481349223481639969, 46038887022296908841746275828224304539010080, 40604433288561625938195881426944),
   (1372106318229590578481349222441452577, 46038887021039398247064315506130047997084673, 1267689287035048690347705139200),
   (1372106318229590578445320426496230433, 45996691967300902461853382725878508390745089, 1330526109613669834514128841511829505),
   (1372106318229552799549486266353484833, 44646451535358618637658385957173517322585120, 1370766411545110343585868385708179488),
   (1372106316991650539195968948616070177, 44646451576856389073858551770714672987112481, 41578979341499549375021563033714688),
   (1370808244014956871574216599432889377, 1438757754703346351175396379063999897042977, 1370808242738292208491274828876120065),
   (1372106318229590578481349223515194400, 46040205616508024685547155704477108719879200, 42877053556096657976850028849824800),
   (1372106318229590578481349223515194369, 46040205616468727515768933670376140755207169, 1370767677956599422500724285318923265),
   (1372106318229590578481349223514145825, 46040204287281256937186852239235703688430625, 1329269869107954808456924592500409377),
   (1372106318229590578481349189155456033, 46038886980799059217279364128724996037050401, 1370808243976271244193590641884692513),
   (1372106318229590578481348124003566625, 46038885693109477914685590418564815602582561, 1372065753410344315616981335088857121),
   (1372106318229590578480223323608351777, 45996692007541163501454819763610807780279328, 1330566636096592693158546101230403616),
   (1372106318229590577328427718908347425, 45996690679611281544044948222032288257441825, 41580246953415332004439590622494752),
   (1372106318229590541587861076096091169, 45996692008838009640882748790251776386270241, 41580248228794257025443804288679969),
   (1372106318228381652661734594340488225, 44646450247668997683545614264050675612681217, 42837757624258439487562694012207105),
   (1372105050578990350251947726811989025, 1438756425515914147565745901287827624199200, 1372105049341012531997514613419704352),
   (1372065753410383275140501329012622369, 1438757754742603905740136988338193230234625, 1372065753409135389761373127660568577),
   (42878322444674705577542163234849825, 1438757713205536263457411951455767206331425, 42878321205525702426137606027771936)]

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
  (fun q => ∀ j, free 3 j → j ∉ cols B → ¬ free p j → free q j)

def allowed (X : Row) : Row := univ.filter
  (fun q => True ∧ ∀ p ∈ X, q ∈ mates p)

def word (p : P) : Word :=
  (code (univ.erase p), code (freeCols p), code (mates p))

theorem words_ok : order.map word = keys := by decide +kernel
theorem order_ok : ∀ p : P, p ≠ 3 → p ∈ order := by decide +kernel
theorem pivot_ok : code (cols {3}) = pivot := by decide +kernel
theorem start_ok : code (univ : Row) = start := by decide +kernel
theorem fixed_ok : code (cols B) = fixed := by decide +kernel
theorem initial_ok : code (allowed {3}) = initial := by decide +kernel


abbrev Slot := Fin 4

def samples : List Pair :=
  [({0,3,10,19,20}, {3,4,7,8,13,14,16,17,21,22}),
   ({1,3,8,9,14,21}, {0,3,4,10,12,13,17,19,23,24}),
   ({1,3,13,14,16,21}, {0,3,7,9,10,12,17,19,20,23}),
   ({3,4,17,19,23}, {0,1,3,8,9,16,18,20,21,24})]
def sample (s : Slot) : Pair := samples.getD s.val (∅,∅)
def frame (s : Slot) := (code (sample s).1, code (sample s).2)
def recorded : List (ℕ × ℕ) :=
  [(1307264681485362696193382055937, 1338639073736779780373280053035008),
   (40564819208483932504895797624864, 1370766410305961415339423513210552321),
   (40564820417446645571388507717664, 41539682171645733771565020945088513),
   (41538414521045504388080900997414912, 1329269829493872369579087639443701793)]
theorem recorded_eq : (List.finRange 4).map frame = recorded := by decide +kernel

def rare (b : Pair) : Prop := good b ∧ (code b.1,code b.2) ∉ recorded

def right (h x : ℕ) : List Word → ℕ → ℕ → ℕ
  | [], u, y =>
    if cheap (h%31) (u%31) ∧ finalTest (h%31) (u%31) (x%31) (y%31) ((fixed &&& x &&& y)%31) ∧
        (h,u) ∉ recorded
      then 1 else 0
  | w :: ws, u, y =>
    if cheap (h%31) (u%31) then
      if u &&& w.1 = u then right h x ws u y
      else right h x ws (u &&& w.1) y + right h x ws u (y &&& w.2.1)
    else 0

def left : List Word → ℕ → ℕ → ℕ → ℕ
  | [], u, x, v => right u x keys v pivot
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
  refine mem_filter.mpr ⟨mem_univ _,trivial, ?_⟩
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
  simp [allowed,and_comm]


theorem price_mono (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (h : cheap a b) : cheap c d := by
  unfold cheap at *
  obtain ⟨hl,h⟩ := h
  refine ⟨hl.trans hbd,?_⟩
  have ha' : 500 ≤ 182*a := by
    by_contra hn
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) hb
    nlinarith only [h,hh]
  have hb' : 500 ≤ 182*b := by
    by_contra hn
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) ha
    nlinarith only [h,hh]
  have hc : 500 ≤ 182*c := ha'.trans (by omega)
  nlinarith only [h,ha',hb',hc,hac,hbd]

theorem upper_price (b : Pair) (h : good b) {U W : Row} (hx : b.1 ⊆ U) (hy : b.2 ⊆ W) :
    cheap U.card W.card := price_mono _ _ _ _
    (card_pos.mpr ⟨3,h.1⟩) (card_pos.mpr ⟨3,h.2.1⟩)
    (card_le_card hx) (card_le_card hy) h.2.2.2.2.1

def spans (l : List P) (X U : Row) : Prop :=
  ∀ p ∈ U, p ∉ X → p ∈ l

theorem starts (U : Row) : spans order {3} U := by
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
    S.card ≤ right (code X) (code (cols X)) [] (code U) (code (cols Y)) := by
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
    rw [right,row_size,row_size,col_size,col_size,← fixed_ok,code_inter,code_inter,col_size]
    rw [h₃] at h₁ ⊢
    rw [ite_eq_left ⟨h₁,h₂,hu'⟩]
    exact hh
  · rw [eq_empty_iff_forall_notMem.mpr (show ∀ x, x ∉ S from fun x h => hn ⟨x,h⟩),card_empty]
    exact Nat.zero_le _


theorem right_sound (X : Row) (l : List P) (S : Finset Pair) (Y U : Row)
    (ht : spans l Y U)
    (hs : ∀ b ∈ S, rare b ∧ b.1 = X ∧ Y ⊆ b.2 ∧ b.2 ⊆ U) :
    S.card ≤ right (code X) (code (cols X)) (l.map word) (code U) (code (cols Y)) := by
  induction l generalizing S Y U with
  | nil => exact singleton_price _ _ _ _ ht hs
  | cons p l ih =>
    rw [List.map_cons,right,row_size,row_size,trim]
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
    rw [List.map_nil,left,← words_ok,← pivot_ok]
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
  (route (keys.drop 4) (keys.take 4) m start pivot initial = result m)

def job0 : List ℕ := [0]
theorem job0_ok : job0.all verify = true := by decide +kernel

def job1 : List ℕ := [1,2,3]
theorem job1_ok : job1.all verify = true := by decide +kernel

def job2 : List ℕ := [4,5,6,7,8]
theorem job2_ok : job2.all verify = true := by decide +kernel

def job3 : List ℕ := [9,10,11,12,13,14,15]
theorem job3_ok : job3.all verify = true := by decide +kernel

def groups := job0 ++ job1 ++ job2 ++ job3

theorem groups_ok : groups.all verify = true := by
  simp only [groups, List.all_append, Bool.and_true,
    job0_ok,
    job1_ok,
    job2_ok,
    job3_ok]

theorem groups_full : ∀ i : Fin 16, i.val ∈ groups := by decide +kernel

theorem certificate : left keys start pivot initial = 0 := by
  have h : ∀ m < 2 ^ (keys.take 4).length,
      route (keys.drop 4) (keys.take 4) m start pivot initial = result m := by
    intro m hm
    have hm' : m < 16 := hm
    exact of_decide_eq_true ((List.all_eq_true.mp groups_ok) m (groups_full ⟨m, hm'⟩))
  have hc := gather _ _ _ _ _ _ h
  rw [List.take_append_drop] at hc
  rw [hc]
  decide +kernel


theorem no_rare (b : Pair) (hr : rare b) : False := by
  have hh : ∀ c ∈ ({b} : Finset Pair), rare c ∧ ({3} : Row) ⊆ c.1 ∧ c.1 ⊆ (univ : Row) := by
    intro c hc
    rw [mem_singleton.mp hc]
    exact ⟨hr,singleton_subset_iff.mpr hr.1.1,subset_univ _⟩
  have hs := left_sound _ {b} _ _ (starts _) hh
  rw [words_ok,start_ok,pivot_ok,initial_ok,certificate,card_singleton] at hs
  exact Nat.not_succ_le_zero _ hs


theorem row_inj {X Y : Row} (h : code X = code Y) : X = Y := by
  have he : code (X ∩ Y) = code Y := by
    rw [← code_inter,h,code_inter]
    simp
  have hc : (X ∩ Y).card = Y.card := by rw [← row_size,← row_size,he]
  have hd : X.card = Y.card := by rw [← row_size,← row_size,h]
  have ha : X ∩ Y = X := eq_of_subset_of_card_le (fun _ hx => (mem_inter.mp hx).1) (by omega)
  have hb : X ∩ Y = Y := eq_of_subset_of_card_le (fun _ hx => (mem_inter.mp hx).2) (by omega)
  exact ha.symm.trans hb

theorem classify (X Y : Row) (h : good (X,Y)) : ∃ s : Slot, sample s = (X,Y) := by
  have hmem : (code X,code Y) ∈ recorded := by
    by_contra hn
    exact no_rare (X,Y) ⟨h,hn⟩
  rw [← recorded_eq] at hmem
  obtain ⟨s,_,he⟩ := List.mem_map.mp hmem
  change (code (sample s).1,code (sample s).2) = (code X,code Y) at he
  exact ⟨s,Prod.ext (row_inj (Prod.mk.inj he).1) (row_inj (Prod.mk.inj he).2)⟩

end LargeRows

/- Four nonnegative integer dual solutions in parallel, one per
   exceptional pair. Each 24-bit digit stores a cell price or, in
   column 30, the extra row price. The four leading bits of each
   digit are reserved for the branch-and-bound test. -/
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
  [[0,162354959681058402446868480,0,55128910588462360134971731,0,0,105936861204101511325456893,0,0,15493509283512844288,0,83151434391904357070193532,0,179903281889520318184193986,785173708800,0,157042298268002898457657344,232090145533595184183377920,187605457811346809558171104,0,0,163922785353371124657815552,7003379300237847607,0,0,0,273453367528341619754401792,15963291021941450733,0,182288078862481476221471351,0],
   [156026988594013077860562800,0,0,87949359610509656684756992,0,139848161023701673358425928,0,0,0,18400,108255538884533628195328428,0,0,247990367987230167374254264,7032370818139049078,273765029744919772223524871,0,298293007579153461466406541,146416985078749518949813395,0,528913563514195528401485,0,36988,0,0,0,264027510057242545858060726,11753270018467449203,0,162114134553184693301315522,0],
   [124731875917627280783876071,110975627289817860316101148,0,217181642740067767492326414,0,169202396303706536265422687,0,0,245454452699218079945618142,279261872935669676103468292,0,0,0,44357197474244188795059067,102942866960075580411772509,0,0,0,125931355222539854510321409,0,0,76299284518059659638115912,0,60323513158076581384552448,0,0,155096687873828355624158811,0,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [3654952760459132928,2657968205078728396,196374897055468170917203119,108128034618793378933921877,0,1403152971453169664,262558860036517675535483555,9476136565940967743,130337321381142271941960995,0,167880133595334988351443021,145836129650034900100719617,8106197854290182144,44234406845039966716701114,0,76743178754009424122127707,181301102493424911176957952,2257429737565602650,0,0,299903329567142334049577252,3596405777432077969,89833581223116231235600384,112798449428748358675080010,0,0,3283405603329810297,277025430353,1680687982127892385,119079193232041212314150296,17623711241807593472],
   [0,200006407348005237887656368,0,289240244728346793849419483,0,107504673937854341163582312,0,0,0,0,0,0,0,0,231542365569616574121285732,0,0,0,225365510886407220641170556,0,0,0,272272764329151741504324989,0,0,31125123844299232777354065,0,0,0,0,0],
   [175941218506818732022637026,0,0,268475995160420504936956122,0,0,0,0,0,241704890823886218287160012,0,0,0,277325709988443297580871334,0,0,0,104345421466151979172516756,0,0,0,253354973973838717157147551,0,0,0,86258754906888057733015371,0,0,0,0,0],
   [190538051401190645694464000,67185107951786865157229038,0,236122553540,68242928014074668801611084,85068718988928031786008576,0,166416194856327005832533393,101497826165306557481380401,106947446508350233527746904,0,6709519163028687590,29897309917714637287063552,1800876900994784869,151488794403976019496175158,6795087412771972478,212086205651787220116307968,125973848297030805138488058,29694240444284329103720448,0,6370478926025929372220782,122564299696399194511122385,163993634570830601875619840,0,55714487452259391429945933,6455477181809797460145250,0,297735766801262120164924507,15443406784802374903,118989478976175041918580767,174661446735416940589744128],
   [173041680221909505133248512,130809561438935830166020871,8006274237557938237,0,70245211934517649796543634,85663733466343836827516928,136991137336550323866575186,0,142809090421353760799339831,3111705867536349196,139238975747412001585902709,0,288782167722955314563121152,108411367347239056465480846,8613134287346081828,0,136504725553830133409775616,36366949141148385956338886,107906074133571588117764490,298146610651053009370375686,106036023601032325878532696,118342514120066328126567725,956451970862809088,66528703570281033306771104,0,75246189662618363187186682,0,5450763336704611470,150700163530984209822826402,83255324772714997356734562,7400821562653278208],
   [121690669983843968408897936,161306594321861715660119411,13556960778292064088,240534945792,0,222248753957731593451754223,255215581501668611252561332,172125535934115905575878402,0,9899193455937080263,221318432414028056798206504,27059163040253712885874688,0,182099902464,25156,54415831613898042189550027,0,239154805791967442557243407,62727193991957497373527687,42222679304302248044025119,0,189824965511911824506790541,12226991513334223767,130290101698621589629698048,91717809106422968575101067,5644699544101848560,0,2754514797792854016,251376304152527609039710933,84997881275914252583960576,0],
   [0,110172810045348822835527680,96714070118651179787354112,7305500948999341145622685,157802607319395653147204727,171832759993514664078117087,47747853541711892564694966,102083396260193120584466432,0,148154812594049063910899712,18525843815880643544369507,0,149623472577298493782162195,2478950119890747392,102173121223367744339050496,10418796782300465382,92752008513745044002308096,347791687680,2869637762401715194,0,111414801433320956675239782,0,0,9199182869708851329963565,137912000551203361026774807,31101505656179483377413922,86518490690130382017265664,0,132996014455218274520034211,42775197164300907279550315,156466168676919954865389568],
   [20164505409900505678755117,0,109469181504181971143643945,2347501305766871040,150171261304438065431867015,2517230936454623290,61905507818535132961195684,35653884436239596738601794,62169962821652048764731392,0,81857508705905149212657098,102900365661729701897450058,0,7173277327714449205761967,76082060508816614872842240,0,127754180461072760084427571,5800917923191062528,0,252726896656683835072714451,104255689513953386651737466,13893217310061011566355023,138823408434794160571036155,0,111603693123075270829425466,18478620047468921721192448,46808099678088199143449418,0,183855902485937646880192458,85555113570149362336530432,104449310517274912659394577],
   [19073644716531516675483251,32999896982293080753347442,0,89847744703078172144436141,108978062559412647289179516,0,200129463298569041,54774728834805014833659904,5459207321882206202,86891551486701095211769428,115731043804188863132364433,85106499408949339798658645,147507852498244534016183236,0,83543385448447682038231872,14393223465836494456,0,104132903313759061533539123,2413084975340453888,18653353729416359359556958,75487029129109943735033629,0,69097670906843973994719799,9704413264783343616,0,0,6270981006136745253,0,61523009751182493735725490,157226478418208777184497171,240595127569242684347393928],
   [110078362715692162424504320,191005563354914375124151887,0,0,0,171563574322654848718209024,0,0,0,613526023792,81611945985721726526306113,283016159528927286802824464,0,74396173152416312925929142,0,237006129042262785532173761,55256425503245579401035776,0,31729588551887319161930034,0,0,146331979345863039892108971,154888898271641863804944384,0,0,94310392799828916064768431,181319983476262897625105479,0,0,117534987610368209756146837,0],
   [90140531425015787839029248,72422212381289234053484119,176857347149951082898162957,9010275249315363799695360,0,8745822726274582935764992,107211894260108644004695351,0,7242069888590694518,184181737564881902624581704,0,149009563346163110009390840,169419619939431862656565248,6176687273791213649,89762749774046056796921691,182897253881541922052408763,51733538549060884903231488,96251284161028514377654736,0,131295972240434692043617696,29741465363365808652156928,0,140561238362614989785661440,26789991534059305121640637,59549049075193536856488668,2734251189158615887914538,24036845397806765358223626,0,266265926230336054285625846,5987254472026390271,54160821192031960955879424],
   [0,64049460433814226343034880,308719991398605948748584756,18308617385390409842163712,89748581399235097956235184,36418902172742876502457388,132396274039964556712794762,0,65097821966358461588442512,193418692358852161069659805,27536124733538773669780299,91552527023179316064168440,16027715651217144303078693,90127211990,0,73338357499996949476047240,0,46708930714908546771743850,280067710291804160,85375670861944839609538152,84440640040344571636390915,13945148223914726039488430,126280808715346248904761933,0,123201824544662427430578099,16830514144947415541612544,2976598052812357827,312181481083063636141812568,0,5470466304240534317,258521243116359705683839828],
   [118984745902383850430922752,0,577052376550,61012974958676080838344653,102187295165473050582869791,73503634305866299273641984,149968202623321902111798485,251636033009234769013146419,0,0,0,67119008203191085177000517,97412975808635681737015296,274156627316182829,15746836332686663336,127721123895692424449660392,120477025346301617095311360,0,129912301943744004370726912,180101622813869279260218308,53391082276589510510780396,182051958091476305855942597,208909893632,187062388987502699135145231,0,33684643623576414613170118,66538143743633707891695952,475692744413559743,0,160319631183817790332108813,577538883584],
   [4726528359402569728,22791,0,85049821752598517895921664,164843658696619611115269967,9605896688866689024,170505764230491654814981928,23083,156877020936338020222654066,0,52630779276908281378925533,0,9868794158452310016,36612507341688540334399013,146870319983729051143503872,178288238317831391100802983,38208672077349732959125504,530747283096,0,229119788261357912634458933,0,23106,38019778917733170365333504,110602553290381818312296201,153764991106585099405139445,77295694591610352857781445,2501468118027611083,10476217596179952253,0,203529287343002345493532779,0],
   [180177175247098379455449627,80034677712897927324669419,5620774566839235650,0,215448526047962513228712807,0,179582158454832569318920908,73357251461646901219201387,30851223007930716151349248,2919459071935406471,155460315602037392533373696,284575137792,0,22100675139829939600097280,6742451592127074966,156532290707637449315588717,224241581852714395664189519,9784070190462402560,0,0,133449363931031609762947466,0,3826089634312488016,132471830221314172043424526,179945781772328190894708792,123074317223792776639944820,0,1787366528220397568,0,159653767209156508796322719,8957941638357872919],
   [6470547029872345088,0,389779417614239786717937664,85739292403052466290048592,0,3726447269453532799,0,0,126148580940616937743869068,9820662166796107776,115409915018379843417965989,176522066811119562462918196,14394911783959740731,0,277354028271900623582003200,0,118819465339668408523816960,727812407296,383711710023,146823103041086162070437021,145354448519013377100501191,0,0,273991708306944904008859487,177570436526986811326625114,122323461317808091104823777,5531546242317811712,9595763796685636816,0,94201778879630276902838357,0],
   [0,205630726130076069673304064,10509150059034050560,45476393583326673214921444,263031101575713628467803291,57627045040996555381808522,0,139399536207829599755698176,71718586934094734917918858,7700029919572525056,127636126763556279074996277,99571102286361479539109210,0,75864817547300850358040186,0,147701469566263682517732020,166453977060335858753732608,173183346026279110182961152,0,182510023879526960118927790,60540743405648880055916542,78268502087081896787836928,4293900953012142080,101781177235224848760863288,0,11097566322404017601260539,16962742321060570783023104,12525918253307956200,158312624501138038366174572,0,1246664589312],
   [50515154267256594850906112,0,68548,23465439053379376689200668,156305617811984923536416659,101077532199341886153949184,194070378918007327512592384,0,164116408364734312637054939,29021,192507276516275099839496192,71789426875827758796151903,229818687255335098225000448,0,7977845264910139733,82726416046910653931196291,192412835337127380912177152,64701150365319889705519064,98281904524006193325174424,0,0,124868818674625359760086165,0,112052317396263925213838828,133019636073672933027896083,112330932172316905962482121,54127764626652304345408651,8946683319555231880,134776346829521061423393593,0,0],
   [83987294964547881896247296,62831089852523054442237207,0,0,49145677279839347500149826,150728496825784095765168128,1423981907179234624,261996908262043828373984532,0,19423094279947359719819888,7167478806960144384,15928542146719408784994008,123617389365100979653967872,13083,0,0,19574216614461105302929408,79878830487914405456510976,168443283854,74655905739511120336550473,132849624506288321075355821,0,36650294736659692300271616,148362591415461936233490847,183747282709088427004934136,3629,131697360747059595448451893,249279562933709797278648305,28429530624476206,0,203486783538685085623517184],
   [6195264789472661914,29712,0,0,0,10799350862732882629,77834049997061153162799225,0,0,0,0,382469191257419948027302854,0,216256060056435771343638713,389779407129578803401111435,160215740000804567643075515,0,596161628538,183681171804232202175133615,0,180040228095431311542482601,39618,0,0,0,123447392017269489238278144,12560820835713047450,20475053601760263958,0,0,0],
   [108156363989831869865658010,134634675524005122801686623,6318551119870033920,46066685040393389059611412,0,0,8599429365305979191689216,297650768145783090453699243,99278311795192501882585088,13656885273747816913,49419566967546803480692666,0,180682475766448047050007085,55827816636764664404909370,12474126912538562498,146917561412725738278225399,29047276236131550583908605,0,69291283403146328530747392,209196129306691837892794106,5737676033009970510299136,165438676461662831963563693,3604006575955518121,0,139800942591493188188390056,0,260693522016021746334850281,46161896180569428,149132334795098888326877460,0,10448351135499632955]]

def perm : List P := [24,7,8,19,21,18,17,10,16,20,22,15,11,14,9,12,4,13,23,1,0,2,5,6]
def modulus : ℕ := 79228162514264337593543950335
def topMask : ℕ := 74276406784341658067046236160
def base : ℕ := 79228162514264337593543950336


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


theorem low_bit (a b k : ℕ) (ha : a < base) (hk : k < 96) :
    (a + base*b).testBit k = a.testBit k := by
  have hm : (a + base*b) % 2^96 = a := by
    change (a + base*b) % base = a
    unfold base at *
    omega
  have h := Nat.testBit_mod_two_pow (a + base*b) 96 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < base) (hk : 96 ≤ k) :
    (a + base*b).testBit k = b.testBit (k-96) := by
  have hm : (a + base*b) >>> 96 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + base*b) / base = b
    unfold base at *
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-96)) hm
  simpa [Nat.testBit_shiftRight, show 96+(k-96)=k by omega,
    show k-96+96=k by omega] using h

theorem and_digit (a x y : ℕ) (c : Prop) [Decidable c] (ha : a < base) :
    (a + base*x) &&& ((if c then modulus else 0) + base*y) =
    (if c then a else 0) + base*(x &&& y) := by
  have hc : (if c then modulus else 0 : ℕ) < base := by split <;> decide +kernel
  have hd : (if c then a else 0) < base := by split <;> first | assumption | decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 96
  · rw [low_bit _ _ _ ha hk, low_bit _ _ _ hc hk, low_bit _ _ _ hd hk]
    have hall : ∀ i : Fin 96, (modulus : ℕ).testBit i.val = true := by decide +kernel
    have h : (modulus : ℕ).testBit k = true := hall ⟨k,hk⟩
    by_cases h' : c <;> simp [h', h]
  · have hl : 96 ≤ k := by omega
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


abbrev Slot := Fin 4
def step (s : Slot) : ℕ := 2 ^ (24*s.val)
def limit (s : Slot) : ℕ := 2 ^ (24*s.val+24)
def low (s : Slot) (p : P) (j : L) := money p j % limit s
def price (s : Slot) (p : P) (j : L) : ℕ := low s p j / step s

theorem clear_bits : ∀ s : Slot, ∀ b : Fin 4,
    topMask.testBit (24*s.val+20+b.val) = true := by decide +kernel

theorem upper_digit (s : Slot) (n : ℕ) (h : n &&& topMask = 0) :
    n % limit s < step s * 1048576 := by
  let a := 24*s.val
  have he : n % (2^(a+24)) = n % (2^(a+20)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hk : k < a+20
    · simp [hk, show k < a+24 by omega]
    by_cases hl : k < a+24
    · let b : Fin 4 := ⟨k-(a+20),by omega⟩
      have hb : topMask.testBit k = true := by
        have hh := clear_bits s b
        change topMask.testBit (a+20+(k-(a+20))) = true at hh
        rwa [show a+20+(k-(a+20))=k by omega] at hh
      have ht := congrArg (fun m : ℕ => m.testBit k) h
      simp [Nat.testBit_and,hb] at ht
      simp [ht]
    · simp [hk,hl]
  change n % (2^(a+24)) < 2^a * 2^20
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
    (h : score S D &&& topMask = 0) : amountOf (price s) S D ≤ 1048575 := by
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
    amountOf (price s) X Y ≤ 1048575 := by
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


def fullTest := test data (val (univ.erase 3) univ) (mask univ) (Tiny.code (univ : Finset L)) (flags ∅)
def rowFee (s : Slot) (p : P) := price s p 30
def cellFee (s : Slot) (p : P) (j : J) := price s p j.castSucc

theorem row30 : ∀ p : P, extended p 30 := by decide +kernel
theorem perm_ok : perm.Nodup ∧ (∀ p ∈ perm, p ≠ 3) := by decide +kernel

theorem cap (hc : fullTest = true) (s : Slot) (X : Row) (D : Col)
    (hx : 3 ∉ X) (hz : ∀ p ∈ X, ∀ j ∈ D, free p j) :
    (∑ p ∈ X, (rowFee s p + ∑ j ∈ D, cellFee s p j)) ≤ 1048575 := by
  let Y : Finset L := insert 30 (D.image Fin.castSucc)
  have he : ∀ p ∈ X, ∀ j ∈ Y, extended p j := by
    intro p hp j hj
    rcases mem_insert.mp hj with h|h
    · rw [h]; exact row30 p
    · obtain ⟨k,hk,hk'⟩ := mem_image.mp h
      rw [← hk']
      exact hz p hp k hk
  have hs : X ⊆ univ.erase 3 :=
    fun p hp => mem_erase.mpr ⟨fun h => hx (h ▸ hp),mem_univ _⟩
  let X' := (univ.erase (3 : P)).filter (fun p => ∀ j ∈ Y, extended p j)
  have he' : ∀ p ∈ X', ∀ j ∈ Y, extended p j := fun _ h => (mem_filter.mp h).2
  have hm : maximal X' Y (univ.erase 3) := fun _ hp h => mem_filter.mpr ⟨hp,h⟩
  have hee : excluded Y (univ.erase 3) ∅ := by intro p h; exact (notMem_empty _ h).elim
  have h' := sound s X' Y he' perm (univ.erase 3) univ ∅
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


/- Cache the codes for the 24 branch choices.  The equality below is
   checked once, so the disjoint subtrees no longer need to reconstruct
   the finite sets of visible columns from scratch. -/
def compact (p : P) : WordP :=
  let m := table.getD p.val 0
  let a := (amount.getD p.val []).foldr (fun x y => x + base*y) 0
  let b := (List.range 31).foldr
    (fun j y => (if m.testBit j then 0 else modulus) + base*y) 0
  (a,b,2147483647-m,m,1 <<< (31 + 32*p.val))

def fastData := perm.map compact
theorem data_eq : data = fastData := by decide +kernel

def initialAmount : ℕ := 0x3da4804300f044e0a02f53f05b95e064e5206be790730fd04cf9f059eaf04f254062c0b02c6b605e0f1063adf0614c9050b76044725034ae304cb6b031ee3034ff802b1540312b405001a05a342058dc204f0f204c1d205633d045ebd05a91c03f9c80441e404646603bb3f05541c047c5f04b4f205d0b604f13504ea48047d9a04bcc805faf805b95305b1060541e50484d903ec29047dee042649052c6203731f04d8810556a10637380599f805325202e47f06223605d3f40673a405ecf205561f052515057715057850047e2804756d0460290418ae04a12d05362c05097f04376405c13c0613250599f806c5d205590004c48004fa92053d5104123c063db3055a2d0577a904830a040e4603f78203c8cc050658040b6a034028046f9c061bce04f46b0616db055194051bcd0586df04986505011105284e05904d04934d05fc4d04d69c04645a048d8704f0aa04211104309d04ccb304c19a05c5b10443be04f9c905d59005917004add905fe820480b8
def initialMask : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem start_ok : val (univ.erase 3) univ = initialAmount ∧
    mask univ = initialMask ∧ Tiny.code (univ : Finset L) = 2147483647 ∧ flags ∅ = 0 := by
  decide +kernel

def part (m : ℕ) := troute (fastData.drop 8) (fastData.take 8) m initialAmount initialMask 2147483647 0
def slice0 : List ℕ := [0]
theorem slice0_ok : slice0.all part = true := by decide +kernel

def slice1 : List ℕ := [1]
theorem slice1_ok : slice1.all part = true := by decide +kernel

def slice2 : List ℕ := [2,3]
theorem slice2_ok : slice2.all part = true := by decide +kernel

def slice3 : List ℕ := [4,5]
theorem slice3_ok : slice3.all part = true := by decide +kernel

def slice4 : List ℕ := [6,7,8]
theorem slice4_ok : slice4.all part = true := by decide +kernel

def slice5 : List ℕ := [9,10,11,12,13]
theorem slice5_ok : slice5.all part = true := by decide +kernel

def slice6 : List ℕ := [14,15,16,17]
theorem slice6_ok : slice6.all part = true := by decide +kernel

def slice7 : List ℕ := [18,19,20,21,22,23]
theorem slice7_ok : slice7.all part = true := by decide +kernel

def slice8 : List ℕ := [24,25,26,27,28,29,30,31]
theorem slice8_ok : slice8.all part = true := by decide +kernel

def slice9 : List ℕ := [32,33,34]
theorem slice9_ok : slice9.all part = true := by decide +kernel

def slice10 : List ℕ := [35,36,37,38,39,40,41]
theorem slice10_ok : slice10.all part = true := by decide +kernel

def slice11 : List ℕ := [42,43,44,45,46,47,48,49,50,51,52,53]
theorem slice11_ok : slice11.all part = true := by decide +kernel

def slice12 : List ℕ := [54,55,56,57,58,59,60,61,62,63,64]
theorem slice12_ok : slice12.all part = true := by decide +kernel

def slice13 : List ℕ := [65,66,67]
theorem slice13_ok : slice13.all part = true := by decide +kernel

def slice14 : List ℕ := [68,69,70,71,72,73]
theorem slice14_ok : slice14.all part = true := by decide +kernel

def slice15 : List ℕ := [74,75,76,77,78,79,80,81,82,83,84,85]
theorem slice15_ok : slice15.all part = true := by decide +kernel

def slice16 : List ℕ := [86,87,88,89,90,91,92,93,94,95,96,97,98,99]
theorem slice16_ok : slice16.all part = true := by decide +kernel

def slice17 : List ℕ := [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
theorem slice17_ok : slice17.all part = true := by decide +kernel

def slice18 : List ℕ := [128,129]
theorem slice18_ok : slice18.all part = true := by decide +kernel

def slice19 : List ℕ := [130,131,132,133,134,135]
theorem slice19_ok : slice19.all part = true := by decide +kernel

def slice20 : List ℕ := [136,137,138,139,140,141,142,143]
theorem slice20_ok : slice20.all part = true := by decide +kernel

def slice21 : List ℕ := [144,145,146,147,148,149,150,151,152,153,154]
theorem slice21_ok : slice21.all part = true := by decide +kernel

def slice22 : List ℕ := [155,156,157,158,159,160,161,162,163,164,165,166,167,168]
theorem slice22_ok : slice22.all part = true := by decide +kernel

def slice23 : List ℕ := [169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193]
theorem slice23_ok : slice23.all part = true := by decide +kernel

def slice24 : List ℕ := [194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215]
theorem slice24_ok : slice24.all part = true := by decide +kernel

def slice25 : List ℕ := [216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255]
theorem slice25_ok : slice25.all part = true := by decide +kernel

def groups := slice0 ++ slice1 ++ slice2 ++ slice3 ++ slice4 ++ slice5 ++ slice6 ++ slice7 ++ slice8 ++ slice9 ++ slice10 ++ slice11 ++ slice12 ++ slice13 ++ slice14 ++ slice15 ++ slice16 ++ slice17 ++ slice18 ++ slice19 ++ slice20 ++ slice21 ++ slice22 ++ slice23 ++ slice24 ++ slice25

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
    slice25_ok]

theorem groups_eq : groups = List.range 256 := by decide +kernel

theorem groups_full : ∀ i : Fin 256, i.val ∈ groups := by
  intro i
  rw [groups_eq]
  exact List.mem_range.mpr i.isLt

theorem finish (h : ∀ m < 256, part m = true) : fullTest = true := by
  have hn : (fastData.take 8).length = 8 := by decide +kernel
  have hh : ∀ m < 2 ^ (fastData.take 8).length,
      troute (fastData.drop 8) (fastData.take 8) m initialAmount initialMask 2147483647 0 = true := by
    intro m hm
    rw [hn] at hm
    exact h m hm
  have hc := gatherP _ _ _ _ _ _ hh
  rw [List.take_append_drop] at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := start_ok
  unfold fullTest
  rw [h₁,h₂,h₃,h₄,data_eq]
  exact hc

theorem certificate : fullTest = true :=
  finish (fun m h => List.all_eq_true.mp groups_ok m (groups_full ⟨m,h⟩))

end Channel

namespace LargeRows
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def w : P → J → ℚ := fun r j =>
  if (if j.val < 25 then r.val % 5 = (j.val / 5 * (r.val / 5) + j.val % 5) % 5
      else r.val / 5 = j.val - 25) then -157 else 43

theorem w_eq (p : P) (j : J) : w p j = TripleGram.T p j := by
  by_cases h : j.val < 25 <;> simp [h,w,TripleGram.T]

def lines (X : Row) : Col := univ.filter fun j => ∀ p ∈ X, w p j = 43
theorem lines_eq (X : Row) : lines X = cols X := by
  ext j
  simp only [lines,cols,mem_filter,w_eq,free_iff]

def A : Row := {0,1,5,6,13,23}
def opening (U V : Row) : Fin 4 → Row := ![A,B,U,V]

def rowSum {n : ℕ} (X : Fin n → Row) (a : Fin n → ℝ) (p : P) :=
  ∑ i, if p ∈ X i then a i else 0
def cellSum {n : ℕ} (X : Fin n → Row) (a : Fin n → ℝ) (p : P) (j : J) :=
  ∑ i, if p ∈ X i ∧ j ∈ lines (X i) then a i else 0

def balance (F : Fin 4 → Row) : Prop :=
  ∀ (n : ℕ) (X : Fin n → Row) (a : Fin n → ℝ) (s : ℝ)
    (dr : P → ℝ) (dc : P → J → ℝ),
    0 ≤ s → (∀ i, 0 ≤ a i) → (∀ p, 0 ≤ dr p) → (∀ p j, 0 ≤ dc p j) →
    (∀ p, 3*s ≤ rowSum F (fun _ => s) p + rowSum X a p + dr p) →
    (∀ p j, w p j = 43 → s ≤ cellSum F (fun _ => s) p j + cellSum X a p j + dc p j) →
    10012*s ≤ 1000*(∑ i, a i) + 79*((∑ p, dr p) + ∑ j, ∑ p, dc p j)


def bill (r : P → ℝ) (c : P → J → ℝ) (u : P → ℝ) (v : P → J → ℝ) :=
  ∑ p, (r p * u p + ∑ j, c p j * v p j)

def fee (r : P → ℝ) (c : P → J → ℝ) (X : Row) :=
  ∑ p ∈ X, (r p + ∑ j ∈ lines X, c p j)

theorem bill_add (r : P → ℝ) (c : P → J → ℝ)
    (u u' : P → ℝ) (v v' : P → J → ℝ) :
    bill r c (fun p => u p + u' p) (fun p j => v p j + v' p j) =
    bill r c u v + bill r c u' v' := by
  simp only [bill,mul_add,sum_add_distrib]
  ring

theorem filtered {α : Type} [Fintype α] [DecidableEq α] (D : Finset α) :
    univ.filter (fun i => i ∈ D) = D := by ext; simp

theorem all_if {α : Type} [Fintype α] [DecidableEq α] (D : Finset α) (f : α → ℝ) :
    (∑ i ∈ D, f i) = ∑ i, if i ∈ D then f i else 0 := by
  rw [← sum_filter,filtered]

theorem bill_fee (r : P → ℝ) (c : P → J → ℝ)
    {n : ℕ} (X : Fin n → Row) (a : Fin n → ℝ) :
    bill r c (rowSum X a) (cellSum X a) = ∑ i, a i * fee r c (X i) := by
  unfold bill rowSum cellSum
  simp only [mul_sum]
  have hi (p : P) :
      (∑ j, ∑ i, c p j * (if p ∈ X i ∧ j ∈ lines (X i) then a i else 0)) =
      ∑ i, ∑ j, c p j * (if p ∈ X i ∧ j ∈ lines (X i) then a i else 0) := sum_comm
  simp only [hi,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold fee
  rw [mul_sum,all_if (X i)]
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ X i
  · simp only [hp,ite_true,true_and,mul_ite,mul_zero]
    rw [← sum_filter,filtered,← sum_mul]
    ring
  · simp [hp]


theorem bill_cap (r : P → ℝ) (c : P → J → ℝ) (k : ℝ)
    (hr : ∀ p, r p ≤ 79*k) (hc : ∀ p j, c p j ≤ 79*k)
    (dr : P → ℝ) (dc : P → J → ℝ)
    (hdr : ∀ p, 0 ≤ dr p) (hdc : ∀ p j, 0 ≤ dc p j) :
    bill r c dr dc ≤ (79*k) * ((∑ p, dr p) + ∑ j, ∑ p, dc p j) := by
  have he : (∑ j, ∑ p, dc p j) = ∑ p, ∑ j, dc p j := sum_comm
  unfold bill
  rw [he,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p _
  rw [mul_add,mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (hr p) (hdr p))
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hc p j) (hdc p j)))

theorem bill_cover (r : P → ℝ) (c : P → J → ℝ)
    (hr : ∀ p, 0 ≤ r p) (hc : ∀ p j, 0 ≤ c p j)
    (hz : ∀ p j, w p j ≠ 43 → c p j = 0)
    (s : ℝ) (u : P → ℝ) (v : P → J → ℝ)
    (hu : ∀ p, 3*s ≤ u p) (hv : ∀ p j, w p j = 43 → s ≤ v p j) :
    (∑ p, (3*r p + ∑ j, c p j)) * s ≤ bill r c u v := by
  unfold bill
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [add_mul,sum_mul]
  apply add_le_add
  · rw [mul_comm (3:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu p) (hr p)
  · apply sum_le_sum
    intro j _
    by_cases h : w p j = 43
    · exact mul_le_mul_of_nonneg_left (hv p j h) (hc p j)
    · simp [hz p j h]


/- Weak duality with separate caps for a rectangle, a row slack and
   a cell slack.  The normalization k need not be a unit. -/
theorem dual (F : Fin 4 → Row) (k : ℝ) (r : P → ℝ) (c : P → J → ℝ)
    (hk : 0 < k) (hr : ∀ p, 0 ≤ r p) (hc : ∀ p j, 0 ≤ c p j)
    (hr' : ∀ p, r p ≤ 79*k) (hc' : ∀ p j, c p j ≤ 79*k)
    (hz : ∀ p j, w p j ≠ 43 → c p j = 0)
    (hfee : ∀ X, fee r c X ≤ 1000*k)
    (htotal : 10012*k + (∑ i, fee r c (F i)) ≤ ∑ p, (3*r p + ∑ j, c p j)) :
    balance F := by
  intro n X a s dr dc hs ha hdr hdc hu hv
  have hb := bill_cover r c hr hc hz s
    (fun p => rowSum F (fun _ => s) p + rowSum X a p + dr p)
    (fun p j => cellSum F (fun _ => s) p j + cellSum X a p j + dc p j) hu hv
  rw [bill_add,bill_add,bill_fee,bill_fee,← mul_sum] at hb
  have he : (∑ i, a i * fee r c (X i)) ≤ (∑ i, a i) * (1000*k) := by
    rw [sum_mul]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfee _) (ha i))
  have hd := bill_cap r c k hr' hc' dr dc hdr hdc
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right htotal hs,hb,he,hd]


def k : ℕ := 1048575
def ra (s : Slot) (p : P) := 1000 * Channel.rowFee s p
def ca (s : Slot) (p : P) (j : J) := 1000 * Channel.cellFee s p j
def charge (s : Slot) (X : Row) :=
  ∑ p ∈ X, (ra s p + ∑ j ∈ cols X, ca s p j)

def valid (s : Slot) : Prop :=
  let F := opening (sample s).2 (sample s).1
  ra s 3 = 0 ∧ (∀ j, ca s 3 j = 0) ∧
  (∀ p, ra s p ≤ 79*k) ∧ (∀ p j, ca s p j ≤ 79*k) ∧
  (∀ p j, ¬free p j → ca s p j = 0) ∧
  10012*k + (∑ i, charge s (F i)) ≤ ∑ p, (3*ra s p + ∑ j, ca s p j)

instance (s : Slot) : Decidable (valid s) := by unfold valid; infer_instance

theorem valid_all : ∀ s : Slot, valid s := by decide +kernel

theorem charge_bound (hc : Channel.fullTest = true) (s : Slot) (X : Row) :
    charge s X ≤ 1000*k := by
  obtain ⟨hr,hv,_⟩ := valid_all s
  have he : (∑ p ∈ X, (ra s p + ∑ j ∈ cols X, ca s p j)) =
      ∑ p ∈ X.erase 3, (ra s p + ∑ j ∈ cols X, ca s p j) := by
    by_cases h : 3 ∈ X
    · rw [← add_sum_erase _ _ h]
      simp only [hr,hv,sum_const_zero,add_zero,zero_add]
    · rw [erase_eq_of_notMem h]
  have hb := Channel.cap hc s (X.erase 3) (cols X) (notMem_erase _ _)
    (fun p hp j hj => (mem_filter.mp hj).2 p (mem_of_mem_erase hp))
  unfold charge
  rw [he]
  simpa only [k,ra,ca,mul_sum,mul_add] using Nat.mul_le_mul_left 1000 hb


theorem priced (hc : Channel.fullTest = true) (s : Slot) :
    balance (opening (sample s).2 (sample s).1) := by
  obtain ⟨_,_,hr,hv,hz,ht⟩ := valid_all s
  refine dual _ (k:ℝ) (fun p => (ra s p : ℝ)) (fun p j => (ca s p j : ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [k]
  · exact fun _ => Nat.cast_nonneg _
  · exact fun _ _ => Nat.cast_nonneg _
  · intro p
    exact_mod_cast hr p
  · intro p j
    exact_mod_cast hv p j
  · intro p j h
    have hh := hz p j (fun he => h ((w_eq p j).trans ((free_iff p j).mp he)))
    exact_mod_cast hh
  · intro X
    simp only [fee,lines_eq]
    have hb := charge_bound hc s X
    unfold charge at hb
    exact_mod_cast hb
  · simp only [fee,lines_eq]
    unfold charge at ht
    exact_mod_cast ht

def direction (R U V : Row) (p : P) :=
  (∑ j ∈ lines R, w p j) + (∑ j ∈ lines U, w p j) + ∑ j ∈ lines V, w p j

def reaches (p : P) (R U V : Row) :=
  ∃ t : ℚ, (29561:ℚ)/8580 ≤ 5 * ((1:ℚ)/4 + 1/(U.card : ℚ) + 1/(V.card : ℚ)) +
      (2 * (t * direction R U V p) - ∑ r, (t * direction R U V r)^2)

theorem normalized (hcap : Channel.fullTest = true) (U V : Row)
    (hu : 3 ∈ U) (hv : 3 ∈ V)
    (hall : ∀ j, w 3 j = 43 → j ∈ lines B ∨ j ∈ lines U ∨ j ∈ lines V)
    (hs : 9 < U.card) :
    reaches 3 B U V ∨ balance (opening U V) := by
  by_cases hh : reaches 3 B U V
  · exact .inl hh
  right
  have hc : ∀ j, free 3 j → j ∈ cols B ∨ j ∈ cols V ∨ j ∈ cols U := by
    intro j hj
    have hz := hall j ((w_eq 3 j).trans ((free_iff _ _).mp hj))
    rw [lines_eq,lines_eq,lines_eq] at hz
    exact hz.imp_right (fun h => h.symm)
  have hf : ∀ u : ℚ, 5*(1/4 + (1:ℚ)/V.card + 1/U.card) +
      gain (cols B) (cols V) (cols U) u u u ≤ 29561/8580 := by
    intro u
    have he : ∀ p, value (cols B) (cols V) (cols U) u u u p =
        u * direction B U V p := by
      intro p
      simp only [direction,lines_eq,w_eq,value,vec]
      ring
    have hn : 5 * ((1:ℚ)/4 + 1/(U.card : ℚ) + 1/(V.card : ℚ)) +
      (2 * (u * direction B U V 3) - ∑ p, (u * direction B U V p)^2)
      < 29561/8580 := lt_of_not_ge (fun h => hh ⟨u,h⟩)
    simp only [gain,he]
    rw [add_right_comm (1/4:ℚ)]
    exact hn.le
  obtain ⟨s,he⟩ := classify V U (necessary V U hv hu hs hc hf)
  have h := priced hcap s
  rw [he] at h
  exact h


/- Transport by the two incidence-preserving permutations. -/
def moved (σ : Equiv.Perm P) (U : Row) := U.map σ.toEmbedding

theorem inverse (σ : Equiv.Perm P) (U : Row) : moved σ (moved σ.symm U) = U := by
  ext p
  simp [moved]

theorem moved_mem (σ : Equiv.Perm P) (U : Row) (p : P) :
    σ p ∈ moved σ U ↔ p ∈ U := by
  simp [moved]

theorem moved_card (σ : Equiv.Perm P) (U : Row) : (moved σ U).card = U.card :=
  by simp [moved]

variable {σ : Equiv.Perm P} {τ : Equiv.Perm J}

theorem lines_mem (hw : ∀ p j, w (σ p) (τ j) = w p j) (U : Row) (j : J) :
    τ j ∈ lines (moved σ U) ↔ j ∈ lines U := by
  simp only [lines,mem_filter,mem_univ,true_and]
  constructor
  · intro h p hp
    exact (hw p j).symm.trans (h (σ p) ((moved_mem σ U p).mpr hp))
  · intro h p hp
    obtain ⟨q,rfl⟩ := σ.surjective p
    exact (hw q j).trans (h q ((moved_mem σ U q).mp hp))

theorem moved_lines (hw : ∀ p j, w (σ p) (τ j) = w p j) (U : Row) :
    lines (moved σ U) = (lines U).map τ.toEmbedding := by
  ext j
  obtain ⟨i,rfl⟩ := τ.surjective j
  rw [lines_mem hw]
  simp

theorem moved_direction (hw : ∀ p j, w (σ p) (τ j) = w p j)
    (R U V : Row) (p : P) :
    direction (moved σ R) (moved σ U) (moved σ V) (σ p) = direction R U V p := by
  simp [direction,moved_lines hw,hw]


theorem moved_reaches (hw : ∀ p j, w (σ p) (τ j) = w p j)
    (R U V : Row) (h : reaches 3 R U V) :
    reaches (σ 3) (moved σ R) (moved σ U) (moved σ V) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  have he := Equiv.sum_comp σ
    (fun p => (t * direction (moved σ R) (moved σ U) (moved σ V) p)^2)
  rw [← he]
  simpa only [moved_card,moved_direction hw] using ht

def translate {n : ℕ} (σ : Equiv.Perm P) (X : Fin n → Row) :=
  fun i => moved σ (X i)

theorem moved_balance (hw : ∀ p j, w (σ p) (τ j) = w p j)
    (F : Fin 4 → Row) (h : balance F) : balance (translate σ F) := by
  intro n Z a s dr dc hs ha hdr hdc hu hv
  obtain ⟨X,rfl⟩ : ∃ X : Fin n → Row, Z = translate σ X :=
    ⟨translate σ.symm Z,funext (fun i => (inverse σ (Z i)).symm)⟩
  have hu' : ∀ p, 3*s ≤ rowSum F (fun _ => s) p + rowSum X a p + dr (σ p) := by
    intro p
    simpa only [rowSum,translate,moved_mem] using hu (σ p)
  have hv' : ∀ p j, w p j = 43 →
      s ≤ cellSum F (fun _ => s) p j + cellSum X a p j + dc (σ p) (τ j) := by
    intro p j hj
    simpa only [cellSum,translate,moved_mem,lines_mem hw] using
      hv (σ p) (τ j) ((hw p j).trans hj)
  have ht := h n X a s (fun p => dr (σ p)) (fun p j => dc (σ p) (τ j))
    hs ha (fun _ => hdr _) (fun _ _ => hdc _ _) hu' hv'
  have he (j : J) : (∑ p, dc (σ p) (τ j)) = ∑ p, dc p (τ j) :=
    Equiv.sum_comp σ (fun p => dc p (τ j))
  simp only [he] at ht
  rw [Equiv.sum_comp σ dr,Equiv.sum_comp τ (fun j => ∑ p, dc p j)] at ht
  exact ht


theorem finish (hcap : Channel.fullTest = true) :
    open Finset in
    let w : Fin 25 → Fin 30 → ℚ := fun r j =>
      if (if j.val < 25 then r.val % 5 = (j.val / 5 * (r.val / 5) + j.val % 5) % 5
          else r.val / 5 = j.val - 25) then -157 else 43
    let cols (U : Finset (Fin 25)) := univ.filter fun j => ∀ r ∈ U, w r j = 43
    ∀ (σ : Equiv.Perm (Fin 25)) (τ : Equiv.Perm (Fin 30)), (∀ r j, w (σ r) (τ j) = w r j) →
      let p := σ 3
      let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).map σ.toEmbedding
      let base := ({2,3,5,6} : Finset (Fin 25)).map σ.toEmbedding
      ∀ U V : Finset (Fin 25), p ∈ U → p ∈ V →
        (∀ j, w p j = 43 → j ∈ cols base ∨ j ∈ cols U ∨ j ∈ cols V) →
        9 < U.card →
        let charge (r : Fin 25) := (∑ j ∈ cols base, w r j) + (∑ j ∈ cols U, w r j) + ∑ j ∈ cols V, w r j
        let first : Fin 4 → Finset (Fin 25) := ![fixed,base,U,V]
        (∃ t : ℚ, (29561:ℚ)/8580 ≤ 5 * ((1:ℚ)/4 + 1/(U.card : ℚ) + 1/(V.card : ℚ)) +
          (2 * (t * charge p) - ∑ r, (t * charge r)^2)) ∨
        ∀ (n : ℕ) (X : Fin n → Finset (Fin 25)) (cost : Fin n → ℝ) (scale : ℝ)
          (dr : Fin 25 → ℝ) (dc : Fin 25 → Fin 30 → ℝ),
          0 ≤ scale → (∀ i, 0 ≤ cost i) → (∀ r, 0 ≤ dr r) → (∀ r j, 0 ≤ dc r j) →
          (∀ r, 3 * scale ≤ (∑ i, if r ∈ first i then scale else 0) + (∑ i, if r ∈ X i then cost i else 0) + dr r) →
          (∀ r j, w r j = 43 → scale ≤
            (∑ i, if r ∈ first i ∧ j ∈ cols (first i) then scale else 0) +
            (∑ i, if r ∈ X i ∧ j ∈ cols (X i) then cost i else 0) + dc r j) →
          10012 * scale ≤ 1000 * (∑ i, cost i) + 79 * ((∑ r, dr r) + ∑ j, ∑ r, dc r j) := by
  intro w₀ lines₀ σ τ hw p₀ fixed₀ base₀ U V hu hv hall hsize
  change (∀ p j, w (σ p) (τ j) = w p j) at hw
  change σ 3 ∈ U at hu
  change σ 3 ∈ V at hv
  change (∀ j, w (σ 3) j = 43 → j ∈ lines (moved σ B) ∨ j ∈ lines U ∨ j ∈ lines V) at hall
  change reaches (σ 3) (moved σ B) U V ∨ balance ![moved σ A,moved σ B,U,V]
  obtain ⟨X,rfl⟩ : ∃ X, U = moved σ X := ⟨moved σ.symm U,(inverse σ U).symm⟩
  obtain ⟨Y,rfl⟩ : ∃ Y, V = moved σ Y := ⟨moved σ.symm V,(inverse σ V).symm⟩
  rw [moved_mem] at hu hv
  rw [moved_card] at hsize
  have hc : ∀ j, w 3 j = 43 → j ∈ lines B ∨ j ∈ lines X ∨ j ∈ lines Y := by
    intro j hj
    simpa only [lines_mem hw] using hall (τ j) ((hw 3 j).trans hj)
  rcases normalized hcap X Y hu hv hc hsize with h | h
  · exact .inl (moved_reaches hw B X Y h)
  · right
    have he : ![moved σ A,moved σ B,moved σ X,moved σ Y] =
        translate σ (opening X Y) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact moved_balance hw _ h


theorem solution :
    open Finset in
    let w : Fin 25 → Fin 30 → ℚ := fun r j =>
      if (if j.val < 25 then r.val % 5 = (j.val / 5 * (r.val / 5) + j.val % 5) % 5
          else r.val / 5 = j.val - 25) then -157 else 43
    let cols (U : Finset (Fin 25)) := univ.filter fun j => ∀ r ∈ U, w r j = 43
    ∀ (σ : Equiv.Perm (Fin 25)) (τ : Equiv.Perm (Fin 30)), (∀ r j, w (σ r) (τ j) = w r j) →
      let p := σ 3
      let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).map σ.toEmbedding
      let base := ({2,3,5,6} : Finset (Fin 25)).map σ.toEmbedding
      ∀ U V : Finset (Fin 25), p ∈ U → p ∈ V →
        (∀ j, w p j = 43 → j ∈ cols base ∨ j ∈ cols U ∨ j ∈ cols V) →
        9 < U.card →
        let charge (r : Fin 25) := (∑ j ∈ cols base, w r j) + (∑ j ∈ cols U, w r j) + ∑ j ∈ cols V, w r j
        let first : Fin 4 → Finset (Fin 25) := ![fixed,base,U,V]
        (∃ t : ℚ, (29561:ℚ)/8580 ≤ 5 * ((1:ℚ)/4 + 1/(U.card : ℚ) + 1/(V.card : ℚ)) +
          (2 * (t * charge p) - ∑ r, (t * charge r)^2)) ∨
        ∀ (n : ℕ) (X : Fin n → Finset (Fin 25)) (cost : Fin n → ℝ) (scale : ℝ)
          (dr : Fin 25 → ℝ) (dc : Fin 25 → Fin 30 → ℝ),
          0 ≤ scale → (∀ i, 0 ≤ cost i) → (∀ r, 0 ≤ dr r) → (∀ r j, 0 ≤ dc r j) →
          (∀ r, 3 * scale ≤ (∑ i, if r ∈ first i then scale else 0) + (∑ i, if r ∈ X i then cost i else 0) + dr r) →
          (∀ r j, w r j = 43 → scale ≤
            (∑ i, if r ∈ first i ∧ j ∈ cols (first i) then scale else 0) +
            (∑ i, if r ∈ X i ∧ j ∈ cols (X i) then cost i else 0) + dc r j) →
          10012 * scale ≤ 1000 * (∑ i, cost i) + 79 * ((∑ r, dr r) + ∑ j, ∑ r, dc r j) :=
  finish Channel.certificate

end LargeRows

set_option maxHeartbeats 3200000 in
theorem OG.S38f8d371417ee83b31cfe0b7710889ea : open Finset in
let w : Fin 25 → Fin 30 → ℚ := fun r j =>
  if (if j.val < 25 then r.val % 5 = (j.val / 5 * (r.val / 5) + j.val % 5) % 5
      else r.val / 5 = j.val - 25) then -157 else 43
let cols (U : Finset (Fin 25)) := univ.filter fun j => ∀ r ∈ U, w r j = 43
∀ (σ : Equiv.Perm (Fin 25)) (τ : Equiv.Perm (Fin 30)), (∀ r j, w (σ r) (τ j) = w r j) →
  let p := σ 3
  let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).map σ.toEmbedding
  let base := ({2,3,5,6} : Finset (Fin 25)).map σ.toEmbedding
  ∀ U V : Finset (Fin 25), p ∈ U → p ∈ V →
    (∀ j, w p j = 43 → j ∈ cols base ∨ j ∈ cols U ∨ j ∈ cols V) →
    9 < U.card →
    let charge (r : Fin 25) := (∑ j ∈ cols base, w r j) + (∑ j ∈ cols U, w r j) + ∑ j ∈ cols V, w r j
    let first : Fin 4 → Finset (Fin 25) := ![fixed,base,U,V]
    (∃ t : ℚ, (29561:ℚ)/8580 ≤ 5 * ((1:ℚ)/4 + 1/(U.card : ℚ) + 1/(V.card : ℚ)) +
      (2 * (t * charge p) - ∑ r, (t * charge r)^2)) ∨
    ∀ (n : ℕ) (X : Fin n → Finset (Fin 25)) (cost : Fin n → ℝ) (scale : ℝ)
      (dr : Fin 25 → ℝ) (dc : Fin 25 → Fin 30 → ℝ),
      0 ≤ scale → (∀ i, 0 ≤ cost i) → (∀ r, 0 ≤ dr r) → (∀ r j, 0 ≤ dc r j) →
      (∀ r, 3 * scale ≤ (∑ i, if r ∈ first i then scale else 0) + (∑ i, if r ∈ X i then cost i else 0) + dr r) →
      (∀ r j, w r j = 43 → scale ≤
        (∑ i, if r ∈ first i ∧ j ∈ cols (first i) then scale else 0) +
        (∑ i, if r ∈ X i ∧ j ∈ cols (X i) then cost i else 0) + dc r j) →
      10012 * scale ≤ 1000 * (∑ i, cost i) + 79 * ((∑ r, dr r) + ∑ j, ∑ r, dc r j) := by
  exact LargeRows.solution
