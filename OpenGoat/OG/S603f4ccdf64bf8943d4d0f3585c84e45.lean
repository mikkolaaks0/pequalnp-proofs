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
def zone : Row := univ.erase 13
def start : ℕ := 1372106318229590541587861076096091169
def pivot : ℕ := 46040205615211218082865828579145165885702177
def initial : ℕ := 42878321206734628245752235236033568
def fixed : ℕ := 46038844444164593403584793941098150029688832

def order : List P := [0,24,12,7,21,14,16,20,3,5,6,11,15,22,1,4,8,9,10,17,18,23,19]
def keys : List Word :=
  [(1372106318229590578481349223515194400,46040205616508024685547155704477108719879200,42877053556096657976850028849824800),
   (42878322444674705577542163234849825,1438757713205536263457411951455767206331425,42878321206696886171348594114692128),
   (1372106318229590577328427718908347425,45996690679611281544044948222032288257441825,42837716773446104666223691347002400),
   (1372106318229590578481349189155456033,46038886980799059217279364128724996037050401,42878322444636926609614089703392289),
   (1372065753410383275140501329012622369,1438757754742603905740136988338193230234625,1372065713795093090999767600332801025),
   (1372106318229589397889728506103890977,45996692008798711273022441211588021495825441,1370806975087729797240145975721329665),
   (1372106318228381652661734594340488225,44646450247668997683545614264050675612681217,1370767679194540642376564193383941121),
   (1372105050578990350251947726811989025,1438756425515914147565745901287827624199200,1372105050540265764499670017634206752),
   (1372106318229590578481349223515161633,46040205574970916229966465659753970061542433,1049633),
   (1372106318229590578481349223481639969,46038887022296908841746275828224304539010080,1329227995786124835616909836874155008),
   (1372106318229590578481349222441452577,46038887021039398247064315506130047997084673,41538414482359878161538667312579584),
   (1372106318229590578445320426496230433,45996691967300902461853382725878508390745089,1299382717256450193275745684423681),
   (1372106318229552799549486266353484833,44646451535358618637658385957173517322585120,41578980579402954578502205474604064),
   (1370808244014956871574216599432889377,1438757754703346351175396379063999897042977,1370808242775768910051088787979633665),
   (1372106318229590578481349223515194369,46040205616468727515768933670376140755207169,1370767677956599422500724285318923265),
   (1372106318229590578481349223514145825,46040204287281256937186852239235703688430625,1329269869107954808456924592500409377),
   (1372106318229590578481348124003566625,46038885693109477914685590418564815602582561,1330567942123371881274200511212422177),
   (1372106318229590578481314039143105569,46038887022336206047830087088324934425936929,1370808244013747945753439751000556577),
   (1372106318229590578480223323608351777,45996692007541163501454819763610807780279328,1370806976363109938592176432080749600),
   (1372106318190904952253681089924596769,44646451576895724618606845845807115908710433,1330566675672024922368386107048985633),
   (1372106316991650539195968948616070177,44646451576856389073858551770714672987112481,41872123821119718753823563449344),
   (1330567943361311957453105252881433633,1438757753445836954579026515488330948281377,1330567942084686255010538800407381025),
   (1372106278615509321349180426743219233,44646451575598919292475590664169139164185633,1372065713796302016855411027600213025)]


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

def allowed (X : Row) : Row := zone.filter
  (fun q => free q 5 ∧ ∀ p ∈ X, q ∈ mates p)

def word (p : P) : Word :=
  (code (univ.erase p), code (freeCols p), code (mates p))

theorem words_ok : order.map word = keys := by decide +kernel
theorem order_ok : ∀ p ∈ zone, p ≠ 2 → p ∈ order := by decide +kernel
theorem pivot_ok : code (cols {2}) = pivot := by decide +kernel
theorem start_ok : code zone = start := by decide +kernel
theorem fixed_ok : code (cols B) = fixed := by decide +kernel
theorem initial_ok : code (allowed {2}) = initial := by decide +kernel


abbrev Slot := Fin 43

def samples : List Pair :=
  [({0,2,12,19,20,24}, {1,2,8,9,16,22,23}),
   ({0,2,12,15,19,24}, {1,2,8,9,14,16,17,23}),
   ({0,2,12,15,19,24}, {1,2,8,9,14,16,17}),
   ({0,2,12,15,19,24}, {1,2,8,9,16,17,23}),
   ({0,2,12,15,19,24}, {1,2,9,14,16,17,23}),
   ({0,2,12,15,19,24}, {2,8,9,14,16,17,23}),
   ({0,2,7,8,20,24}, {1,2,4,16,19,21,22}),
   ({0,2,7,8,20,24}, {2,4,16,19,21,22}),
   ({0,2,7,9,10,15,24}, {1,2,14,17,19,21,23}),
   ({0,2,7,9,15,24}, {1,2,14,17,19,21,23}),
   ({0,2,7,9,10,24}, {1,2,14,17,19,21,23}),
   ({0,2,4,15,17,20,24}, {1,2,8,9,16,19,21}),
   ({0,2,15,17,20,24}, {1,2,8,9,16,19,21}),
   ({0,2,15,17,20,24}, {1,2,8,9,16,19}),
   ({0,2,4,17,20,24}, {1,2,8,9,16,19,21}),
   ({0,2,17,20,23,24}, {1,2,9,16,19,21,22}),
   ({0,2,17,19,20,24}, {1,2,8,9,16,22}),
   ({0,2,4,15,17,24}, {1,2,8,9,16,19,21}),
   ({0,2,9,10,15,24}, {1,2,14,17,19,21,23}),
   ({0,2,7,9,10,15}, {1,2,14,17,19,21,23}),
   ({0,2,4,17,18,20,23}, {2,7,9,16,19,21}),
   ({0,2,12,14,18,19,20}, {2,4,7,9,11,16}),
   ({0,1,2,12,14,20,21}, {2,4,7,8,9,23}),
   ({0,2,7,9,10,15,24}, {1,2,14,17,21,23}),
   ({0,2,7,9,10,15,24}, {1,2,14,17,19,21}),
   ({0,2,7,8,17,20,23,24}, {1,2,16,19,21,22}),
   ({0,2,7,8,17,20,23}, {1,2,16,19,21,22}),
   ({0,2,7,8,17,20,24}, {1,2,16,19,21,22}),
   ({0,2,7,8,20,23,24}, {1,2,16,19,21,22}),
   ({0,2,8,17,20,23,24}, {1,2,16,19,21,22}),
   ({0,2,4,15,17,20,23,24}, {1,2,9,16,19,21}),
   ({0,2,4,15,17,20,24}, {1,2,9,16,19,21}),
   ({0,2,4,15,17,23,24}, {1,2,9,16,19,21}),
   ({0,2,15,17,20,23,24}, {1,2,9,16,19,21}),
   ({0,2,4,7,8,15,17,20,23,24}, {1,2,16,19,21}),
   ({0,2,4,15,17,20,24}, {2,8,9,16,19,21}),
   ({0,2,4,15,17,18,20,23,24}, {2,9,16,19,21}),
   ({0,2,4,15,17,20,24}, {1,2,8,9,19,21}),
   ({0,2,7,9,10,15,24}, {1,2,17,19,21,23}),
   ({0,2,7,9,10,15,24}, {1,2,14,17,19,23}),
   ({0,2,12,17,19,20,24}, {1,2,8,9,16,22}),
   ({0,2,12,15,19,20,24}, {1,2,8,9,16,23}),
   ({0,2,4,15,17,20,24}, {1,2,8,9,16,19})]

def sample (s : Slot) : Pair := samples.getD s.val (∅,∅)

def recorded : List (ℕ × ℕ) :=
  [(1361129508288187143594563103419642445856, 43556184504295843623266289032456088584193),
   (1361129508289425082453256862977130266656, 41538414482361095645521632269697025),
   (1361129508289425082453256862977130266656, 44601490438599660765432532190818355281657857),
   (1361129508289425082453256862977130266656, 43556184504294605684407595272898600763393),
   (1361129508289425082453256862977130266656, 41538414482398874577384589431406593),
   (1361129508289425082453256862977130266656, 41538414482361095645521633343438849),
   (1437352717914608890086740987399461316591648, 44917313971939983395825761805238970384385),
   (1437352717914608890086740987399461316591648, 44917313971939984604751617448665164054529),
   (1329268561842063252423558561473265696, 1362500234054407049528022102574943436801),
   (43557472234441965386564373309827804332064, 1362500234054407049528022102574943436801),
   (1393797904176725788410415407219801478692896, 1362500234054407049528022102574943436801),
   (44917272474128696384505682518134837248032, 43556184504256229543152855031413680898049),
   (44917272474168310465762814686931609223200, 43556184504256229543152855031413680898049),
   (44917272474168310465762814686931609223200, 44645046581565542126695846532496933464834049),
   (44917272474128697593431502132764011954208, 43556184504256229543152855031413680898049),
   (44917272474168310466943406307649020493856, 43556184504256229541972263410696269627393),
   (44917272474168311675832332434130776129568, 43556184504295843623266289067640460673025),
   (44917272474128696384505682518135910989856, 43556184504256229543152855031413680898049),
   (1329268561842063252423558562547007520, 1362500234054407049528022102574943436801),
   (44601491726329808125134688968855284485226528, 1362500234054407049528022102574943436801),
   (44917313971938745455823369914210968404000, 43556143006446180471835203664134568706049),
   (1361171006058622133655154359496020590624, 44601490397101812340218816101041836885311489),
   (1395157745914222568479637510371221595783168, 1437352717914610126816673861508105779544097),
   (1329268561842063252423558561473265696, 1362500234054407087306953965532105146369),
   (1329268561842063252423558561473265696, 1362500234054407049528022102574943469569),
   (43556143006444942531832775709125175672864, 44917313971939983395825761840423342473217),
   (43556143006444942531832775709125176721440, 44917313971939983395825761840423342473217),
   (43556143006444943740758595323754350379040, 44917313971939983395825761840423342473217),
   (1437352717914608888877815167749647769796640, 44917313971939983395825761840423342473217),
   (43556143006484556613089907877921947648032, 44917313971939983395825761840423342473217),
   (44917272474128696384505682518134837215264, 43556184504256229543152855031413680930817),
   (44917272474128696384505682518134837248032, 43556184504256229543152855031413680930817),
   (44917272474128696384505682518135910957088, 43556184504256229543152855031413680930817),
   (44917272474168310465762814686931609190432, 43556184504256229543152855031413680930817),
   (43556143006444942530652184088407764369440, 44917313971939983397006353461140753776641),
   (44917272474128696384505682518134837248032, 43556184544821048750456195879308183470081),
   (44917272433563877177202341670240334643232, 43556184544821048750456231908105202466817),
   (44917272474128696384505682518134837248032, 43556184504256229543152856157313587740673),
   (1329268561842063252423558561473265696, 44918643199934530372839971853841274503169),
   (1329268561842063252423558561473265696, 1362500234094021130785154271371715411969),
   (1361129508288187143594563068235270357024, 43556184504295843623266289067640460673025),
   (1361129508288187142413971482702231142432, 43556184504295843624446880653173499887617),
   (44917272474128696384505682518134837248032, 44645046581565542126695846532496933464834049)]

theorem recorded_eq : recorded = (List.finRange 43).map
    (fun s => (code (cols (sample s).1), code (cols (sample s).2))) := by
  decide +kernel

def hits (p : P) (x : ℕ) := x &&& code (freeCols p) = x
instance (p : P) (x : ℕ) : Decidable (hits p x) := by unfold hits; infer_instance

def uncovered (x y : ℕ) :=
  (hits 0 x ∨ hits 0 y) ∧ ¬(hits 13 x ∨ hits 13 y) ∧ (x,y) ∉ recorded

instance (x y : ℕ) : Decidable (uncovered x y) := by
  unfold uncovered
  infer_instance

def rare (b : Pair) : Prop := good b ∧ uncovered (code (cols b.1)) (code (cols b.2)) ∧ b.1 ⊆ zone ∧ b.2 ⊆ zone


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


theorem allowed_sub (b : Pair) (h : good b) (hz : b.2 ⊆ zone) : b.2 ⊆ allowed b.1 := by
  intro q hq
  refine mem_filter.mpr ⟨hz hq,(mem_filter.mp h.2.2.1).2 q hq, ?_⟩
  intro p hp
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j hj hb hn
  rcases h.2.2.2.1 j hj with h₁ | h₂ | h₃
  · exact (hb h₁).elim
  · exact (hn ((mem_filter.mp h₂).2 p hp)).elim
  · exact (mem_filter.mp h₃).2 q hq

theorem allowed_mono {X Y : Row} (h : X ⊆ Y) : allowed Y ⊆ allowed X := by
  intro q hq
  obtain ⟨hu,h₁,h₂⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hu,h₁,fun p hp => h₂ p (h hp)⟩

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

theorem starts (U : Row) (hu : U ⊆ zone) : spans order {2} U := by
  intro p hp h
  exact order_ok p (hu hp) (fun he => h (mem_singleton.mpr he))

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
    have hu' := hg.2.1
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
      apply right_sound _ _ _ _ _ (starts _ (filter_subset _ _))
      intro c hc
      obtain ⟨hg,hl,hu⟩ := hs c hc
      exact ⟨hg,(ends ht hl hu).1,singleton_subset_iff.mpr hg.1.2.1,
        (allowed_sub c hg.1 hg.2.2.2).trans (allowed_mono hl)⟩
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
        exact hc (upper_price b hg.1 hu ((allowed_sub b hg.1 hg.2.2.2).trans (allowed_mono hl)))
      rw [he,card_empty]

def result (_ : ℕ) := 0

def verify (m : ℕ) := decide
  (route (keys.drop 8) (keys.take 8) m start pivot initial = result m)

def part0 : List ℕ := [11,10,84,119,184,186,188,190,204,205,206,57,59,61,63,108,109,110,111,120,121,122,123,124,125,126,127,185,187,189,191,236,237,238,239,248,249,250,251,252,253,254,255]
theorem part0_ok : part0.all verify = true := by decide +kernel

def part1 : List ℕ := [20,131,14,2,207,216]
theorem part1_ok : part1.all verify = true := by decide +kernel

def part2 : List ℕ := [139,3,161,22,146]
theorem part2_ok : part2.all verify = true := by decide +kernel

def part3 : List ℕ := [6,163,5,7,137,27,217,218,219,220,221,222,223]
theorem part3_ok : part3.all verify = true := by decide +kernel

def part4 : List ℕ := [129,9,4,138,133,30,0]
theorem part4_ok : part4.all verify = true := by decide +kernel

def part5 : List ℕ := [15,171,1,130,52,94,8,35,162,17]
theorem part5_ok : part5.all verify = true := by decide +kernel

def part6 : List ℕ := [86,87,85,23,12,165,75,135,33,160,36,136]
theorem part6_ok : part6.all verify = true := by decide +kernel

def part7 : List ℕ := [34,21,32,74,43,169,170,42,67,95,26,28,13,128,18,77]
theorem part7_ok : part7.all verify = true := by decide +kernel

def part8 : List ℕ := [78,90,92,225,71,83,181,68,80,31,16,66,69,81,65,79,91,93,245,70,82,24]
theorem part8_ok : part8.all verify = true := by decide +kernel

def part9 : List ℕ := [64,19,73,48,149,132,167,72,134,41,168,37,164,40,227,54,117,213,229,241,244,53,177,180,97,193,224,143,29,183,116,151,38,76,88,89,196]
theorem part9_ok : part9.all verify = true := by decide +kernel

def part10 : List ℕ := [96,99,195,226,145,148,192,247,101,113,197,209,212,228,240,39,166,55,179,182,50,235,49,176,98,194,215,231,243,246,147,150,141,142,100,112,25,144,208,107,203,233,234,51,178,103,115,118,199,211,214,230,242,105,106,201,202,232,140,104,200,46,102,114,198,210,44,62,58,60,56,159,175,47,155,157,158,173,174,45,153,154,156,172,152]
theorem part10_ok : part10.all verify = true := by decide +kernel

def groups := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10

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
    part10_ok]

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


theorem samples_closed : ∀ s : Slot, closed (sample s).1 ∧ closed (sample s).2 := by
  decide +kernel

theorem hits_iff {X : Row} (hc : closed X) (p : P) :
    hits p (code (cols X)) ↔ p ∈ X := by
  unfold hits
  rw [code_inter]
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

theorem determined {X Y : Row} (hx : closed X) (hy : closed Y)
    (h : code (cols X) = code (cols Y)) : X = Y := by
  ext p
  rw [← hits_iff hx,← hits_iff hy,h]

theorem no_rare (b : Pair) (hr : rare b) : False := by
  have hh : ∀ c ∈ ({b} : Finset Pair), rare c ∧ ({2} : Row) ⊆ c.1 ∧ c.1 ⊆ zone := by
    intro c hc
    rw [mem_singleton.mp hc]
    exact ⟨hr,singleton_subset_iff.mpr hr.1.1,hr.2.2.1⟩
  have hs := left_sound _ {b} _ _ (starts _ (Subset.refl _)) hh
  rw [words_ok,start_ok,pivot_ok,initial_ok,certificate,card_singleton] at hs
  exact Nat.not_succ_le_zero _ hs

theorem classify (X Y : Row) (hx : closed X) (hy : closed Y)
    (h₀ : 0 ∈ X ∨ 0 ∈ Y) (h₁ : ¬ (13 ∈ X ∨ 13 ∈ Y))
    (h : good (X,Y)) : ∃ s : Slot, sample s = (X,Y) := by
  have hmem : (code (cols X),code (cols Y)) ∈ recorded := by
    by_contra hn
    have hz : X ⊆ zone :=
      fun p hp => mem_erase.mpr ⟨fun h => h₁ (.inl (h ▸ hp)),mem_univ _⟩
    have hz' : Y ⊆ zone :=
      fun p hp => mem_erase.mpr ⟨fun h => h₁ (.inr (h ▸ hp)),mem_univ _⟩
    refine no_rare (X,Y) ⟨h,?_,hz,hz'⟩
    change uncovered (code (cols X)) (code (cols Y))
    unfold uncovered
    rw [hits_iff hx, hits_iff hy, hits_iff hx, hits_iff hy]
    exact ⟨h₀,h₁,hn⟩
  rw [recorded_eq] at hmem
  obtain ⟨s,_,he⟩ := List.mem_map.mp hmem
  change (code (cols (sample s).1),code (cols (sample s).2)) =
    (code (cols X),code (cols Y)) at he
  obtain ⟨h₁',h₂'⟩ := Prod.mk.inj he
  have he₁ : (sample s).1 = X := determined (samples_closed s).1 hx h₁'
  have he₂ : (sample s).2 = Y := determined (samples_closed s).2 hy h₂'
  exact ⟨s,Prod.ext he₁ he₂⟩

end TwinPoints

/- Twenty-nine integer dual certificates are verified together.
Each twelve-bit digit contains one price.  The 31 numbers assigned to a
row consist of its 30 cell prices followed by its independent row price.
One common branch-and-bound proof controls all digit positions. -/
namespace Channel
open Finset
set_option exponentiation.threshold 512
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
  [[0,0,0,0,1260129832169500267937818785459538708505922379449032393979494144570812101092932764815230332245513371654,0,0,700227839111134273608317575880234186722720654402270666550349959176431659924083517838119910909082087428,0,444285303474036642028619832013756764426206723323446481439016480799561390291790180839980281496600576,0,0,0,700022759308288019483155673719534975414515147702902221422461522181801606720589292283284414583843860485,1259856509274043629539930477367987227403201320568945220489373411583305133498507081295880497949361336320,0,0,840177759766866965362198245054368742499669348341713300283924653586441663959156695746705097831294738442,1120145777429502967044597146385890772558022504206724338911343591200893163859585757149943319301483134989,108488467499756316107296618410515009340637003289337407456009716682210555592102430279305409855488,0,1092751251876972602392197322588232378872457919321456420952524299783899425605744066560,1260129898925209730750816681775554810675754252061652665687159173178819661949305980388815922857223712775,0,1119974898466631781096813756347716736196179428532805852698537581139322618484570428265266434439225856005,0,91799026273514030476535331490677158127855710774406408014081086440176755792469495523134129831936,2520259772821345487446727094996145890803343239768591264139934572990479555386936801040131127237419237399,0,1820305381777461490749085562350548442138778310486082458248714822733647317843346726422495108719892819982,0],
   [728500834584648401594798215058819590173590269310915185244890257741624484408961531904,0,560038754650861210485612232361118260912768304406330037629927571278521744598592734767194441737624891400,1120214229169599786795681436599845674861560544119396672440640886211198629582631313417165176971670360070,1260198258862205707712824804642209702842480612416841099151404571965106239716447542635902941384434294796,485667223056432267729865476705883468561512538540412643684776366343094834131225280512,0,1400113953648906268409931609926456153951213347696723176238908362938989005637789834439351833863758315530,140120749556417670377027736145352812917614082256158883274430648693990351065858941612122739729720422409,279968092782410706929853550087046164802050836970380236129454920013215525387841632306150661269860909061,560141298720054226154359321916588578205701764676817136939252077638605984227414395412295363097180258308,0,840211927221855436865064681251154546127430470444946921817298119732522561343002242778095703521417519107,75109591514537429630043026187085840677313707233677888705339066849847520321081704084601810452480,410109510896815342903872988124889511091008586183312916903254196245171261020079796193695878067781646,1680047887326141953435603258343765018164858083104765001931172274471942620002294443249376542919321755655,0,419952164193510438630354427849314507039298935457846765590245224914098139351432065868602127787751374848,33391093724317729537640577858271459604534619002876843859138507653119560233944618056702501081088,16301759337877757711684916894486512394655344328251660487080534667620517737492518935086497792,1260232401273870405382531715946548413004440983793374435383496936204724893243793040293195819470957879305,0,34175792574734561377627613305923276184717052343536347724623984204794127823088350796856425439047680,607084028820540334662331845882352277884749348180911615720793417891184944928820035584,1119974898466629790711235407475532214203441519096912746414520053590874404920516963290160662961182494723,0,140189101141563160427779790489544027008167106352506088834530796813331843781144939744767183692157177860,66749594873985441744013725120988100055402597366448270393043620698937084795792453275074309414912,1400250606746826856073668724261746819703354347138810017644325236737473420158007797635546877945798754310,1680081996348749962642735440079171134365497716629969284217139490557743004422118394689439933861873098756,1092751251876972602392197322588230508607103698176826812797731468883745358016308838400],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [560073030573940854952530753680606479732844671634244864991734546079383205925023536386493010759764713475,1820202754248861521894408780705723676972928862489647502153154288953073409086723640546516439694921736208,840211935565556785952803342723478729304607114254780396488189639462905692574966387652227972489386418187,0,0,980230141054807535040283401415032699268276708477973790991727479229578284096843207972549552293825007620,0,1400387351655993944787831995204841888722052508507112011721124099711616476698793841620876649034653147150,0,979990893813275562182052067389587697380047350724806273716767595626565588602622229340016729558288994311,0,0,560243801074832972211395905232628358589789439686991706947133250737791849872861710650529756936818143239,0,700056968487886882804448099678880901565479305798018406693313835605931350562453231225616198173382971395,0,0,980059253736009800207750980746602020381638906668617969920914281942333140542787620863600366752561635334,0,0,0,700227822419661981089667877385359146587891896706047179756139139255705512652645193807269055370056712201,699988650285678517577932028116994301894962334527157684156694442305520713232278218877069628225934598147,0,0,0,1260198250512391262131697180367559218467233116663172369230031345451136504698168166848372130702373703686,0,0,0,281474976710656],
   [980127622022817737348635514779352949018484307586364285665781674896774702909046844932963336676442152967,1120111660055042976528341422617843199865395172347718625578319244944317853311836407153660258464154292225,0,0,0,840280212035000648548171608923033746663319201786131700116829963626951062391065398309525633255186903056,0,279968126153136558100568525866240112364362288593679347293678017540550807058015288999880077550741889024,0,0,140052448037538427481676861297802889151001608683967832103842758492797978361679822893146900476941332482,0,0,1120180028335739307688426004657604756160685578978676898386735649994389658194822274726220416165882134538,0,840075165631405713609028676408922625068411079296547590062326249301094946066424276353036141150001442824,0,980230082636691297932434253061451117124208582888007820472311177313414009719275448653772563996890664967,1820339524187093629687496602352246653305515800854054677970375003412563930927197615526870413746238418961,0,280139021805444492681644949562827196982313144309133396082095610147827671407698697730829297780390916102,560038838102110075608573066330003450695760493414454962685303872332288644478559897821875789952668680194,839972730046595183297142893900514815638143558573860445099768449012034947688886684016855730509366452233,0,0,0,1399977200422520293918985704074716565398914684469498514558998816897023746187953810099632709729572134916,1680218732906067061040348690696068302856952927894895665654067458945022973848482668452764183192930373641,0,700056951800485180368817375407786989129557740095391793373292182105976302693938970851008594769019420679,34175792574734561318320347298712833833643272357706444319152665725155515612490248800648868384473088],
   [0,1400113970350564736792578250223249447919059663892245129300110192060926467342655882376725466007856005124,0,0,0,2100341817787068029497764256991065650733974554120721747960114908611403984630735542104520205882871590930,0,1680287109532504264730754251101764633328009745327700255635510593288085501762318574664201811248606662664,0,0,0,0,0,0,980230174425530899594845978265795792740408979952454911363834817775056764931031642192226534772896198667,0,0,0,980059237056760220748838925126378251067476242142693198182211775220170312836683179558783935411010945029,0,0,0,2100068353030384982904263004122248234133474538588669251308874094880719453553734673322156119497996546059,0,0,700125303379527022946374025478730460858679438091335995283570521263138804932564806629031348736421294089,0,0,0,0,0],
   [1400455719940765342668326975357856385678095373758942369019213964395286349694844200245357286621043535886,0,0,0,0,0,0,1679979510705823319101847540079200917821034339557807340917245711548254946304602132700214507223577042951,0,2240189169364911055881384048406569174953125596504564117830415107961079689827982787557315496804844892173,0,0,0,420464817775646257679606720817788453859234530814715052863556371634962201116864948040393629873112903695,0,0,0,1260232417957196544867385462547012082463922679836615433573761546353691211766968624594576846059238096912,0,0,0,1960084373412200416181260495899011037342238464732804419310062577332544594600913239326146362772820111364,0,0,0,420020490747564814858494959922062992900295231031478677953805134141238927236298595122970430546536058883,0,0,0,0,0],
   [1540029581698237157104939621395669253105695612627526232754257537790804738943832007194341477970794795014,840075157279551744828092938198928891893762428823564354917061163159914825963363217790120707425166188548,0,840040981486979993720792689154763501333347968490631372096708558936515815693220100246010992488116944900,979956759751416356575233887901681732693953042329060771808331558771763772736102246296044259132833804295,980025027873090766980543870924114986255237596124409299872742994602254116335175715051183655529824149511,0,421274890240206475198552317630234652951116420966137124387167404032,1260232392928134508998726387693433871222616639106002905311610868540981341672902008455736037079821348873,139984046386115250019092988631883531341700507435492250722410559746159626687303366820446004577816305665,0,840246136387189577917713359235858681719343312886654592999486256723144459932939158426318758665124876295,16703697989882411901733585017450364748088625764448134434179873933254396079281802159862407233536,980161731043391197802402882127141167546325864331784208859750413801594788981549913103690515534707720198,420293980549602206424082305444629266371149938369453517312332292344118001303657305454513766049079382024,68384976246177744123997149434975535354761386567567200790413387126959881529226993699314543689203712,699920273651100133722081222799420017817466989238249123100355238287490584614237706005865675763897884673,25031098077198253956392961725498628867212543669668122296328860042492508277924048859367905165312,840040981486978005035020007151501332057164697351132241162477658992071519423118272797405563222224850950,0,1119974948547156284955246307986416665646677779182296802980184584105206869596074726810549019859008647178,1540166268172991221755496489068801431193659827243318862030719894632384229211313177800474962624935665673,279968109461661280428124789868431060219229263950735316638041350615834836685445703111387885597949427712,0,280138971735100194137054416463387250884478223524865640263296679958226856153548108809009130605702545413,420157218950995882581682872073387447806423463525312400901182999342222448168497586051445364727796989960,0,100148840223835414576950689328653895562951731436568999584475713663364722236665559850882183462913,102644222111287614533935933857217519671240208638897807966738689838643765102054280049226208459636738,279968176227552440767359353453941958978454734526716363999200863389445142940939592353884861533742170116,700193638271164180120097439935200996597310795418182015351933568202100149599057969332457908935998849027],
   [66763854125091430533154787989837220618224285196548360537166834025838587415185826427317568667648,280138971741213291358944221078531569090490051574394052338885616331752980448818811008537083852569473032,1679876924912017427062904317870707719160779865852768447508057676890762197855005222069534247711823405059,0,1400148121095743613161030102265333962263026997987708168011961009985353328540932233562291607454911324169,91799026273635299075672824176983595774585407816400882373563242927584371385205735460354952003584,980230099328162098359928266408070344828722500320200948890804551243256882435018036206883276070236233737,0,1540063815910974116932650934656318723578782609169312586030609867142213674099331945745109165113757184007,1399840488892225709161024399098567729481802268752726478078841847390106661369023563434525109601517473799,1260232392922018924675105817035533967112648463621984148554055044026200942620686451546114177612407386118,0,560038746309198887881440368292960251552983300846102509701449989728941823801116236593009982996192694276,16695548354007157221365897347462128468871733025594227040786412763331162578751747391872332464128,239305655576626086773106672615785726141802797253145439138415999312576420737404190087910822151979016,0,560107081206951130842031947397923309775816008986477940942212642837124184687415435302726542812516470791,699988583515716268861404033203318537884513950250137078624173273007956052491572890675167286038322229251,8343699359308947906436993736540354388216152654880398045409783105019717636371147829630170304512,50076456898443392235895609760667242807941673555992929153738821374155301122306538469479721992192,840143533903947434325968866144007127044833263566611993763070579253315729613099967350922651721558679562,979990885463462110640313291772561337692955417740437771668389987962378784014400541806582122134605135876,700125286686014709783440897568865656084089002148414603550411103711390904581658058964908509178944847877,125192157034536625035537155631236441664204842234690141951421677463709204107318354987205051547648,0,700193638271163184259575090389345172705755995102762078567922062090899911503133999998597696794906337287,0,16697583900199285068718528345917282227392151154338859476406400772341044362592505425147637825536,1260300736159400930172217777171597300701127173160777255927241907192358639901494562788378696625657262092,700227880835743171028460919552478915120113247935462781340602161017475759733408550974569095597408690181,33378871509552473952622907505721703839114440195803169731919671932218695990049903615924749991936],
   [8343699359066173580454932552140928989418009753987264527889315464094947787186942152904695349248,979990852080517027915556703236385693090945897149953648283147420169024040915716737911842349739046629383,1260232367884813718619466189286559185262959444951937456434254138467944800934136638656319913861576691719,1960255110501630438652085772986237210223776953936325695119067749842097837573724803307970404469067276301,0,91807174417419249849781026261330436496705695951959570222350382919609890451290019689056905986048,1120043333500994072191475175475074585107426878706862153392818573565220318072305256285808857715205763080,420020499093298226082882758971972303799867078334100964794503633243014488079690844629865440369239404547,0,1259856417475014868438650211144284165913564621783279781803778143474750364620096121919031231003429449738,700262090001073830818306594775898222733245271339082298582022532073654587858049041747664974306430959624,420020549157532410616412183272239607886147523292617091006703696870996587559844876923598888279369330688,0,3481869976075724958697978003423684280520510921967428284523849850026458584632972080578560,273456412979210768726905992121687875130365608533918052344298395474873308495613115510427331101458441,839904328395169021408880426042396822169930382134802447318659012244437105788378061908591640696443662338,0,66755708467559322462341732607115390801303557763242808023245562060621398700164593525456023601152,207499423913271464877349614550069225077981036226496653401957930238743160524152832,41726649913439637692487156978085838040888788991473196897126567175247508963702979277073990811648,0,1820236888322941448961188539311459921807058902106627904920945259557514174007403943940141353335435345930,136711516036826228706510208689280491901997794815056067436590784007583972887601897419383298687242240,33384982616145951753403245893654810429682933625836656031419514964506833949302544864592655286272,140223276934139883796376534172820200690787449103369570269006575099439165264187571724749014112600608772,700056985171209540297938607568656684233054793311320042537208261630831746957685640176479887024526991363,0,50084603550136454044704945435743886834103106667960249439985728548808716226286618759174792695808,1260164108104803619867995557672549806022402418539960341576327919631403777410147194753614914954677215246,840109358121562356283892271249438951539542534282509876094496504565208333563005857177592962392082374659,497323503201997250509334284248081709017892026371053251219058076993282903553615866101760],
   [0,1400011342824004288587363668444522014454464835517627325692648916155946239861528627077973481259802845188,41726645933882085810701426333336533747830121161417070522264933907097011682627495138868171124736,1679876908218505611587309774229931989205077716289866117004156903991551791191491396279231650785916895239,699988633584020547975671702350778518434811243907980643430902790507528579542188608318058105346300338178,700125311717112290508168635760835174582517313960399758479961282345682097874678663924601053655829864452,980093496300585808390715867130736171971744546957234180017746286403425955987595847343103248096483643398,8347773431018872195404081474782337524958458974960948607102089415500970130611625050694530105344,0,140086573763836967936605691673727863424891312469644162720421642282311309874823914461031829353430802435,139984079767022302121071849132630780151529137265710774543815185750720425786935945795876847744698036226,0,140018272253107857996941938220066839581573572500228827288200052685987125246226010765317399027159924739,280173147527675923344875191923576297055963340272782758216308962259271421683280416431265945024039243780,68351593299104997683821640136946029868266231171242009558937519045480806857818868154733922120376321,50078493436853478793350075965459969939056416839119451159369779082561725276954277010162078195712,1540098025076301791083420625768619404961420501544434420869664881727731801229424182362412843846944706572,102527379761240024539871657494362319597378153571997470561865137226635679789955783390380023854661632,420191369706364913521499107922655535903992881222151214675685022928827435735527887834840003506329374723,0,25049434882855062593660234423352412196242748536114593755119158499618123232050631468204035153920,700261989856314145351891346629416706731018182925585554538369534937326098120339619258667569921795330057,0,840040998182527850161850260896132138209320160272603835798312899943771209840380716130757871692146577413,840040981486977506497407989623153842100710976033712916300885755508626733945144332201260998121633099785,279968109463698316404459275954699505591650351364266680334564130972375556620910619061793829539503149056,1120043300126195640673639025815061603289410787467723669725937562008149894400503165889680938305270603784,0,1119940864545461670509082046620649503050614664962651716547491298417390127414918837127039768231120248836,116832161884618672623312482682192482594130647778053259344734096427237393530222113833221565186051,1260232351193343912595729991283554554793754967094711743872502626938511484878117357870569799431722385416],
   [1119906605293484953929638084510571431430176661602671647524450421512276426013176595822309722612148776965,0,979888408147931076806274769737945877871890633253045223075624811984328634263266836870629107894543478790,980230157740165735568975784337306027710875910557095114075328104416799729013691119290563327473787883525,279968092784454705431616387721856352887827407327472755038802541414026035497488207004245218367362830336,16695548852058924079565777626901482875391763237015229710072119947833342209454653779190143254528,140052406321076678349301309536984365141641427252121227250941419143910754237380821329258363038994546692,34192486085058188501818632069418595868558264455896730499207987359410628085143839614445576060403715,420430633637330154357630412962568157589027695832444388403517083695804621266336652464182060279264206854,0,1260164016311885967788825751064257637310744893466809858749906614396651874564538632200558378285640208394,980161789459472886278778306274168167821888399064384304765157985420642076007411278111576710478259302408,0,559970419753111951829074921522807886726610045106448027234164407231481826242624159126320415993927577602,1400045585380432650673805351192451406147649026061177115440676680709615580387925288431187320971188002826,0,840211910520198462880908164745202234995315313677180372001052558781866549089272196586890443672696938502,279968092772225526319680299546834399212801848250761044793712822423232081181433226184222614363559694336,21711016731996786641919559689128982722488122124807644443025677591121909252096,1540200494029795665791282356411026505296740111053969371821054382216231705969704588681863298009700286479,560072972166005818047563270008317324310835489551745144990439230349470759750194380304751618724187889665,420259737993168870740788936400005002759998050795511802671052537913976532141041263442644763246636040195,102527377724203805371766806004636793113973403782759008390236110222766732993050302903164202850975745,0,280070720296751921516585028203152704717509067911466382796581090567455055266611699697230007440032935936,29642776611600010806818501745895749572512343048948024586895468080663881211445248,1400387318262864178532889941056204685424205552666603456631515029921009487652515899408316327145691443213,0,560038729617722119696644857774485506519379631981339035462598417983583517951375488666484992776096190470,279968092772227516462632536312950505291507416480477096747471758569625402213437102697428383900083687424,1259993212452491705365561469276498440835017021388972069030237641682117589975829158211201811495952371720],
   [140052439695873120452804671521041789801148932856540832449772894920756465148464660845973191547303260162,25051470426497526368666393553068171128039917677620134286450287476884792138377771222487923687424,0,50074420857963448173539286387780218497048997634086257940633509258472309963978834065333640232960,34242542172591393486571241742189374239974096306223583381955723152871742552394718202500752613605377,0,1120179986613171425195055241459281984502997665550727315030924922794567421125406989500671809731497603076,68351585149469122666283469442178613695726993980868957406133129231606792377800714405807880866369540,66767930186337045202368172568413816998418200461151493283680823835059093645090430844917833007104,136703180486108512820495690545657003605592870048631690243366794136106163088292754097396825144164352,840143550587271582817863836244251606338169187818860655984755090681921073632283100261298754314796285956,1960186800651273556439855696684389558633630529441923923860415824997642355637002008862957423527483981839,1680116155453924487344890252739367146739344427064930518221686031356265518478544365720460510533987127303,0,1259856450853891350009231210520810735999557293926584313504517235667637233856557193470882854272784977920,1120419217144895791847270720292164408885393316864539577959354095845585105283135101954035565485025673229,0,1260232376224436020457700661518753101951571403139920045158607205941244696142817939436479180850509926409,979888374767024522270158452839160378630450426881894803723307761454108213945479916821468541227987107848,66767928694124502347009552938488901393975163471574305443649318065269805825927630064388501667840,980059228702875184113506007543472093106418388883258562456258122684442849211689526804501505683522338823,16687398718132258232588865401554282504883004689095476017712266339832902966224790520725965373440,700056943454747292992201433853729456625833212787510052609127174990053032668895928301942363584483819522,1120282555715504527027565524812430453889096118498472203402912918689782492295818245050245531806346559502,0,140018222178688990298011006612982787338870230230362744850427180813862640387141619848015775122113703939,91794954688784331190565497879339329730501648587709075526632752348435788880827711164963430072320,0,1120077475914696303889550281175748256409337305537752407653121096476895052343284407441197354208009945095,239230550061172916374900948041477703032870687677442223604415536862807909020409364918207096165507079,50070348775060950492825542036070718006093325692058062935657621307954960091118915041586885689344],
   [136744890834758844828453403333743192194745887046049544375008570282084269919779624762309681579311106,1119872404475924244867314640865579567364017759826636663072222896899114118025669444773270391674328064003,699988600207186075006616373207436237392370397115505938313764620634933143133047096457724308807512764421,0,140120749560488758390100407431815369223009259721665620846355866637546650657766688229211016361744007171,8345738384699704144699946512386433871526908527278211964049409524121457065970138737232620560384,0,34225866995094108630574919643999788188619696611125876758521439502239497427223624325519090483462144,1259856525961444337086432598249229711276888895523612719489422320086359032507226020652170232535049060355,979956734701984458509388923535825326821678889660869622761882582704318125648855562291263549813882368005,139984046386117736392233890419100193204451548323408220816873120952581612110083903871185190070521954304,980025061249925239706617389144329495288761743762631298709142749299086747740153049344680269969610530821,16689436748754976617160889907333847466464415406361126423097917969290165616835414301614243069952,420123051510271635538467528591955987821684935854461704863966577848206948939629102481584829784905506821,0,205121515228957344359277071825063729753342562886622163328394148393765985121788389092156925978619905,700125328414696685602531761539468538114337945080210667758138258671237811844102002062635069652527489026,0,980195956914457877126222152847787153059893642090733105567426424380534410518722894362174870872867782665,1540234686515880723615415208362409874351066567971516250251873755748111191757360416949661104707456790539,0,560107106229899571800573284990643482972327105470007961117708622181034555129786765261726327649414967299,205071442847125500019940794899356452627786356350484170076910390383740124237023349910237815119020034,420328081222400744132457514956950818527677621427136672326381370680520920238270187230977851046305484808,139984163222350709145514532924675103153064761785436409347767614174222701594155389037779665127601082368,29657248855907610552862118535350190398918777481592218141754672965207182930870272,980025052920484635151637751543953471973913016691166563903768214594093531009999383320949447800601460737,0,700262039932768060705901291820673174535037680365341836554839330234378139645103546654356091892490313740,280036494433831893642697613862779785168687046993236338460166255617016069211508677079276418012003971075,2380070613259631044684829629097896172773061787471346157585645994623822056900862178103564188163091001358],
   [700261989876687987713653817774476065192145196694548523795576324965542977699906291389610455809614938124,700262039926656952655095657241930866603268762585898223836877236091068306591768295657542010050000728073,0,0,0,1120214129030951210229693108011310160192524749093423627087249580887281676135528352798549956701089431557,0,0,0,1400182271851111151645380877770180107358890517054821387959928629298371570969854593233237542693605769225,0,0,0,420293988879042313777183104128287906627997539544049162273354076762491866356091930704692606956862439433,420396424478108614053641712960734593550033932065262390543597577844381734360514829885981161997450870796,1260129974022578034298040038175309209076782272489059735174460383490318173725747703062789041997291282442,0,1399908923932702092852490085532155043605443513960542311053903418290235601671291589589677753631802167299,0,1540166268177063801981378728305057083703899263908799433468686647977459913393214473676175203538577653770,840075224033221683712959778836121017550628181259621007723867333023547146937042151997891968151064707079,0,980025094634907358529332732759165523883410319094039540504706541913934995954414293128908811639009095683,0,1960118407363922584908550565575629699615302699693771435187086768688160495716678250578774058667085996042,280002301947746835940011275590468113582557170993873312337970003425829476814769452619887005656370151424,420054666552363258097713873180278275081579545351833167735146969779232180708069538467935620609760849929,0,0,980059328839489709735655775934246275843375693761125040753316803763108794634368375032568482702443982854,0],
   [0,341757925747345613183203472987128970415870804586084040182786662115940300787434952197655422631411718,140018255557560498393453611101417720493173794182268715022152177358015798360048358604858453177283911680,307582133172611659037876464626425594252965980943285027951327774879195257081813141713777312944619529,560209683675930540972440838241855185887324557457011664707960410654410409274254500510331680771218120704,140154958731933508834466596673805485466309680402514276871852198861582870874391269140898217037848903684,559970453142168142725935357556100790073228428890996394205987178399245823748003297652782434730538733572,0,273431381881133570384021276392551551159521484437954847627195459211248919376872955911355548374663175,239230548027120758101375074690441240296453288784055515947117952960772614607359283574113830021627912,2519952140607648372172594234560857548779819026283011045139491383714743604991390532619573848696281968649,1679808606719999713488007142114246531715582669124085558844004593165424040695750372964980115474122600451,1260027354851937669290100750662147366408976870899840077646580960864229825359360977854641661289349296133,280104795942524464564953566460250386416631401301686182792236040805812122312067484377630631762690322432,0,140223318660786813296506731046369393188311065777652017256103272354928255932393515011989809342982397956,0,279968092772226024007167141099812341416120204957620781003544776071380481469339121657823264544158396416,559936185544451550691097814516935320637014504847489043591987187979551737816060850196822067500088819714,649415166480404197968498677111472815397599465628414071677900852794038622114564643453157451925291024,1399840555664232951632872051075183663847763495565797355946990356342378716305205780211186467969819525125,136703170298938973774115973843253562109382194429105128082247004833176865903921526662732469000732679,41724607903380724982525316306039054945900598178927789412662986033512294788144781258482870386688,0,1399840463861128626487707885413634663108398245306939885938076220714258216280613349293891325314455326722,1120043283436759886201062703774530908250210694504814555062919693246243036766606869442422704238774722565,158456325028528675187087900672,979956726368468289424858069353029048259843366068748187977208174350068495790841604369879990553051938816,0,979888416518114888596996080597987773032972041221181359144955221497539808850223134974135106223803998208,341757925747345613183203472987129497080173182203845257976263564355140407375917655139747840196083724],
   [50070347779564322868984890108778252295451352873082295676968522508140879237389240698822885113856,0,1680047787181378787677897230589100511244497521234408183001139706154813232278379790037391898717068501000,980332643393285019447373804283181869987998755323394201944736907282978816433330872673604151818231787528,1120043275091022994199805757986213114596642997246287202554468817406710636541137608323790707459115466760,75107555472721782125950429598871174807370153638878673165598115219851070954441225036224626950144,1960220984791619234918108004886353712081748626709236970448473122242477720450064666291446974040252669967,139984046386112764131293181471158564231562912365637753626564306209016450560696891663996599873130463236,0,839904320043324004810835895269218862584560084214216041360300991605674275349544087457666051323662979086,0,1260129915624824198324603368954197067478907246928423377175808775587175943322359706593037344195146178569,1120009074259201044252643506329687130263618855917242749431328035882305229574742667714240248779808718851,16697586384872857402401174972856964897692362023156742958878425734057357312079841227109415518208,170920689520104011913822219261512430903843746396383993213793210845486021718639302002959858469437445,840006830731610465822198039850988472047792464173095408728151479084900019482296964131080644356030349313,560243801064646301574478723597417705125191133025308936042275241715631458279494592697673740938815504390,0,33391098199984023614192141122846760181295202925111210496857280227547634812561802173124368691200,50072381335370813132551710639393118213423824601465503749290554382674444635705872815708755197952,1400182255169820557745481963449416781943667434649924464726293306405931740354095327669876417272481873930,280138971737141208335207670869179537335846054449004904663330024837191752114576318217535036106341363715,420088850676412151441787054502747352593941029019479273560092649516303696098090307333722375522533507074,125184015852184817682554051510861399640089251090173746103206895013667981745301844249118376984576,0,560004537135711630176786463254859669257138431267117184443361340377042299897070632134825472068897738752,839904278318715107512168613962749397577252447615922557345957348253990682241312809953802938622224121859,33378878968065435156394383381009792780693605380137927572235464760900973787055629650525526466560,0,1260164032993171589184742896126316187195339262888506873153559482570030796164080351025738523090486337543,66753671928420527505736818141468811218583192358710523917925219787247259227932557965178777370624],
   [700261989856311659099959693277512536534124581674353338163173918158655386691498056143696697884512616461,50070344298301668000478395021102515217487128036121554529093665964710139247242087187342742802433,0,699920357122720850335736863317595508050028969764779527146721020365628171074863862163585597673622773766,68401667716979021772843718510654427133978897624841309025088988911494458867896515067473172870742016,1120043250051778265308756727093178044981096594296040011660275646757201199471080201127109626743526260741,700159479165988163326786913161058392027069665090690796998780588822220273844732600110347243367727927297,280344034834248458015672606877285327159311943927846769884103031091418238804453853240869824964170104839,1119872371088902105278721140284222139060822748617327760605347804171072416736617875638063001985785847809,0,136761592495215670384499685774872720862726953276670320889825067301954706229199311027638983276371969,0,420123059851933460212289296797006917611032678154749221212014380830983933086925242718623755481210970118,239322336864235561171289687253709563415483839176616138417148024021808843878990281629764870639452160,839904278316681055596936227994851047378814783656436595261514553866748509013909680099097026924195610630,1120009166076565117462456361378167122591541129080500356493305748738943316413882471751536014836623249411,280378285742526809204318511425081392486218290826426289158864070273581687835163889225919466933038661636,33384986097408754850268579140120165172016870543777429212889318172792418885000524465155587702784,0,2379728788580218235246197132158559488267998298245605302047327752501632192148597315419334935076799512590,0,1679808656774041756342669797844744254783260089265591480904372350158855661937329336207806243603719708681,170887306574523842355854925985156064396725685168403127458764338226226017027951237870698602845700096,1400318924957177397933829129863992879397207192695249279150607837329785882282946077643907996766554816525,239230548025630002530596776630585853391630217209824736976140256114868260019149746932572897916497920,102585791767861173154069426649143668469717956362761907873857604311981541285990106832784787173814273,88928324534258838085302516487046457650468059370272096499478792971109202294480896,700159487509685034926593983175390445924288563798906276585851780874279459661243797572935113981997101056,0,560243826089635259772216944163672521775845928713952374111870135180063882413615665571953954171752853506,1399840463861128128921637835141919829208276588869598917588604520164516494212336961948532634409863479311],
   [1679945284851048450465200869458922800095782834574820318169480949870377887864333954601351950670992805893,279968134500912972087524697697581343909454656714434030492176660758600628863365676161607846647641931782,273414694487389399227899536521242297806827317246423152170853494238549931666475263918439376304996352,0,840211885487060862482964614846634422593043396238439162563553206065896123228130951367502695539050336262,0,2100068319649472958176589025059916926648763984913467280165995483973103352307217046849883422400939327502,279968142842569825349878784621729015222661863773844104498794890446385583112813485170857533808331223040,840006830731612951710027410167128480109685936395219149363425950117542168114917880870781833104127434759,700091169311559197119248589765477979257030074911334952819983395146922531717766205265225872468430835717,1120145844193358085689423154985009101588280387836941701396937953020007728167168583619205150604536094730,140325829351107325858791558727517058588300236534629971823164000390826359985737310737233642882024366085,0,700125303375447977275762660697272924694788443986443299855654572140816849363430680832354170875936784388,68384966060003458753102080189883939342096703702165822524934279080762449152181669367351577180897283,840177684663386558875099950695583040348570085349655874563786025899416716205423089470364668538310926343,560038712922176749264507456717818002698852216262419450366846888013944574309264124328208607575839633417,8349810466995058467614358876790041082153037304474940742630884160432698726078227632292464951296,280104871048042404472891334106049537447747263449043599627731833530146606646594739150901117956359479300,0,140154983767106653117203519058512408218669916100304948630201823966922704602284997695015795431026196480,0,1,1679876983324024049182615848512591973391653382827606432648199187480917164664514411096215116129236975621,840109433225040772992140474353557243077938796646118642173896958054981640340947455374035695344726077451,59285549689506102707162690148462026742227837555696300041108232549709547307012096,68351585149469122636647938671685336483061068477805492261188260360561700769907086713623284943945728,560004553833303484877040038853557785768913435297750269666719634972442592497519288803621740117250551809,0,1260061472236578362685616373227121954303339472575290631866568591729825990860204762857883495486659252231,560107164650052347318953726521873408225693721596837193088067882661893318952445513293380853103335571456],
   [170878962873672806591601736493564169168216361791899521368173728949318867917029560079124235601059843,125173824705152809183741663405450869997019077194434036449946447070145418460877588222278599966720,560072963822306459710098009080869196594060115574966319315428226288541243382027450403854660830482173960,158566962427000848483894623763278785161720240613988095614472972034733324401583783085596743827456,0,3066861803827561272451994770886495209502637838022213632,0,419986314954987097572074423416894656635746080742238567919739910358957952639261637933781705178027655173,9450841920030711597684258046167548980972557423580423966400511627859600559256939746295808,375992140513881447562477999308184753135797733793123879520459915342418529814276862988161080948162560,700193654968745591275071749754688817161918224673915782908909623195122811817686640365904332625327190021,1400216439308134670924565363533219424671392843688596326237824112666522599840262052136696413562966401036,1120043341858953180658238079926916072828317193300828765892752206507159965208282421101866088877351018501,0,1819792603019465921077921852961860977132606417979682644005847510318814641937275241412783141659686785024,0,980264291806099012278930637253264453214710055141822499382314497265059713325493472996784113188964700168,419986356683670066094761628437029278159365330254288329866770797420780534220191317830367160152537194498,1120145860897049112074835087912173924305762112935889157868585030242293430785032978529099056332159320073,2041512371307340724452381632702522660209246274306459965385287399814946412402294892087214080,1400182263505373264633163596327158293179971474263624597001078222370690870277661895639821520293251289099,50082571984715690517600943502714435861840649411748821839834063782512638523883058846665799630848,0,2660312045602487722140692474426404411278459606876247518314032148666157461585553835976413795250685947925,700022759308291003787091414326514894846493974496257415777729210211681022507712280993646196476319129606,205104827830240183494768915577671249817618699855994849932054476796235574760105466230830346195181571,2487951766977480286963996649363323622308650480456500298710554256189815505613686954786816,1400182246817973054409749656894925421338803755435392160129314038396514024128353249276913117266995871758,0,840177726379847810077332920524792455810310055430015376529654446549389097656116082177177373921436008451,16857450949524777441941817298653401019806130344019623936],
   [0,16695546862037447963065015097527155398684598000029366935424436304082206274972564439217494560768,140154967075632867536123025525385951704108078200019152709751566289879309021594819291434542928123396098,4074073167281794481290039337990142303610617051523440376584581699636298614449978890419974144,840006822381800992866231913512237819319682252422690726257961207564442487897095392130150047726346190853,68393313833434477625282997892705962827491912511584836589735910589046158497191704793159291356839937,0,34175792576723854323288467358014452880126598280732495798746694827550205224368691807673809792663554,66759780052410112505295205863953112749989666298919854855728640207903543035378611726371608616960,170937387106488884919474670853469259020167455480027372873488619307404165626865807773770063439486976,700022784343463650867978988581627528667384232148878541563705393088288882786031648101249152067133509635,2239915662869364335699484684272953729627576857180866688699597323235913883044759105371889263113842745356,0,1120145777437648125674605647414753012744242982424401634272904789046283017479459793739984933527494856713,1539824518590941744210230682847552119301695778999046638563032872492987009352442615444800920066684112896,2240052357693927375739967278017898629534961790632249190970804280204796855247741421354403447515981578251,840211943911293679046870825945529039858170444299309694133327978318242496558073864036189559071117942796,840006814038101137326947055813396388889193973402578071021688254775472311371094593155279966343138381830,0,8343703835218075594520310280615294473864992297454715909238145685253827038794221817452195516416,1120043266751400193580977450070841055863229434581274198162902851217246122168995608552930233080329801734,33378871509552473872999939786533200651874843349377960811978792019003939880617663298932104519680,560107064507328704881850018845032604438851526994620596548814535637865617536606281335629804656197124102,2100375960208916414715391335695718873943173876740416972667828718557108508087191933956402060176228655122,0,497323236409786642155382248146820840848744989110770011560988295731439196089151469387776,58416080693344472494785712019250649216273101924753156712565584495039366032336397457936709869568,1400250590061460200442665774346740458941743212315814385072938196066516821169339492134590317304309891084,280275708290385229548219322759054413880684464308378871148905706682681386093424473984343664431659491334,0,125181971853683173459465393972210186481033021570695393666039009286217118193534582674082492395520],
   [1400148062681698960782376327192073168780157120556507765522487737705482421529059189079583324158445010956,0,0,0,700296190702392363800971642671274633732360006017010165581711407815444016101913090763584590941276622858,2100239206949933885652388679028419728761591345471380942645352998663230040499836449603805844206719668237,0,0,0,1540063807559117661050251287770203868662836067227977791195756787141596424425339092586456653273048834056,560038721278096832097561933043873701270062409383512909854028512944798539044497595087666306312113782789,0,0,0,560141298705794973469655557714778125976497902414961947497398397744527999901258250120603606593268903941,420191453171877504931194047073798514734838630003001258623488386338805711302474377051086270436571365381,0,280139030159334501942257907234757598196668389381686968043296596935447682964752252030204082226655662082,1260095748182059930758135900984046949680975946072784840020740452359061871563024491196941276059592069126,0,0,280173230983008307984319400195276447938161441255156328255839200294383701602708568733681017787030458373,560038721282177370223698022020793884732086012394026721940070791705426317359606822836210879968684556289,0,1260095789865936068495075513816766372715119429945491149041443035105988306664194971707173508016110592009,6114093447018299229006659875241181107100680231565666767314938158374156680319387326518132736,1120145827491698624481615153980915193841893462828848095553277774674882212470212464473903817524426850311,1680252908686419579743659949785644793229575167250110121636572539645354971685858211640540414345652248590,0,0,0],
   [839904311693515030271391036745756901764392564382879946732996095227861895015288502128901610715905802240,140223327008558751981033894755989624398328303516957844171591434100704530043362914982623606633849176072,0,700330424896791027216955753792069143095349749513077342215193439265974091350901317253565056623539417096,280241499112823402810226847851212084816590092668448449574418730934953399881467177474171045261332193288,699920265315549416613160745618335027780021965464377742604332377163214422348661839472449243997899091968,980161822848524601023440235381788214012063736536595277863667135800427079882886747734060983842150309896,419952139158338289600937233370692231798593959740213283729521617609845404969080947781053446059011866627,0,419952189226648038421124977164870049577666848952089678529655894393748072432504080202506237701487869956,34209179596375976698412866441831925053259151482486818248566771872187881206955283992548189197565952,140359988450172234116251668242182870124676668532221194387164998927728886536837819361383502109948776454,280104879397854363073586477668784666024408365189714917483853730771722781002101277554362221368180752390,1259856434162416073915413492309422834489836083632107146503475634558625690949431716928856082991758217216,0,0,560175516237236864096046839112169650806569729689024388016955024937549115159424814277045528090088861701,140120749560486270681018805883901665477030049649552808956548765206425642082690596827509461578336452612,139984046386113260604611950896674596196511087010820120647987248915624055495603905610919554596384800768,2099760737510188243577824540304341205528210903142762144716444272305383456375518668581301759457108238336,68351585149469122636640694597425878317580892070425852436625616990495110373756673207164871985070082,0,170887308611062495453931232680128917813215101759217231091876599765586100431612001168182324865531909,279968117803325096216262912701835418149100972775867569790452935313413157783198275362446631140006580224,420157302404287252415563690396295718081281701894393859413333544691591882966306826538458460672848064521,102527377724203683954961041896138501500929817073119332957468886211857053975618427842106308796874752,280138980080840071170718222284294611904617690394225829625091420095493334500586001647689521904870240265,839904295014270425380576185240595974641774337823924610497010730363422787110377423319394656311578742784,1120316731501967157920448750883100210282796182552073363710604292659320666136657674043157677452845666317,0,2099760779255172972531288910914285383957219678995893269583208526324991574835959119844566154417128124416],
   [102527377725695775229260716865400527015026996567620344496297118689575578186956750511032825517441024,839938537558471595948043873713390786948269771771160357501520154376009502712251254915953450889255071748,2379763056161633069764349855920511963527852160849525976513509628782288160122992456054936909009580503053,0,979888399810345313135530465255493327118315964334294859780777528793410491252803777513693458460640813065,995132199364378571767922636166237864284864339331688454775242092766960111207763811500032,2100205022825884992915429191008820933625737155188012880214496015191572014204224671896835952052132691981,560072930441394930484526917202396624873764705361215488191712777056199752956518404313372772911288446982,1959981704161032562161272425234244729564171353791829639852001589610460699707455654642607948793571778565,0,0,699988658627346312073318978402443941735650416006237394775498617163956429890428962180730360437504225290,839904353422194518624263575191357072304609792849834897892587947749041014332522859460927233877723860998,68435028254665035426602295580315363273044526050296327887208521035999333708153480855904635941027840,136703170300431186494871414167240253485207583593835888714136317194263111659932702337766478940471301,559936243962569280133025216817778139767452809144338874912879101578080118371904179552955555345629974533,0,979888408168302928903638627946223943082910989631369492451333695236003594539506417151167504641408659459,205104833942341666130830366431387261685104231062217586790264942001295598317702291897799829597724672,512636908994362972752192899826182839415038968313037575730032851358549003383633348555698275398713344,139984046392223871696224064609163801056667741200621454797551143279569125050934640375051559189507735553,419986340000347410058183861393784180037451649083101112723601678031247480421046354786342729387008339968,0,239230548027619052879795554135218416536356505512269312639570068945867380195458206881542811676573696,559970361337026285009671509561899476145495622912175636031876786375428842316608767165559497709697654788,560107097888233270003603963212034443589998104844143354400506406662229866416808815347921694143671189510,136703170298938245362209713729110173497014909145535732510483589727073723807583169749062278868656128,273439715402772603312747000236192303643164282454339608421794878946139598086579040364977218142658560,1119974915156063556012401459987141122836228871636212023917634718917594248450887799036814760656179859462,0,512636888623505035956854142691469418745458514791787463159480017458588142656019988111930568050999296],
   [279968092784447742177746501622968814559206907209311165195373074308218960122797565350088782076482420737,2619193666403134789347024963903105251897611120541696,140052431356244848549875021364421337878381325395070833105374289358357105384489673749189284595576602626,1457209233743931761017371697030308611293966394997977891606732540579180743075106390016,0,0,280309992573461515659876938553951188974862164119874342388501642808737660639524890696848494451824300038,239230550061172552124505370269428152704123121289306998078184675127073919566337934305802943499079688,50080529478183340430909737250281748149973820800166450470399155508269281111710381895262257807360,444285303472047106338268531973672455612268970946582085050462704065279524498453495543389334783655936,1400182221797065131175627725809921688260353462304780186058628340834555146231527570143814519079559020551,0,1120111685086143043626713975320119198985447339265313860811542037459914065849544332415412632579978862602,699920231930563815799200712677638837123638801222944224139643045287780977141663714127048947109678030850,2239744892396989725762697788203725239567669077796337596568288205317342733599999599318472912538957824000,1400011409585823864439999342554947804587325425876714771452260832283456492547899211458914460990307336200,980264291804060981777629087395139757968405274108535147423226152753831018002437766934133281214800367624,0,560175416092476681427871265255839269518279847710697451552061357572252765830450823004095296649471983623,75109594498719829870757424644090524989792078767237687319224007025787251083946587069286889553920,1540132142448722258399927600761610865895818645463159831097060621995625214694764430752516487767916576775,728500834584648401910735090064491898921714180333336046401121852887157175453864689664,170878964913692722463153835857801356969920125695858419233700016719710062470918027852280905324298244,0,980093379458241231963762124999707746728798088410771698757067080206600203463907423724805672462503149571,700056976829547216358270772213608969284666959057775483739331596440879129254767926821845652161630846982,8345736395042419138216666738675239075857488149065567965700925516034128896324418823506716786688,2100102545522576174453404277452213925574981636569140175504864615732858337448757218339975663619294670866,1260061547342095805391912379011308310459524963192837234760452570390422206853397565576488446031254548490,0,1684996666696918355288689328808874533620598037437408156063052595200]]

def perm : List P := [8,19,23,7,11,18,16,13,20,15,24,17,22,12,1,9,10,14,4,21,3,0,6,5]
def modulus : ℕ := 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638655
def topMask : ℕ := 537670005213789658399606363733822579527399850940549420949471376266531370218545889071359660802373787324160
def base : ℕ := 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656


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
def verify (m : ℕ) := troute (data.drop 8) (data.take 8) m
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


theorem low_bit (a b k : ℕ) (ha : a < base) (hk : k < 348) :
    (a + base*b).testBit k = a.testBit k := by
  have hm : (a + base*b) % 2^348 = a := by
    change (a + base*b) % base = a
    unfold base at *
    omega
  have h := Nat.testBit_mod_two_pow (a + base*b) 348 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < base) (hk : 348 ≤ k) :
    (a + base*b).testBit k = b.testBit (k-348) := by
  have hm : (a + base*b) >>> 348 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + base*b) / base = b
    unfold base at *
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-348)) hm
  simpa [Nat.testBit_shiftRight, show 348+(k-348)=k by omega,
    show k-348+348=k by omega] using h

theorem and_digit (a x y : ℕ) (c : Prop) [Decidable c] (ha : a < base) :
    (a + base*x) &&& ((if c then modulus else 0) + base*y) =
    (if c then a else 0) + base*(x &&& y) := by
  have hc : (if c then modulus else 0 : ℕ) < base := by split <;> decide +kernel
  have hd : (if c then a else 0) < base := by split <;> first | assumption | decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 348
  · rw [low_bit _ _ _ ha hk, low_bit _ _ _ hc hk, low_bit _ _ _ hd hk]
    have hall : ∀ i : Fin 348, (modulus : ℕ).testBit i.val = true := by decide +kernel
    have h : (modulus : ℕ).testBit k = true := hall ⟨k,hk⟩
    by_cases h' : c <;> simp [h', h]
  · have hl : 348 ≤ k := by omega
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


abbrev Slot := Fin 29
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


def initialAmount : ℕ := 0x4504004a04204404703c04404704104904004604504504b04e03e04403d04504204404a04b04604b04203c05905806a06905305705a06305d05e05904e07006705d05905006205e05005905b05c06706106105d06204b05005905a05505004904e04f04104705505d05405f04d05205205104405505204d04b04504f05804d04906206305c06005804903f02b04304504603903307305e06104306806904b04204404b04507306306906806805c04004304004004004905004d04c04b04a04c03f04404204504205004604a04204e03c04304404203b04504002f03802b02e02d04103103702b02703003503403003004002e03102903203102f02603202e02e03902d03605604704404006605e05e06506706405505503f04305405d04004306706405505f05f04103c03f05906005004b05604604805204d04b04c04d04b05205004804704805304504804705505004904c04803f04304704405404104c03d03e05204c04704905104704a04604704d05304a04004e05804905b05c05704305004604704103e05505705105505e06205506106005e04f05205605405505d05705906a05505d05d06005705605805b05804d05d05105005004304705304804404c05305a04704c06004e04e04d03705204104003f04a05004c05305805c04104304c05406106106505806a06e06706405905c05804a05105906505b06905c06905606705e03803604204f05104b05804804605104504a04404704b04704d04503b05004e04c04b04304604304c05005004c05105904f04105104e04b04004704904604605504104e04e05805405904c04404204b04504905204704e04704904704105a04b04a05105306105504d05705f06c05205005b06004704605406304905605c04e04a04805304e05005f05706b06f06306106106206406804805506905705806206907405804f05d05606207206706d06106105506005906205d05805b05306005505404f04c05d05c05405d05d05904e05d05505205104205c05b05605606404005404a03f04703e03f03c03f03a04304204204f03f04704a04a04a04804604b04704504404703c03b04704703d05005704802e04a04404804404a05004704e02f02904904904c04604403e04704604304f05404d04105b05304b04e04b05205105a05805b05705304404903c04404c04704805905105004d04805105005704c05c05605904b05405105505104f05105d05105105804805704804805206605406706106204d04c04904f05904c05806004e04f05205005c05204e04e04d05305a04e04f04c04d05405304e04e05904f05905105005605506303d03503b03f05804104204904c04c04204204404003f04803d04304c04204c04c05503e04903f04504703604505204404603f05704c04a05205305905d03903505705204504704806104a04104204903e03f04004505805d05d05806104905b05204d04005204a05305605905305405504a04f05705105705105605805c05206c05c04d05404f04d05405105b04b05205105504e05105504a05705305304f04604d04e05005204d04c04204904d05105205105504c04a06104e04c04b05106105205f05305305704d04f05405405205105004b05105405605604004a04b05304704904e04704804404d04803a04c05104705605505304604804d05004b05605304304704204f03704504204b04b04504e04104803503a03c03c04404404204304504a04304c04804303a03e04304904904e04905104b04a04b03f04504504004604a05204d04a04e05305303b04b03b04503c05304b04f05804b05105105304f05205305405104605905005b05405105305a05104604905404505b049053049054049054055055
def initialMask : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem start_ok : val (univ.erase 2) univ = initialAmount ∧
    mask univ = initialMask ∧ Tiny.code (univ : Finset L) = 2147483647 ∧ flags ∅ = 0 := by
  decide +kernel

def part (m : ℕ) := troute (data.drop 8) (data.take 8) m initialAmount initialMask 2147483647 0
def slice0 : List ℕ := [0,19,255]
theorem slice0_ok : slice0.all part = true := by decide +kernel

def slice1 : List ℕ := [8,72,121,239]
theorem slice1_ok : slice1.all part = true := by decide +kernel

def slice2 : List ℕ := [16,160,56,247]
theorem slice2_ok : slice2.all part = true := by decide +kernel

def slice3 : List ℕ := [32,18,148,237]
theorem slice3_ok : slice3.all part = true := by decide +kernel

def slice4 : List ℕ := [2,33,145]
theorem slice4_ok : slice4.all part = true := by decide +kernel

def slice5 : List ℕ := [64,9,35]
theorem slice5_ok : slice5.all part = true := by decide +kernel

def slice6 : List ℕ := [128,80,74,254]
theorem slice6_ok : slice6.all part = true := by decide +kernel

def slice7 : List ℕ := [1,4,235]
theorem slice7_ok : slice7.all part = true := by decide +kernel

def slice8 : List ℕ := [24,10,36,67,238]
theorem slice8_ok : slice8.all part = true := by decide +kernel

def slice9 : List ℕ := [129,136,12,14]
theorem slice9_ok : slice9.all part = true := by decide +kernel

def slice10 : List ℕ := [17,192,40,44]
theorem slice10_ok : slice10.all part = true := by decide +kernel

def slice11 : List ℕ := [132,5,66,137,183]
theorem slice11_ok : slice11.all part = true := by decide +kernel

def slice12 : List ℕ := [3,48,144,224,117]
theorem slice12_ok : slice12.all part = true := by decide +kernel

def slice13 : List ℕ := [34,6,130,140,113]
theorem slice13_ok : slice13.all part = true := by decide +kernel

def slice14 : List ℕ := [96,20,68,65,31]
theorem slice14_ok : slice14.all part = true := by decide +kernel

def slice15 : List ℕ := [88,196,41,168,13,49,232,191]
theorem slice15_ok : slice15.all part = true := by decide +kernel

def slice16 : List ℕ := [131,162,7,200,38,134,69]
theorem slice16_ok : slice16.all part = true := by decide +kernel

def slice17 : List ℕ := [82,21,26,100,176,104,25,217]
theorem slice17_ok : slice17.all part = true := by decide +kernel

def slice18 : List ℕ := [22,11,50,193,97,146,52,164,245]
theorem slice18_ok : slice18.all part = true := by decide +kernel

def slice19 : List ℕ := [194,73,208,42,28,112,70,81,85]
theorem slice19_ok : slice19.all part = true := by decide +kernel

def slice20 : List ℕ := [161,84,37,152,15,133,76,29,138,90,141]
theorem slice20_ok : slice20.all part = true := by decide +kernel

def slice21 : List ℕ := [43,201,98,46,54,71,195,178,57,116,198,105,156,75]
theorem slice21_ok : slice21.all part = true := by decide +kernel

def slice22 : List ℕ := [153,240,150,212,30,60,86,209,204,228,172,214,163,142,169,135,23,62,127]
theorem slice22_ok : slice22.all part = true := by decide +kernel

def slice23 : List ℕ := [108,216,166,147,39,177,184,210,139,226,51,45,89,170,120,225,102,149,101,58,77,99,94]
theorem slice23_ok : slice23.all part = true := by decide +kernel

def slice24 : List ℕ := [106,78,197,47,53,202,248,180,27,157,61,79,203,107,199,87,233,83,249,114,213,92,244,182,158,188,154,220,124,118,93,143,91,211,59,242,218,185,55]
theorem slice24_ok : slice24.all part = true := by decide +kernel

def slice25 : List ℕ := [236,186,171,122,227,103,165,174,109,63,179,125,205,215,221,230,222,241,110,219,206,95,190,246,151,126,234,123,173,252,155,250,167,115,229,207,189,111,159,223,253,119,181,187,175,243,251,231]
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

theorem groups_full : ∀ i : Fin 256, i.val ∈ groups := by decide +kernel

theorem finish (h : ∀ m < 256, part m = true) : fullTest = true := by
  have hn : (data.take 8).length = 8 := by decide +kernel
  have hh : ∀ m < 2 ^ (data.take 8).length,
      troute (data.drop 8) (data.take 8) m initialAmount initialMask 2147483647 0 = true := by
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

/- Fourteen remaining supports have direct rational witnesses.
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
def labels : List Label := [.inl 0, .inl 1, .inr (61,59,43), .inr (61,59,43), .inr (63,62,49), .inl 2, .inr (58,46,60), .inr (46,39,40), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (50,42,40), .inl 8, .inl 9, .inr (50,40,42), .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (62,60,52), .inl 15, .inl 16, .inl 17, .inl 18, .inr (61,43,59), .inr (63,49,62), .inr (61,43,59), .inl 19, .inr (63,50,49), .inl 20, .inl 21, .inl 22, .inr (65,48,50), .inl 23, .inl 24, .inl 25, .inl 26, .inl 27, .inl 28, .inr (57,58,47)]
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
      ¬ (13 ∈ X ∨ 13 ∈ Y) → good (X,Y) → ∃ s : Slot, sample s = (X,Y)) :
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
      (0 ∈ x ∨ 0 ∈ y) → ¬ (13 ∈ x ∨ 13 ∈ y) →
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
      (hclass Y X hyy hxx h₀.symm (fun hu => h₁ hu.symm) hg)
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
      (0 ∈ x ∨ 0 ∈ y) → ¬ (13 ∈ x ∨ 13 ∈ y) →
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
theorem OG.S603f4ccdf64bf8943d4d0f3585c84e45 : let T : Fin 25 → Fin 30 → ℚ := fun p j =>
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
  (0 ∈ x ∨ 0 ∈ y) → ¬ (13 ∈ x ∨ 13 ∈ y) →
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
