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
A pair of rank estimates for covers of the order-five plane with
arbitrary multiplicities. In each direction we project away the
indicators of rectangles and bound the contribution of the largest
repeat in each fibre. Counting the pairs of rectangles needed to
produce those repeats strengthens the area lower bound.

Project away the column supports of the rectangles as well as the
five differences of parallel classes. This leaves trace at least 11.
Reflecting the centered error vectors across the projector controls
their correlation with the incidence vectors. The largest entry of a
row is used separately in the quadratic estimate.
-/
namespace RowPeaks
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


abbrev V := J → ℚ
abbrev MapV := V → V
def dot (x y : V) : ℚ := ∑ i, x i * y i
def basis (p : J) : V := fun i => if i = p then 1 else 0
def tr (F : MapV) : ℚ := ∑ p, F (basis p) p

theorem swap (x y : V) : dot x y = dot y x := by
  simp [dot,mul_comm]

theorem basis_left (p : J) (x : V) : dot (basis p) x = x p := by
  have he : univ.filter (fun i : J => i = p) = {p} := by ext; simp
  simp only [dot,basis,ite_mul,one_mul,zero_mul,← sum_filter,he,sum_singleton]

theorem basis_right (x : V) (p : J) : dot x (basis p) = x p :=
  (swap x _).trans (basis_left p x)

theorem zero_right (x : V) : dot x 0 = 0 := by simp [dot]

theorem nonneg (x : V) : 0 ≤ dot x x :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)


theorem nilvec (x : V) (h : dot x x = 0) : x = 0 := by
  funext i
  have hh : x i * x i ≤ dot x x :=
    single_le_sum (f:=fun a => x a * x a) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  change x i = 0
  by_contra hn
  nlinarith only [h,hh,sq_pos_of_ne_zero hn]

def sub (x : V) (a : ℚ) (y : V) : V := fun i => x i - a * y i

theorem sub_left (x : V) (a : ℚ) (y z : V) :
    dot (sub x a y) z = dot x z - a * dot y z := by
  simp only [dot, sub, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

theorem sub_right (x y : V) (a : ℚ) (z : V) :
    dot x (sub y a z) = dot x y - a * dot x z := by
  rw [swap, sub_left, swap y, swap z]

theorem cs (x y : V) : (dot x y)^2 ≤ dot x x * dot y y := by
  have hh := nonneg (sub x (dot x y / dot y y) y)
  rw [sub_left, sub_right, sub_right, swap y x] at hh
  by_cases hn : dot y y = 0
  · have hy := nilvec y hn
    rw [hn, mul_zero, hy, zero_right]
    norm_num
  have hp := lt_of_le_of_ne (nonneg y) (Ne.symm hn)
  have he : (dot x y / dot y y) * dot y y = dot x y := div_mul_cancel₀ _ hn
  rw [he, sub_self, mul_zero,sub_zero] at hh
  rw [div_mul_eq_mul_div] at hh
  exact (show (dot x y)^2 ≤ _ by
    rw [pow_two]
    exact (div_le_iff₀ hp).mp (sub_nonneg.mp hh))

def Good (F : MapV) : Prop :=
  (∀ x y, dot (F x) y = dot x (F y)) ∧ (∀ x y, dot (F x) (F y) = dot (F x) y)

theorem read (F : MapV) (hf : Good F) (x : V) (p : J) :
    F x p = dot (F (basis p)) x := by rw [hf.1,basis_left]

theorem id_good : Good (fun x => x) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩


/- Remove a single direction from an orthogonal projector. -/
def cut (F : MapV) (v : V) : MapV :=
  fun x => sub (F x) (dot v x / dot v v) v

theorem cut_good (F : MapV) (hf : Good F) (u : V) (hn : dot (F u) (F u) ≠ 0) :
    Good (cut F (F u)) := by
  let v := F u
  have he (x : V) : dot v (F x) = dot v x := hf.2 u x
  have he' (x : V) : dot (F x) v = dot v x := (swap _ _).trans (he x)
  change Good (cut F v)
  constructor
  · intro x y
    simp only [cut]
    rw [sub_left,sub_right,hf.1,swap x v]
    ring
  · intro x y
    have hc : dot v (cut F v y) = 0 := by
      rw [cut,sub_right,he,div_mul_cancel₀ _ (show dot v v ≠ 0 from hn),sub_self]
    change dot (sub (F x) (dot v x / dot v v) v) (cut F v y) =
      dot (sub (F x) (dot v x / dot v v) v) y
    rw [sub_left,hc,mul_zero,sub_zero,cut,sub_right,hf.2 x y,he' x,sub_left]
    ring

theorem cut_trace (F : MapV) (v : V) (hn : dot v v ≠ 0) :
    tr (cut F v) = tr F - 1 := by
  unfold tr
  simp only [cut,sub,basis_right,sum_sub_distrib,div_eq_mul_inv]
  simp only [show ∀ x : ℚ, x*(dot v v)⁻¹*x = (x*x)*(dot v v)⁻¹ by intro x; ring,← sum_mul]
  rw [show (∑ p, v p * v p) = dot v v from rfl, mul_inv_cancel₀ hn]


theorem projected (L : List V) :
    ∃ F : MapV, Good F ∧ (∀ x ∈ L, F x = 0) ∧ 30 ≤ tr F + (L.length : ℚ) := by
  induction L with
  | nil =>
    refine ⟨fun x => x, id_good, by simp, ?_⟩
    simp [tr,basis,J]
  | cons u L ih =>
    obtain ⟨F,hF,hL,htr⟩ := ih
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hn : dot (F u) (F u) = 0
    · refine ⟨F,hF,?_,by linarith⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact nilvec _ hn
      · exact hL _ hx
    refine ⟨cut F (F u),cut_good _ hF _ hn,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        have he := hF.2 u u
        funext i
        simp only [cut,sub,← he,div_self hn,one_mul,sub_self,Pi.zero_apply]
      · have he : dot (F u) x = 0 := by rw [hF.1,hL x hx,zero_right]
        funext i
        simp [cut,sub,he,hL x hx]
    · rw [cut_trace _ _ hn]
      linarith


def fee (F : MapV) (y x : V) : ℚ := -dot y (F x)

theorem reflection (F : MapV) (hf : Good F) (y x : V) :
    (2 * fee F y x + dot y x)^2 ≤ dot y y * dot x x := by
  have he : dot (sub x 2 (F x)) (sub x 2 (F x)) = dot x x := by
    rw [sub_left,sub_right,sub_right,hf.2 x x,swap x (F x)]
    ring
  have h := cs y (sub x 2 (F x))
  rw [he,sub_right] at h
  rw [show 2 * fee F y x + dot y x = dot y x - 2*dot y (F x) by unfold fee; ring]
  exact h



abbrev D := Fin 6
def dir (j : J) : D := ⟨j.val/5,by omega⟩
def total (x : V) := ∑ j, x j
def part (x : V) (a : D) := ∑ j, if dir j = a then x j else 0
def ones : V := fun _ => 1
def band (a : D) : V := fun j => if dir j = a then 1 else 0
def level (x : V) := ∃ c : ℚ, ∀ a : D, part x a = c
def Flat (F : MapV) := ∀ y, level (F y)

theorem part_sum (x : V) : (∑ a, part x a) = total x := by
  unfold part total
  rw [sum_comm]
  simp

theorem part_weight (x : V) (f : D → ℚ) :
    (∑ j, x j * f (dir j)) = ∑ a, part x a * f a := by
  unfold part
  simp only [sum_mul,ite_mul,zero_mul]
  symm
  rw [sum_comm]
  simp

theorem part_of_level (x : V) (h : level x) (a : D) : part x a = total x / 6 := by
  obtain ⟨c,hc⟩ := h
  have hh := part_sum x
  simp only [hc,sum_const,card_univ,D,Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  rw [hc,← hh]
  ring

theorem band_dot (x : V) (a : D) : dot x (band a) = part x a := by
  simp [dot,band,part,mul_ite]

def contrasts := (List.finRange 5).map (fun i => sub (band i.castSucc) 1 (band 5))

theorem flat_of (F : MapV) (hf : Good F) (hk : ∀ x ∈ contrasts, F x = 0) : Flat F := by
  intro y
  refine ⟨part (F y) 5,?_⟩
  intro a
  by_cases h : a = 5
  · rw [h]
  have ha : a.val < 5 := by
    have ht : a.val < 6 := a.isLt
    have hn : a.val ≠ 5 := fun h' => h (Fin.ext h')
    omega
  have he : sub (band a) 1 (band 5) ∈ contrasts := by
    have hh : ∀ i : Fin 5, i ∈ List.finRange 5 := by decide +kernel
    exact List.mem_map.mpr ⟨⟨a.val,ha⟩,hh _,rfl⟩
  have hh : dot (F y) (sub (band a) 1 (band 5)) = 0 := by
    rw [hf.1,hk _ he,zero_right]
  rw [sub_right,one_mul,band_dot,band_dot] at hh
  exact sub_eq_zero.mp hh

theorem choose_flat (L : List V) (hn : L.length ≤ 14) :
    ∃ F, Good F ∧ Flat F ∧ (∀ x ∈ L, F x = 0) ∧ 11 ≤ tr F := by
  obtain ⟨F,hf,hL,ht⟩ := projected (contrasts ++ L)
  have he : contrasts.length = 5 := by simp [contrasts]
  rw [List.length_append,he,Nat.cast_add] at ht
  have hq : (L.length : ℚ) ≤ 14 := by exact_mod_cast hn
  refine ⟨F,hf,flat_of F hf (fun x hx => hL x (List.mem_append.mpr (.inl hx))),
    fun x hx => hL x (List.mem_append.mpr (.inr hx)),?_⟩
  norm_num at ht
  linarith only [ht,hq]

def offset (x : V) (a : D) := part x a / 5 - total x / 30
def centre (x : V) : V := fun j => x j - offset x (dir j)

theorem shifted (x y : V) : dot (centre x) y = dot x y - ∑ a, part y a * offset x a := by
  rw [swap,swap x,dot,dot]
  simp only [centre,mul_sub,sum_sub_distrib]
  rw [part_weight y (offset x)]

theorem clean (x y : V) (hy : level y) : dot (centre x) y = dot x y := by
  obtain ⟨c,hc⟩ := hy
  rw [shifted]
  have he : (∑ a, offset x a) = 0 := by
    unfold offset
    rw [sum_sub_distrib,sum_const,card_univ]
    simp only [div_eq_mul_inv,← sum_mul,part_sum,D,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [hc,← mul_sum,he,mul_zero,sub_zero]

theorem band_size : ∀ a : D, (univ.filter fun j => dir j = a).card = 5 := by
  decide +kernel

theorem centre_level (x : V) : level (centre x) := by
  refine ⟨total x/6,?_⟩
  intro a
  have he : part (centre x) a = part x a - 5 * offset x a := by
    unfold part
    rw [← sum_filter,← sum_filter]
    calc
      _ = ∑ j ∈ univ.filter (fun j => dir j = a), (x j - offset x a) := by
        apply sum_congr rfl
        intro j hj
        rw [centre,(mem_filter.mp hj).2]
      _ = _ := by rw [sum_sub_distrib,sum_const,band_size]; norm_num
  rw [he,offset]
  ring

theorem centre_norm (x : V) :
    dot (centre x) (centre x) =
      dot x x - (∑ a, (part x a)^2)/5 + (total x)^2/30 := by
  rw [clean _ _ (centre_level x),swap x,shifted]
  have he (a : D) : part x a * offset x a =
      (part x a)^2/5 - part x a * total x / 30 := by unfold offset; ring
  simp only [he,sum_sub_distrib,div_eq_mul_inv,← sum_mul,part_sum]
  ring

theorem sum_squares {α : Type} (s : Finset α) (x : α → ℚ) (hx : ∀ a, 0 ≤ x a) :
    (∑ a ∈ s, (x a)^2) ≤ (∑ a ∈ s, x a)^2 := by
  rw [pow_two, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=x) (fun j _ => hx j) hi) (hx i)

theorem centre_bound (x : V) (hx : ∀ j, 0 ≤ x j) :
    dot (centre x) (centre x) ≤ 4/5 * dot x x + (total x)^2/30 := by
  have hh : dot x x ≤ ∑ a, (part x a)^2 := by
    let y : V := fun j => x j * x j
    change total y ≤ _
    rw [← part_sum]
    apply sum_le_sum
    intro a _
    unfold part
    rw [← sum_filter,← sum_filter]
    simpa only [y,pow_two] using sum_squares (univ.filter fun j => dir j = a) x hx
  rw [centre_norm]
  linarith only [hh]


def iz (p : P) (j : J) : ℤ := if free p j then 3 else -7
def z (p : P) : V := fun j => (iz p j : ℚ)
def visible (p : P) : V := fun j => if free p j then 1 else 0

theorem iz_level : ∀ p : P, ∀ a : D, (∑ j, if dir j = a then iz p j else 0) = 5 :=
  by decide +kernel

theorem iz_norm : ∀ p : P, (∑ j, iz p j * iz p j) = 510 := by decide +kernel

theorem iz_gram : ∀ j k : J, (∑ p, if free p j then iz p k else 0) =
    (if j = k then 50 else 0) - (if dir k = dir j then 10 else 0) + 20 := by
  decide +kernel

theorem z_level (p : P) : level (z p) := by
  refine ⟨5,?_⟩
  intro a
  simpa [part,z] using congrArg (fun n : ℤ => (n : ℚ)) (iz_level p a)

theorem z_norm (p : P) : dot (z p) (z p) = 510 := by
  simpa [dot,z] using congrArg (fun n : ℤ => (n : ℚ)) (iz_norm p)

theorem gram (j k : J) : (∑ p, visible p j * z p k) =
    (if j = k then 50 else 0) - (if dir k = dir j then 10 else 0) + 20 := by
  simpa [visible,z,ite_mul] using congrArg (fun n : ℤ => (n : ℚ)) (iz_gram j k)

theorem covariance (j : J) (y : V) :
    (∑ p, visible p j * dot y (z p)) =
      50 * y j - 10 * part y (dir j) + 20 * total y := by
  calc
    _ = ∑ k, y k * (∑ p, visible p j * z p k) := by
      simp only [dot,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by
      have he (k : J) : (if dir k = dir j then y k * 10 else 0) =
          (if dir k = dir j then y k else 0) * 10 := by simp [ite_mul]
      simp only [gram,mul_add,mul_sub,mul_ite,mul_zero,he,
        sum_add_distrib,sum_sub_distrib,← sum_mul]
      simp [part,total]
      ring

theorem column_pay (F : MapV) (hf : Good F) (hu : Flat F) (j : J) :
    (∑ p, visible p j * F (z p) j) =
    50 * F (basis j) j + 55/3 * F ones j := by
  have he (p : P) := read F hf (z p) j
  have ht : total (F (basis j)) = F ones j := by
    rw [read F hf ones]
    simp [total,dot,ones]
  simp only [he]
  rw [covariance,part_of_level _ (hu _),ht]
  ring

theorem revenue (F : MapV) (hf : Good F) (hu : Flat F) (ht : 11 ≤ tr F) :
    550 ≤ ∑ p, dot (visible p) (F (z p)) := by
  have hh : 0 ≤ ∑ j, F ones j := by
    have h := nonneg (F ones)
    rw [hf.2,swap] at h
    simpa [dot,ones] using h
  simp only [dot]
  rw [sum_comm]
  simp only [column_pay F hf hu,sum_add_distrib,← mul_sum]
  unfold tr at ht
  linarith only [ht,hh]


/-- The bend at s = 2t uses the contribution of the maximum entry
    on its own. For s above 2t the crude bound by s*t suffices. -/
theorem price (s t q f : ℚ) (ht : 0 ≤ t) (hs : t ≤ s)
    (h₁ : q ≤ t*s) (h₂ : q ≤ t^2 + (s-t)^2)
    (h : (2*f+3*s)^2 ≤ (4/5*q + s^2/30)*510) :
    100*f ≤ 306*s + 575*t := by
  have hh : (50*(2*f+3*s))^2 ≤ (456*s + 575*t)^2 := by
    rcases le_total s (2*t) with hu|hu
    · have h₃ := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
      have h₄ := mul_nonneg ht (sub_nonneg.mpr hu)
      have h₅ := mul_nonneg ht (sub_nonneg.mpr hs)
      nlinarith only [h,h₂,h₃,h₄,h₅]
    · have h₃ := mul_nonneg ht (sub_nonneg.mpr hu)
      nlinarith only [h,h₁,h₃,sq_nonneg t,sq_nonneg (s-2*t)]
  by_contra hn
  have ha : 0 < 50*(2*f+3*s) - (456*s+575*t) := by linarith only [hn]
  have hb : 0 < 50*(2*f+3*s) + (456*s+575*t) := by linarith only [ht,hs,hn]
  nlinarith only [hh,mul_pos ha hb]

theorem max_bounds (x : V) (hx : ∀ j, 0 ≤ x j)
    (j : J) (hj : ∀ k, x k ≤ x j) :
    x j ≤ total x ∧ dot x x ≤ x j * total x ∧
    dot x x ≤ (x j)^2 + (total x - x j)^2 := by
  have hm : x j ≤ total x := single_le_sum (f:=x) (fun k _ => hx k) (mem_univ j)
  refine ⟨hm,?_,?_⟩
  · rw [dot,total,mul_sum]
    exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hj k) (hx k))
  · have hh := sum_squares (univ.erase j) x hx
    have hu := sum_erase_add _ x (mem_univ j)
    have he : (∑ k ∈ univ.erase j, x k) = total x - x j := eq_sub_of_add_eq hu
    rw [he] at hh
    unfold dot
    rw [← sum_erase_add _ _ (mem_univ j)]
    simp only [pow_two] at hh ⊢
    linarith only [hh]

theorem row_fee (F : MapV) (hf : Good F) (hu : Flat F) (p : P)
    (x : V) (hx : ∀ j, 0 ≤ x j) (h0 : ∀ j, ¬free p j → x j = 0)
    (j : J) (hj : ∀ k, x k ≤ x j) :
    100 * fee F x (z p) ≤ 306 * total x + 575 * x j := by
  have he : dot x (z p) = 3 * total x := by
    rw [dot,total,mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases h : free p k
    · simp [z,iz,h,mul_comm]
    · rw [h0 k h,zero_mul,mul_zero]
  have hc : fee F (centre x) (z p) = fee F x (z p) := by
    unfold fee
    rw [clean _ _ (hu _)]
  have hs := reflection F hf (centre x) (z p)
  rw [hc,clean _ _ (z_level p),he,z_norm] at hs
  obtain ⟨hm,h₁,h₂⟩ := max_bounds x hx j hj
  apply price _ _ _ _ (hx j) hm h₁ h₂
  exact hs.trans (mul_le_mul_of_nonneg_right (centre_bound x hx) (by norm_num))


abbrev Box := Row × Col
def tag (S : Box) : V := fun j => if j ∈ S.2 then 1 else 0
def area (S : Box) := S.1.card * S.2.card
def visits (L : List Box) (p : P) (j : J) :=
  L.countP fun S => decide (p ∈ S.1 ∧ j ∈ S.2)
def repeatAt (L : List Box) (p : P) (j : J) := visits L p j - 1
def repeats (L : List Box) (p : P) := ∑ j, repeatAt L p j
def peak (L : List Box) (p : P) := univ.sup (repeatAt L p)
def paid (L : List Box) := (L.map area).sum

def Safe (L : List Box) := ∀ S ∈ L, ∀ p ∈ S.1, ∀ j ∈ S.2, free p j
def Full (L : List Box) := ∀ p j, free p j → 1 ≤ visits L p j

theorem visits_cons (S : Box) (L : List Box) (p : P) (j : J) :
    visits (S :: L) p j = (if p ∈ S.1 ∧ j ∈ S.2 then 1 else 0) + visits L p j := by
  by_cases hp : p ∈ S.1 <;> by_cases hj : j ∈ S.2 <;>
    simp [visits,hp,hj,Nat.add_comm]

theorem off (L : List Box) (hs : Safe L) (p : P) (j : J)
    (h : ¬free p j) : visits L p j = 0 := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    have hn : ¬(p ∈ S.1 ∧ j ∈ S.2) := fun hh =>
      h (hs S (List.mem_cons_self ..) p hh.1 j hh.2)
    rw [visits_cons,ite_eq_right hn,zero_add]
    exact ih (fun X hX => hs X (List.mem_cons_of_mem _ hX))

theorem visits_eq (L : List Box) (hs : Safe L) (hc : Full L) (p : P) (j : J) :
    visits L p j = (if free p j then 1 else 0) + repeatAt L p j := by
  unfold repeatAt
  by_cases h : free p j
  · rw [ite_eq_left h]
    have := hc p j h
    omega
  · simp [h,off L hs p j h]

theorem count_box (S : Box) :
    (∑ p : P, ∑ j : J, if p ∈ S.1 ∧ j ∈ S.2 then (1:ℕ) else 0) = area S := by
  have he (p : P) : (∑ j : J, if p ∈ S.1 ∧ j ∈ S.2 then (1:ℕ) else 0) =
      if p ∈ S.1 then S.2.card else 0 := by
    by_cases h : p ∈ S.1
    · simp [h]
    · simp [h]
  simp only [he]
  rw [← sum_filter]
  simp [area]

theorem count_paid (L : List Box) : (∑ p, ∑ j, visits L p j) = paid L := by
  induction L with
  | nil => simp [visits,paid]
  | cons S L ih =>
    simp only [visits_cons,sum_add_distrib,count_box,ih]
    simp [paid]

theorem plane_count :
    (∑ p : P, ∑ j : J, if free p j then (1 : ℕ) else 0) = 600 := by decide +kernel

theorem paid_eq (L : List Box) (hs : Safe L) (hc : Full L) :
    paid L = 600 + ∑ p, repeats L p := by
  rw [← count_paid]
  simp only [visits_eq L hs hc,sum_add_distrib,plane_count,repeats]


def vector (L : List Box) (p : P) : V := fun j => (visits L p j : ℚ)
def over (L : List Box) (p : P) : V := fun j => (repeatAt L p j : ℚ)

theorem erased (F : MapV) (hf : Good F) (L : List Box)
    (hL : ∀ S ∈ L, F (tag S) = 0) (p : P) (y : V) :
    dot (vector L p) (F y) = 0 := by
  induction L with
  | nil => simp [dot,vector,visits]
  | cons S L ih =>
    have hm := ih (fun X hX => hL X (List.mem_cons_of_mem _ hX))
    by_cases hp : p ∈ S.1
    · have hq : dot (tag S) (F y) = 0 := by
        rw [← hf.1,hL S (List.mem_cons_self ..),swap,zero_right]
      have he (j : J) : vector (S::L) p j = tag S j + vector L p j := by
        by_cases hj : j ∈ S.2 <;> simp [vector,visits_cons,tag,hp,hj]
      unfold dot at hm hq ⊢
      simp only [he,add_mul,sum_add_distrib,hm,hq,add_zero]
    · have he (j : J) : vector (S::L) p j = vector L p j := by
        simp [vector,visits_cons,hp]
      rw [funext he]
      exact hm

theorem cost_eq (F : MapV) (hf : Good F) (L : List Box)
    (hL : ∀ S ∈ L, F (tag S) = 0) (hs : Safe L) (hc : Full L) (p : P) :
    fee F (over L p) (z p) = dot (visible p) (F (z p)) := by
  have hh := erased F hf L hL p (z p)
  have he (j : J) : vector L p j = visible p j + over L p j := by
    unfold vector over visible
    rw [visits_eq L hs hc]
    by_cases h : free p j <;> simp [h]
  simp only [fee,dot] at hh ⊢
  simp only [he,add_mul,sum_add_distrib] at hh
  linarith only [hh]

theorem per_row (F : MapV) (hf : Good F) (hu : Flat F) (L : List Box)
    (hL : ∀ S ∈ L, F (tag S) = 0) (hs : Safe L) (hc : Full L) (p : P) :
    100 * dot (visible p) (F (z p)) ≤
      306 * (repeats L p : ℚ) + 575 * (peak L p : ℚ) := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (univ : Col) (repeatAt L p) univ_nonempty
  have hpeak : peak L p = repeatAt L p j :=
    le_antisymm (Finset.sup_le hmax) (le_sup (f:=repeatAt L p) hj)
  have hx (k : J) : 0 ≤ over L p k := Nat.cast_nonneg _
  have h0 (k : J) (h : ¬free p k) : over L p k = 0 := by
    simp [over,repeatAt,off L hs p k h]
  have hmx (k : J) : over L p k ≤ over L p j := Nat.cast_le.mpr (hmax _ (mem_univ k))
  have hh := row_fee F hf hu p _ hx h0 j hmx
  rw [cost_eq F hf L hL hs hc p] at hh
  simpa [repeats,hpeak,total,over] using hh


theorem charge (L : List Box) (hl : L.length ≤ 14) (hs : Safe L) (hc : Full L) :
    55000 ≤ 306 * (∑ p, repeats L p) + 575 * (∑ p, peak L p) := by
  obtain ⟨F,hf,hu,hL,ht⟩ := choose_flat (L.map tag) (by rwa [List.length_map])
  have hk : ∀ S ∈ L, F (tag S) = 0 := fun S hS => hL _ (List.mem_map.mpr ⟨S,hS,rfl⟩)
  have he := revenue F hf hu ht
  have hh := sum_le_sum (s := (univ : Row)) (fun p _ => per_row F hf hu L hk hs hc p)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  have h : (55000 : ℚ) ≤ 306 * (∑ p, (repeats L p : ℚ)) + 575 * (∑ p, (peak L p : ℚ)) := by
    linarith only [he,hh]
  exact_mod_cast h

theorem peak_le (L : List Box) (p : P) : peak L p ≤ repeats L p := by
  apply Finset.sup_le
  intro j hj
  exact single_le_sum (f:=repeatAt L p) (fun _ _ => Nat.zero_le _) hj


end RowPeaks

namespace ColPeaks
open Finset
open RowPeaks (P J Row Col Box free visits repeatAt Safe Full visits_cons visits_eq off sum_squares)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev V := P → ℚ
abbrev MapV := V → V
def dot (x y : V) : ℚ := ∑ i, x i * y i
def basis (p : P) : V := fun i => if i = p then 1 else 0
def tr (F : MapV) : ℚ := ∑ p, F (basis p) p

theorem swap (x y : V) : dot x y = dot y x := by
  simp [dot,mul_comm]

theorem basis_left (p : P) (x : V) : dot (basis p) x = x p := by
  have he : univ.filter (fun i : P => i = p) = {p} := by ext; simp
  simp only [dot,basis,ite_mul,one_mul,zero_mul,← sum_filter,he,sum_singleton]

theorem basis_right (x : V) (p : P) : dot x (basis p) = x p :=
  (swap x _).trans (basis_left p x)

theorem zero_right (x : V) : dot x 0 = 0 := by simp [dot]

theorem nonneg (x : V) : 0 ≤ dot x x :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)


theorem nilvec (x : V) (h : dot x x = 0) : x = 0 := by
  funext i
  have hh : x i * x i ≤ dot x x :=
    single_le_sum (f:=fun a => x a * x a) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  change x i = 0
  by_contra hn
  nlinarith only [h,hh,sq_pos_of_ne_zero hn]

def sub (x : V) (a : ℚ) (y : V) : V := fun i => x i - a * y i

theorem sub_left (x : V) (a : ℚ) (y z : V) :
    dot (sub x a y) z = dot x z - a * dot y z := by
  simp only [dot, sub, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

theorem sub_right (x y : V) (a : ℚ) (z : V) :
    dot x (sub y a z) = dot x y - a * dot x z := by
  rw [swap, sub_left, swap y, swap z]

theorem cs (x y : V) : (dot x y)^2 ≤ dot x x * dot y y := by
  have hh := nonneg (sub x (dot x y / dot y y) y)
  rw [sub_left, sub_right, sub_right, swap y x] at hh
  by_cases hn : dot y y = 0
  · have hy := nilvec y hn
    rw [hn, mul_zero, hy, zero_right]
    norm_num
  have hp := lt_of_le_of_ne (nonneg y) (Ne.symm hn)
  have he : (dot x y / dot y y) * dot y y = dot x y := div_mul_cancel₀ _ hn
  rw [he, sub_self, mul_zero,sub_zero] at hh
  rw [div_mul_eq_mul_div] at hh
  exact (show (dot x y)^2 ≤ _ by
    rw [pow_two]
    exact (div_le_iff₀ hp).mp (sub_nonneg.mp hh))

def Good (F : MapV) : Prop :=
  (∀ x y, dot (F x) y = dot x (F y)) ∧ (∀ x y, dot (F x) (F y) = dot (F x) y)

theorem read (F : MapV) (hf : Good F) (x : V) (p : P) :
    F x p = dot (F (basis p)) x := by rw [hf.1,basis_left]

theorem id_good : Good (fun x => x) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩


/- Remove a single direction from an orthogonal projector. -/
def cut (F : MapV) (v : V) : MapV :=
  fun x => sub (F x) (dot v x / dot v v) v

theorem cut_good (F : MapV) (hf : Good F) (u : V) (hn : dot (F u) (F u) ≠ 0) :
    Good (cut F (F u)) := by
  let v := F u
  have he (x : V) : dot v (F x) = dot v x := hf.2 u x
  have he' (x : V) : dot (F x) v = dot v x := (swap _ _).trans (he x)
  change Good (cut F v)
  constructor
  · intro x y
    simp only [cut]
    rw [sub_left,sub_right,hf.1,swap x v]
    ring
  · intro x y
    have hc : dot v (cut F v y) = 0 := by
      rw [cut,sub_right,he,div_mul_cancel₀ _ (show dot v v ≠ 0 from hn),sub_self]
    change dot (sub (F x) (dot v x / dot v v) v) (cut F v y) =
      dot (sub (F x) (dot v x / dot v v) v) y
    rw [sub_left,hc,mul_zero,sub_zero,cut,sub_right,hf.2 x y,he' x,sub_left]
    ring

theorem cut_trace (F : MapV) (v : V) (hn : dot v v ≠ 0) :
    tr (cut F v) = tr F - 1 := by
  unfold tr
  simp only [cut,sub,basis_right,sum_sub_distrib,div_eq_mul_inv]
  simp only [show ∀ x : ℚ, x*(dot v v)⁻¹*x = (x*x)*(dot v v)⁻¹ by intro x; ring,← sum_mul]
  rw [show (∑ p, v p * v p) = dot v v from rfl, mul_inv_cancel₀ hn]


theorem projected (L : List V) :
    ∃ F : MapV, Good F ∧ (∀ x ∈ L, F x = 0) ∧ 25 ≤ tr F + (L.length : ℚ) := by
  induction L with
  | nil =>
    refine ⟨fun x => x, id_good, by simp, ?_⟩
    simp [tr,basis,P]
  | cons u L ih =>
    obtain ⟨F,hF,hL,htr⟩ := ih
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hn : dot (F u) (F u) = 0
    · refine ⟨F,hF,?_,by linarith⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact nilvec _ hn
      · exact hL _ hx
    refine ⟨cut F (F u),cut_good _ hF _ hn,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        have he := hF.2 u u
        funext i
        simp only [cut,sub,← he,div_self hn,one_mul,sub_self,Pi.zero_apply]
      · have he : dot (F u) x = 0 := by rw [hF.1,hL x hx,zero_right]
        funext i
        simp [cut,sub,he,hL x hx]
    · rw [cut_trace _ _ hn]
      linarith


def fee (F : MapV) (y x : V) : ℚ := -dot y (F x)

theorem reflection (F : MapV) (hf : Good F) (y x : V) :
    (2 * fee F y x + dot y x)^2 ≤ dot y y * dot x x := by
  have he : dot (sub x 2 (F x)) (sub x 2 (F x)) = dot x x := by
    rw [sub_left,sub_right,sub_right,hf.2 x x,swap x (F x)]
    ring
  have h := cs y (sub x 2 (F x))
  rw [he,sub_right] at h
  rw [show 2 * fee F y x + dot y x = dot y x - 2*dot y (F x) by unfold fee; ring]
  exact h



def total (x : V) := ∑ p, x p
def iz (j : J) (p : P) : ℤ := if free p j then 7 else -18
def z (j : J) : V := fun p => (iz j p : ℚ)
def visible (j : J) : V := fun p => if free p j then 1 else 0
def ones : V := fun _ => 1

theorem iz_norm : ∀ j : J, (∑ p, iz j p * iz j p) = 2600 := by decide +kernel

theorem iz_gram : ∀ p q : P, (∑ j, if free p j then iz j q else 0) =
    (if p = q then 125 else 0) + 43 := by decide +kernel

theorem z_norm (j : J) : dot (z j) (z j) = 2600 := by
  simpa [dot,z] using congrArg (fun n : ℤ => (n : ℚ)) (iz_norm j)

theorem gram (p q : P) : (∑ j, visible j p * z j q) =
    (if p = q then 125 else 0) + 43 := by
  simpa [visible,z,ite_mul] using congrArg (fun n : ℤ => (n : ℚ)) (iz_gram p q)

theorem covariance (p : P) (y : V) :
    (∑ j, visible j p * dot y (z j)) = 125 * y p + 43 * total y := by
  calc
    _ = ∑ q, y q * (∑ j, visible j p * z j q) := by
      simp only [dot,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp [gram,mul_add,mul_ite,sum_add_distrib,← sum_mul,total]
      ring

theorem row_pay (F : MapV) (hf : Good F) (p : P) :
    (∑ j, visible j p * F (z j) p) = 125 * F (basis p) p + 43 * F ones p := by
  have he (j : J) := read F hf (z j) p
  have ht : total (F (basis p)) = F ones p := by
    rw [read F hf ones]
    simp [total,dot,ones]
  simp only [he]
  rw [covariance,ht]

theorem revenue (F : MapV) (hf : Good F) (ht : 11 ≤ tr F) :
    1375 ≤ ∑ j, dot (visible j) (F (z j)) := by
  have hh : 0 ≤ ∑ p, F ones p := by
    have h := nonneg (F ones)
    rw [hf.2,swap] at h
    simpa [dot,ones] using h
  simp only [dot]
  rw [sum_comm]
  simp only [row_pay F hf,sum_add_distrib,← mul_sum]
  unfold tr at ht
  linarith only [ht,hh]


/-- The bend at s = 2t uses the contribution of the maximum entry
    on its own. For s above 2t the crude bound by s*t suffices. -/
theorem price (s t q f : ℚ) (ht : 0 ≤ t) (hs : t ≤ s)
    (h₁ : q ≤ t*s) (h₂ : q ≤ t^2 + (s-t)^2)
    (h : (2*f+7*s)^2 ≤ q*2600) :
    10*f ≤ 71*s + 149*t := by
  have hh : (5*(2*f+7*s))^2 ≤ (106*s + 149*t)^2 := by
    rcases le_total s (2*t) with hu|hu
    · have h₃ := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
      have h₄ := mul_nonneg ht (sub_nonneg.mpr hu)
      have h₅ := mul_nonneg ht (sub_nonneg.mpr hs)
      nlinarith only [h,h₂,h₃,h₄,h₅]
    · have h₃ := mul_nonneg ht (sub_nonneg.mpr hu)
      nlinarith only [h,h₁,h₃,sq_nonneg t,sq_nonneg (s-2*t)]
  by_contra hn
  have ha : 0 < 5*(2*f+7*s) - (106*s+149*t) := by linarith only [hn]
  have hb : 0 < 5*(2*f+7*s) + (106*s+149*t) := by linarith only [ht,hs,hn]
  nlinarith only [hh,mul_pos ha hb]

theorem max_bounds (x : V) (hx : ∀ j, 0 ≤ x j)
    (j : P) (hj : ∀ k, x k ≤ x j) :
    x j ≤ total x ∧ dot x x ≤ x j * total x ∧
    dot x x ≤ (x j)^2 + (total x - x j)^2 := by
  have hm : x j ≤ total x := single_le_sum (f:=x) (fun k _ => hx k) (mem_univ j)
  refine ⟨hm,?_,?_⟩
  · rw [dot,total,mul_sum]
    exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hj k) (hx k))
  · have hh := sum_squares (univ.erase j) x hx
    have hu := sum_erase_add _ x (mem_univ j)
    have he : (∑ k ∈ univ.erase j, x k) = total x - x j := eq_sub_of_add_eq hu
    rw [he] at hh
    unfold dot
    rw [← sum_erase_add _ _ (mem_univ j)]
    simp only [pow_two] at hh ⊢
    linarith only [hh]

theorem column_fee (F : MapV) (hf : Good F) (p : J)
    (x : V) (hx : ∀ j, 0 ≤ x j) (h0 : ∀ j, ¬free j p → x j = 0)
    (j : P) (hj : ∀ k, x k ≤ x j) :
    10 * fee F x (z p) ≤ 71 * total x + 149 * x j := by
  have he : dot x (z p) = 7 * total x := by
    rw [dot,total,mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases h : free k p
    · simp [z,iz,h,mul_comm]
    · rw [h0 k h,zero_mul,mul_zero]
  have hs := reflection F hf x (z p)
  rw [he,z_norm] at hs
  obtain ⟨hm,h₁,h₂⟩ := max_bounds x hx j hj
  exact price _ _ _ _ (hx j) hm h₁ h₂ hs


def tag (S : Box) : V := fun p => if p ∈ S.1 then 1 else 0
def repeats (L : List Box) (j : J) := ∑ p, repeatAt L p j
def peak (L : List Box) (j : J) := univ.sup (fun p => repeatAt L p j)
def vector (L : List Box) (j : J) : V := fun p => (visits L p j : ℚ)
def over (L : List Box) (j : J) : V := fun p => (repeatAt L p j : ℚ)

theorem erased (F : MapV) (hf : Good F) (L : List Box)
    (hL : ∀ S ∈ L, F (tag S) = 0) (j : J) (y : V) :
    dot (vector L j) (F y) = 0 := by
  induction L with
  | nil => simp [dot,vector,visits]
  | cons S L ih =>
    have hm := ih (fun X hX => hL X (List.mem_cons_of_mem _ hX))
    by_cases hj : j ∈ S.2
    · have hq : dot (tag S) (F y) = 0 := by
        rw [← hf.1,hL S (List.mem_cons_self ..),swap,zero_right]
      have he (p : P) : vector (S::L) j p = tag S p + vector L j p := by
        by_cases hp : p ∈ S.1 <;> simp [vector,visits_cons,tag,hp,hj]
      unfold dot at hm hq ⊢
      simp only [he,add_mul,sum_add_distrib,hm,hq,add_zero]
    · have he (p : P) : vector (S::L) j p = vector L j p := by
        simp [vector,visits_cons,hj]
      rw [funext he]
      exact hm

theorem cost_eq (F : MapV) (hf : Good F) (L : List Box)
    (hL : ∀ S ∈ L, F (tag S) = 0) (hs : Safe L) (hc : Full L) (j : J) :
    fee F (over L j) (z j) = dot (visible j) (F (z j)) := by
  have hh := erased F hf L hL j (z j)
  have he (p : P) : vector L j p = visible j p + over L j p := by
    unfold vector over visible
    rw [visits_eq L hs hc]
    by_cases h : free p j <;> simp [h]
  simp only [fee,dot] at hh ⊢
  simp only [he,add_mul,sum_add_distrib] at hh
  linarith only [hh]

theorem per_column (F : MapV) (hf : Good F) (L : List Box)
    (hL : ∀ S ∈ L, F (tag S) = 0) (hs : Safe L) (hc : Full L) (j : J) :
    10 * dot (visible j) (F (z j)) ≤
      71 * (repeats L j : ℚ) + 149 * (peak L j : ℚ) := by
  obtain ⟨p,hp,hmax⟩ := exists_max_image (univ : Row) (fun p => repeatAt L p j) univ_nonempty
  have hpeak : peak L j = repeatAt L p j :=
    le_antisymm (Finset.sup_le hmax) (le_sup (f:=fun i => repeatAt L i j) hp)
  have hx (k : P) : 0 ≤ over L j k := Nat.cast_nonneg _
  have h0 (k : P) (h : ¬free k j) : over L j k = 0 := by
    simp [over,repeatAt,off L hs k j h]
  have hmx (k : P) : over L j k ≤ over L j p := Nat.cast_le.mpr (hmax _ (mem_univ k))
  have hh := column_fee F hf j _ hx h0 p hmx
  rw [cost_eq F hf L hL hs hc j] at hh
  simpa [repeats,hpeak,total,over] using hh

theorem charge (L : List Box) (hl : L.length ≤ 14) (hs : Safe L) (hc : Full L) :
    13750 ≤ 71 * (∑ p, RowPeaks.repeats L p) + 149 * (∑ j, peak L j) := by
  obtain ⟨F,hf,hL,ht⟩ := projected (L.map tag)
  rw [List.length_map] at ht
  have ht' : 11 ≤ tr F := by
    have hu : (L.length : ℚ) ≤ 14 := by exact_mod_cast hl
    linarith only [ht,hu]
  have hk : ∀ S ∈ L, F (tag S) = 0 := fun S hS => hL _ (List.mem_map.mpr ⟨S,hS,rfl⟩)
  have he := revenue F hf ht'
  have hh := sum_le_sum (s := (univ : Col)) (fun j _ => per_column F hf L hk hs hc j)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  have h : (13750 : ℚ) ≤ 71 * (∑ j, (repeats L j : ℚ)) + 149 * (∑ j, (peak L j : ℚ)) := by
    linarith only [he,hh]
  have hc' : (∑ p, RowPeaks.repeats L p) = (∑ j, repeats L j) := by
    unfold RowPeaks.repeats repeats
    rw [sum_comm]
  rw [hc']
  exact_mod_cast h

end ColPeaks


namespace RowPeaks
open Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/- The indices, counted from the end of the list, distinguish copies of
   identical rectangles. Two rectangles meeting opposite corners meet
   both of the other corners as well. -/
def which : List Box → P → J → Finset ℕ
  | [], _, _ => ∅
  | S::L, p, j =>
    if p ∈ S.1 ∧ j ∈ S.2 then insert L.length (which L p j) else which L p j

theorem at_head (S : Box) (L : List Box) (p : P) (j : J) (i : ℕ) :
    i ∈ which (S::L) p j ↔
      (i = L.length ∧ p ∈ S.1 ∧ j ∈ S.2) ∨ i ∈ which L p j := by
  by_cases hp : p ∈ S.1 <;> by_cases hj : j ∈ S.2 <;> simp [which,hp,hj]

theorem track (L : List Box) (p : P) (j : J) :
    which L p j ⊆ range L.length := by
  induction L with
  | nil => simp [which]
  | cons S L ih =>
    intro i hi
    rw [mem_range,List.length_cons]
    rcases (at_head _ _ _ _ _).mp hi with ⟨rfl,_⟩|hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (mem_range.mp (ih hi))

theorem tracked (L : List Box) (p : P) (j : J) :
    (which L p j).card = visits L p j := by
  induction L with
  | nil => simp [which,visits]
  | cons S L ih =>
    have hn : L.length ∉ which L p j := fun h =>
      (Nat.lt_irrefl _) (mem_range.mp (track L p j h))
    rw [visits_cons,which]
    split <;> simp [hn,ih,Nat.add_comm]

theorem cross (L : List Box) (p q : P) (j k : J) (i : ℕ)
    (hp : i ∈ which L p j) (hq : i ∈ which L q k) : i ∈ which L p k := by
  induction L with
  | nil => simp [which] at hp
  | cons S L ih =>
    rw [at_head] at hp hq ⊢
    rcases hp with ⟨he,hp,_⟩|hp <;> rcases hq with ⟨he',_,hq⟩|hq
    · exact Or.inl ⟨he,hp,hq⟩
    · have hlt := mem_range.mp (track _ _ _ hq)
      omega
    · have hlt := mem_range.mp (track _ _ _ hp)
      omega
    · exact Or.inr (ih hp hq)

abbrev Pair := Finset ℕ
def arena (L : List Box) := (range L.length).powersetCard 2
def pairs (L : List Box) (p : P) (j : J) := (which L p j).powersetCard 2

theorem pairs_sub (L : List Box) (p : P) (j : J) : pairs L p j ⊆ arena L := by
  intro K hK
  obtain ⟨h,hc⟩ := mem_powersetCard.mp hK
  exact mem_powersetCard.mpr ⟨h.trans (track _ _ _),hc⟩

theorem opposite (L : List Box) (p q : P) (j k : J) (K : Pair)
    (hp : K ∈ pairs L p j) (hq : K ∈ pairs L q k) : K ∈ pairs L p k := by
  obtain ⟨h1,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨h2,_⟩ := mem_powersetCard.mp hq
  exact mem_powersetCard.mpr ⟨fun i hi => cross _ _ _ _ _ _ (h1 hi) (h2 hi),hc⟩

theorem room (L : List Box) (hl : L.length ≤ 14) : (arena L).card ≤ 91 := by
  rw [arena,card_powersetCard,card_range]
  have h : ∀ n : Fin 15, n.val.choose 2 ≤ 91 := by decide +kernel
  exact h ⟨L.length,by omega⟩

theorem pair_count (L : List Box) (p : P) (j : J) :
    (pairs L p j).card = (visits L p j).choose 2 := by rw [pairs,card_powersetCard,tracked]

theorem pair_lower (L : List Box) (hl : L.length ≤ 14) (p : P) (j : J) :
    3 * repeatAt L p j + (if 5 ≤ repeatAt L p j then 3 else 0) ≤
      (pairs L p j).card + 3 := by
  have hv := card_le_card (track L p j)
  rw [card_range,tracked] at hv
  have ht : ∀ n : Fin 15, 3 * (n.val-1) + (if 5 ≤ n.val-1 then 3 else 0) ≤
      n.val.choose 2 + 3 := by decide +kernel
  rw [pair_count,repeatAt]
  exact ht ⟨visits L p j,by omega⟩

theorem pair_upper (L : List Box) (p : P) (j : J) (h : repeatAt L p j ≤ 5) :
    (pairs L p j).card ≤ 3 * repeatAt L p j := by
  unfold repeatAt at h ⊢
  have ht : ∀ n : Fin 7, n.val.choose 2 ≤ 3 * (n.val-1) := by decide +kernel
  rw [pair_count]
  exact ht ⟨visits L p j,by omega⟩


/- Pick one maximum cell per row and, independently, per column.
   Keep the rows where both choices agree. On those rows, the chosen
   columns are distinct. A pair that occurs on k of the chosen cells
   also occurs on the k*(k-1) other corners. -/
def chosen (f : P → J) (g : J → P) := univ.filter (fun p => g (f p) = p)
def other (L : List Box) (f : P → J) (p : P) (j : J) :=
  if j = f p then ∅ else pairs L p j
def picked (L : List Box) (f : P → J) (g : J → P) (K : Pair) :=
  (chosen f g).filter fun p => K ∈ pairs L p (f p)
def extras (L : List Box) (f : P → J) (p : P) (K : Pair) :=
  univ.filter fun j => K ∈ other L f p j

theorem spill (L : List Box) (f : P → J) (g : J → P) (K : Pair) :
    2 * (picked L f g K).card ≤ 2 + ∑ p, (extras L f p K).card := by
  let Y := picked L f g K
  have key (p : P) (hp : p ∈ Y) : g (f p) = p :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  have inj (p : P) (hp : p ∈ Y) (q : P) (hq : q ∈ Y) (e : f p = f q) : p = q := by
    rw [← key p hp,e,key q hq]
  have h (p : P) (hp : p ∈ Y) : Y.card - 1 ≤ (extras L f p K).card := by
    have hi : Set.InjOn f (↑(Y.erase p)) :=
      fun q hq r hr e => inj q (mem_erase.mp hq).2 r (mem_erase.mp hr).2 e
    have hs : (Y.erase p).image f ⊆ extras L f p K := by
      intro j hj
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      have hn : f q ≠ f p := fun e => hne (inj q hq p hp e)
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [other,ite_eq_right hn]
      exact opposite L p q (f p) (f q) K (mem_filter.mp hp).2 (mem_filter.mp hq).2
    have hh := card_le_card hs
    rwa [card_image_of_injOn hi,card_erase_of_mem hp] at hh
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hh
  have he : Y.card * (Y.card - 1) ≤ ∑ p, (extras L f p K).card :=
    hh.trans (sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun _ _ _ => Nat.zero_le _))
  change 2 * Y.card ≤ _
  by_cases h2 : 2 ≤ Y.card
  · have := Nat.mul_le_mul_right (Y.card-1) h2
    omega
  · omega

theorem swap_card {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (T : α → Finset β) (ht : ∀ a, T a ⊆ B) :
    (∑ b ∈ B, (A.filter fun a => b ∈ T a).card) = ∑ a ∈ A, (T a).card := by
  have h (b : β) : (A.filter fun a => b ∈ T a).card =
      ∑ a ∈ A, if b ∈ T a then 1 else 0 := by rw [← sum_filter]; simp
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have he : (B.filter fun b => b ∈ T a) = T a := by
    ext b
    rw [mem_filter]
    exact ⟨And.right,fun hb => ⟨ht a hb,hb⟩⟩
  rw [← sum_filter,he]
  simp

theorem paired_budget (L : List Box) (hl : L.length ≤ 14) (f : P → J) (g : J → P) :
    2 * (∑ p ∈ chosen f g, (pairs L p (f p)).card) ≤
      182 + ∑ p, ∑ j, (other L f p j).card := by
  have hm := sum_le_sum (s := arena L) (fun K _ => spill L f g K)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hm
  have h₁ : (∑ K ∈ arena L, (picked L f g K).card) =
      ∑ p ∈ chosen f g, (pairs L p (f p)).card :=
    swap_card _ _ (fun p => pairs L p (f p)) (fun p => pairs_sub _ _ _)
  have h₂ : (∑ K ∈ arena L, ∑ p, (extras L f p K).card) =
      ∑ p, ∑ j, (other L f p j).card := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply swap_card _ _ (other L f p)
    intro j
    rw [other]
    split
    · exact empty_subset _
    · exact pairs_sub _ _ _
  rw [h₁,h₂] at hm
  change 2 * (∑ p ∈ chosen f g, (pairs L p (f p)).card) ≤
    (arena L).card * 2 + ∑ p, ∑ j, (other L f p j).card at hm
  have := room L hl
  omega


def remRow (L : List Box) (f : P → J) (p : P) (j : J) :=
  if j = f p then 0 else repeatAt L p j
def remCol (L : List Box) (g : J → P) (p : P) (j : J) :=
  if p = g j then 0 else repeatAt L p j

theorem row_split (L : List Box) (f : P → J) (hf : ∀ p, repeatAt L p (f p) = peak L p) :
    (∑ p, ∑ j, remRow L f p j) + (∑ p, peak L p) = ∑ p, repeats L p := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have aux (j : J) :
      remRow L f p j + (if j = f p then repeatAt L p j else 0) = repeatAt L p j := by
    unfold remRow
    split <;> simp
  have hh : (∑ j, (remRow L f p j + (if j = f p then repeatAt L p j else 0))) =
      ∑ j, repeatAt L p j := sum_congr rfl (fun j _ => aux j)
  rw [sum_add_distrib] at hh
  simpa [repeats,hf p] using hh

theorem col_split (L : List Box) (g : J → P)
    (hg : ∀ j, repeatAt L (g j) j = ColPeaks.peak L j) :
    (∑ p, ∑ j, remCol L g p j) + (∑ j, ColPeaks.peak L j) = ∑ p, repeats L p := by
  unfold repeats
  have ht : (∑ p, ∑ j, repeatAt L p j) = ∑ j, ∑ p, repeatAt L p j := by rw [sum_comm]
  rw [ht,sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have aux (p : P) :
      remCol L g p j + (if p = g j then repeatAt L p j else 0) = repeatAt L p j := by
    unfold remCol
    split <;> simp
  have hh : (∑ p, (remCol L g p j + (if p = g j then repeatAt L p j else 0))) =
      ∑ p, repeatAt L p j := sum_congr rfl (fun p _ => aux p)
  rw [sum_add_distrib] at hh
  simpa [hg j] using hh

theorem lost_peaks (L : List Box) (f : P → J) (g : J → P)
    (hf : ∀ p, repeatAt L p (f p) = peak L p) :
    (∑ p, peak L p) ≤ (∑ p ∈ chosen f g, peak L p) + ∑ p, ∑ j, remCol L g p j := by
  rw [chosen,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases h : g (f p) = p
  · rw [ite_eq_left h]
    exact Nat.le_add_right _ _
  · rw [ite_eq_right h,zero_add,← hf p]
    have hh := single_le_sum (f:=remCol L g p) (fun _ _ => Nat.zero_le _) (mem_univ (f p))
    rwa [remCol,ite_eq_right (Ne.symm h)] at hh

theorem bound_pairs (L : List Box) (hl : L.length ≤ 14) (f : P → J) (g : J → P)
    (h : (∑ p, ∑ j, remRow L f p j) ≤ 5) :
    (∑ p ∈ chosen f g, (pairs L p (f p)).card) ≤ 98 := by
  have he (p : P) (j : J) :
      (other L f p j).card ≤ 3 * remRow L f p j := by
    have hu : remRow L f p j ≤ 5 :=
      (single_le_sum (f:=remRow L f p) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        ((single_le_sum (f:=fun a => ∑ b, remRow L f a b)
          (fun _ _ => Nat.zero_le _) (mem_univ p)).trans h)
    unfold remRow at hu
    unfold other remRow
    split
    · simp
    · rename_i hn
      rw [ite_eq_right hn] at hu
      exact pair_upper _ _ _ hu
  have ht := sum_le_sum (s := (univ : Row)) (fun p _ =>
    sum_le_sum (s := (univ : Col)) (fun j _ => he p j))
  simp only [← mul_sum] at ht
  have := paired_budget L hl f g
  omega


def extraFee (L : List Box) (p : P) := if 5 ≤ peak L p then 3 else 0

theorem need_pairs (L : List Box) (hl : L.length ≤ 14) (f : P → J) (g : J → P)
    (hf : ∀ p, repeatAt L p (f p) = peak L p) :
    3 * (∑ p ∈ chosen f g, peak L p) + (∑ p ∈ chosen f g, extraFee L p) ≤
      (∑ p ∈ chosen f g, (pairs L p (f p)).card) + 3 * (chosen f g).card := by
  have hh := sum_le_sum (s:=chosen f g) (fun p _ => pair_lower L hl p (f p))
  simp only [hf,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  rw [Nat.mul_comm 3 (chosen f g).card]
  exact hh

theorem peak_rows (L : List Box) :
    ∃ f : P → J, ∀ p, repeatAt L p (f p) = peak L p := by
  refine Classical.axiomOfChoice (β := fun _ : P => J)
    (r := fun p j => repeatAt L p j = peak L p) ?_
  intro p
  obtain ⟨j,hj,hmax⟩ := exists_max_image (univ : Col) (repeatAt L p) univ_nonempty
  exact ⟨j,le_antisymm (le_sup (f:=repeatAt L p) hj) (Finset.sup_le hmax)⟩

theorem peak_cols (L : List Box) :
    ∃ g : J → P, ∀ j, repeatAt L (g j) j = ColPeaks.peak L j := by
  refine Classical.axiomOfChoice (β := fun _ : J => P)
    (r := fun j p => repeatAt L p j = ColPeaks.peak L j) ?_
  intro j
  obtain ⟨p,hp,hmax⟩ := exists_max_image (univ : Row) (fun p => repeatAt L p j) univ_nonempty
  exact ⟨p,le_antisymm (le_sup (f:=fun i => repeatAt L i j) hp) (Finset.sup_le hmax)⟩

/-- At most five repeats off the maxima in each direction would
    force at least 99 different pairs, even allowing duplicates. -/
theorem incompatible (L : List Box) (hl : L.length ≤ 14) (f : P → J) (g : J → P)
    (hf : ∀ p, repeatAt L p (f p) = peak L p)
    (hg : ∀ j, repeatAt L (g j) j = ColPeaks.peak L j)
    (h₁ : 61 ≤ ∑ p, peak L p)
    (h₂ : (∑ p, ∑ j, remRow L f p j) ≤ 5)
    (h₃ : (∑ p, ∑ j, remCol L g p j) ≤ 5) : False := by
  have hlost := lost_peaks L f g hf
  have hup := bound_pairs L hl f g h₂
  have hlo := need_pairs L hl f g hf
  have hn : (chosen f g).card ≤ 25 := by simpa [P] using card_le_univ (chosen f g)
  have hc : 24 ≤ (chosen f g).card := by omega
  obtain ⟨p,hp⟩ : ∃ p, p ∉ chosen f g := by
    by_contra! h
    have he : chosen f g = univ := eq_univ_of_forall h
    rw [he] at hlo
    rw [he] at hup hn
    omega
  have eq : chosen f g = univ.erase p := by
    apply eq_of_subset_of_card_le
    · intro a ha
      exact mem_erase.mpr ⟨fun h => hp (h ▸ ha),mem_univ _⟩
    · simpa [P] using hc
  have size : (chosen f g).card = 24 := by simp [eq,P]
  have drop : (∑ a ∈ chosen f g, peak L a) + peak L p = ∑ a, peak L a := by
    rw [eq]
    exact sum_erase_add _ _ (mem_univ p)
  let q := g (f p)
  have ne : q ≠ p := fun e => hp (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hq : q ∈ chosen f g := eq.symm ▸ (mem_erase.mpr ⟨ne,mem_univ q⟩ : q ∈ univ.erase p)
  have large : 5 ≤ peak L q := by
    have h₄ : repeatAt L p (f p) ≤ ColPeaks.peak L (f p) :=
      le_sup (f:=fun a => repeatAt L a (f p)) (mem_univ p)
    have h₅ : repeatAt L q (f p) ≤ peak L q := le_sup (f:=repeatAt L q) (mem_univ _)
    rw [hf,← hg] at h₄
    change peak L p ≤ repeatAt L q (f p) at h₄
    omega
  have he : 3 ≤ ∑ a ∈ chosen f g, extraFee L a := by
    have := single_le_sum (f:=extraFee L) (fun _ _ => Nat.zero_le _) hq
    simpa [extraFee, large] using this
  omega

/-- Any cover by at most fourteen allowed rectangles on the affine
    plane has area at least 667, with multiplicities unrestricted. -/
theorem minimum_area (L : List Box) (hl : L.length ≤ 14) (hs : Safe L) (hc : Full L) :
    667 ≤ paid L := by
  obtain ⟨f,hf⟩ := peak_rows L
  obtain ⟨g,hg⟩ := peak_cols L
  have ha := paid_eq L hs hc
  have hr := charge L hl hs hc
  have hj := ColPeaks.charge L hl hs hc
  have hb := row_split L f hf
  have hd := col_split L g hg
  by_contra hn
  exact incompatible L hl f g hf hg (by omega) (by omega) (by omega)

end RowPeaks
