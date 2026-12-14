import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
Small supports in the order-five table.

A point occurs on six lines. Two distinct points lie on one common
line. Hence, if d counts the points of X on a given line, the sums
of d and of d² are 6k and k(k+5), where k is the size of X.
Equality in 3d ≤ d² + 2[d > 0] detects the absence of collinear
triples. A gain of at least 48 forces this equality for k below six.
The remaining tasks ask only for integer weights on four explicit
types of arcs. We turn their certificates into real weights below.
-/
namespace OddLines
open Finset
set_option maxHeartbeats 850000
abbrev P := Fin 25
abbrev J := Fin 30

structure Plane where
  a : P → J → ℕ
  col : ∀ j, (∑ p, a p j) = 5
  row : ∀ p, (∑ j, a p j) = 6
  points : ∀ p q, (∑ j, a p j * a q j) = 1 + if p = q then 5 else 0
  lines : ∀ i j, (∑ p, a p i * a p j) ≤ 1 + if i = j then 4 else 0

def flag (n : ℕ) := if n = 0 then 0 else 1

def Plane.read (A : Plane) (x : P → ℕ) (j : J) := ∑ p, A.a p j * x p
def Plane.back (A : Plane) (y : J → ℕ) (p : P) := ∑ j, A.a p j * y j

theorem swap (A : Plane) (x : P → ℕ) (y : J → ℕ) :
    (∑ p, x p * A.back y p) = ∑ j, y j * A.read x j := by
  simp only [Plane.back, Plane.read, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  ring

theorem degrees (A : Plane) (x : P → ℕ) :
    (∑ j, A.read x j) = 6 * ∑ p, x p := by
  unfold Plane.read
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul,A.row]

theorem second (A : Plane) (x : P → ℕ) (p : P) :
    A.back (A.read x) p = (∑ q, x q) + 5*x p := by
  simp only [Plane.back, Plane.read, mul_sum]
  rw [sum_comm]
  have sub (q : P) : (∑ j, A.a p j * (A.a q j * x q)) =
      x q + (if p = q then 5 else 0) * x q := by
    simp only [one_mul,← mul_assoc,← sum_mul,A.points,add_mul]
  simp_rw [sub]
  rw [sum_add_distrib]
  simp

def mark {U : Type} [DecidableEq U] (X : Finset U) (p : U) : ℕ := if p ∈ X then 1 else 0
theorem mark_sum {U : Type} [Fintype U] [DecidableEq U] (X : Finset U) :
    (∑ p, mark X p) = X.card := by
  simp [mark]

theorem mark_le {U : Type} [DecidableEq U] (X : Finset U) (p : U) : mark X p ≤ 1 := by
  unfold mark
  split <;> decide

theorem avoid (A : Plane) (R : Finset P) (T : Finset J)
    (miss : ∀ p ∈ R, ∀ j ∈ T, A.a p j = 0) :
    (∑ j, flag (A.read (mark R) j)) + T.card ≤ 30 ∧
    (∑ p, flag (A.back (mark T) p)) + R.card ≤ 25 := by
  constructor
  · have e (j : J) : flag (A.read (mark R) j) + mark T j ≤ 1 := by
      by_cases hj : j ∈ T
      · have zero : A.read (mark R) j = 0 := by
          apply sum_eq_zero
          intro p _
          by_cases hp : p ∈ R
          · rw [miss p hp j hj, zero_mul]
          · simp [mark,hp]
        simp [zero,flag,mark,hj]
      · simp only [mark,hj,ite_false,add_zero]
        unfold flag
        split <;> decide
    have h := sum_le_sum (s := univ) (fun j _ => e j)
    rw [sum_add_distrib,mark_sum] at h
    simpa [J] using h
  · have e (p : P) : flag (A.back (mark T) p) + mark R p ≤ 1 := by
      by_cases hp : p ∈ R
      · have zero : A.back (mark T) p = 0 := by
          apply sum_eq_zero
          intro j _
          by_cases hj : j ∈ T
          · rw [miss p hp j hj, zero_mul]
          · simp [mark,hj]
        simp [zero,flag,mark,hp]
      · simp only [mark,hp,ite_false,add_zero]
        unfold flag
        split <;> decide
    have h := sum_le_sum (s := univ) (fun p _ => e p)
    rw [sum_add_distrib,mark_sum] at h
    simpa [P] using h

end OddLines


namespace Repeated
open Finset
set_option maxHeartbeats 850000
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

def incidence (p : P) (j : J) : ℕ := if free p j then 0 else 1

def geometricPlane : OddLines.Plane where
  a := incidence
  col := by decide +kernel
  row := by decide +kernel
  points := by decide +kernel
  lines := by decide +kernel

open OddLines

private theorem counting_table : ∀ i : Fin 6, ∀ j : Fin 31, ∀ t : Fin 31,
    let k := i.val
    let n := j.val
    let u := t.val
    u+n ≤ 30 → 48 ≤ k*n → 3*(6*k) ≤ (k+5)*k + 2*u →
    ((k = 4 ∧ n = 12) ∨ (k = 5 ∧ n = 10)) ∧ 3*(6*k) = (k+5)*k + 2*u := by
  decide +kernel

theorem small_shape (A : Plane) (X : Row) (T : Col)
    (miss : ∀ p ∈ X, ∀ j ∈ T, A.a p j = 0)
    (few : X.card < 6) (big : 48 ≤ X.card * T.card) :
    ((X.card = 4 ∧ T.card = 12) ∨ (X.card = 5 ∧ T.card = 10)) ∧
    ∀ j, A.read (mark X) j ≤ 2 := by
  let k := X.card
  let x := mark X
  let d := A.read x
  let u := ∑ j, flag (d j)
  have size : (∑ p, x p) = k := mark_sum X
  have sm (j : J) : d j ≤ 5 := by
    rw [← A.col j]
    exact sum_le_sum fun p _ => (Nat.mul_le_mul_left (A.a p j) (mark_le X p)).trans (Nat.mul_one _).le
  have sq : (∑ j, d j*d j) = (k+5)*k := by
    have e (p : P) : x p * A.back d p = (k+5) * x p := by
      unfold d
      rw [second,size]
      have := mark_le X p
      change x p ≤ 1 at this
      rcases (show x p = 0 ∨ x p = 1 by omega) with f|f <;> simp [f]
    rw [← swap A x d]
    simp_rw [e]
    rw [← mul_sum,size]
  have total : ∑ j, d j = 6*k := by rw [← size]; exact degrees A x
  have bound : ∀ i : Fin 6, let h := i.val
      3*h ≤ h*h + 2*flag h ∧ (2 < h → 3*h < h*h + 2*flag h) := by decide
  have test (j : J) := bound ⟨d j, Nat.lt_succ_of_le (sm j)⟩
  have a : ∀ j ∈ (univ : Col), 3*d j ≤ d j*d j + 2*flag (d j) :=
    fun j _ => (test j).1
  have b := sum_le_sum a
  rw [← mul_sum,sum_add_distrib,← mul_sum,total,sq] at b
  have c : u + T.card ≤ 30 := (avoid A X T miss).1
  obtain ⟨shape,eq⟩ := counting_table ⟨k,few⟩ ⟨T.card,by omega⟩ ⟨u,by omega⟩ c big b
  refine ⟨shape, fun j => ?_⟩
  by_contra! h
  have e := sum_lt_sum a ⟨j,mem_univ _,(test j).2 h⟩
  rw [← mul_sum,sum_add_distrib,← mul_sum,total,sq] at e
  exact e.ne eq

end Repeated

open Finset

theorem OG.Split.Sdeabb6f08adb0fdc012026604afd36a3 : (let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
∀ u : Finset (Fin 25), u.card = 4 → (cols u).card = 12 →
  (∀ j, (∑ i ∈ u, if ok i j then (0 : ℕ) else 1) ≤ 2) →
  (rect u \ rem).card = 0 →
  ∃ (d : ℕ) (w : Fin 25 × Fin 30 → ℕ), 0 < d ∧ (∀ e, w e ≤ 33*d) ∧
    5044*d ≤ (∑ e ∈ rem \ rect u, w e) ∧
    ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
      (∑ e ∈ (rem \ rect u) ∩ rect v, w e) ≤ 500*d) →
(let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
∀ u : Finset (Fin 25), u.card = 5 → (cols u).card = 10 →
  (∀ j, (∑ i ∈ u, if ok i j then (0 : ℕ) else 1) ≤ 2) →
  (rect u \ rem).card = 0 →
  ∃ (d : ℕ) (w : Fin 25 × Fin 30 → ℕ), 0 < d ∧ (∀ e, w e ≤ 33*d) ∧
    5044*d ≤ (∑ e ∈ rem \ rect u, w e) ∧
    ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
      (∑ e ∈ (rem \ rect u) ∩ rect v, w e) ≤ 500*d) →
(let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
∀ u : Finset (Fin 25), u.card = 5 → (cols u).card = 10 →
  (∀ j, (∑ i ∈ u, if ok i j then (0 : ℕ) else 1) ≤ 2) →
  (rect u \ rem).card = 1 →
  ∃ (d : ℕ) (w : Fin 25 × Fin 30 → ℕ), 0 < d ∧ (∀ e, w e ≤ 33*d) ∧
    5044*d ≤ (∑ e ∈ rem \ rect u, w e) ∧
    ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
      (∑ e ∈ (rem \ rect u) ∩ rect v, w e) ≤ 500*d) →
(let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
∀ u : Finset (Fin 25), u.card = 5 → (cols u).card = 10 →
  (∀ j, (∑ i ∈ u, if ok i j then (0 : ℕ) else 1) ≤ 2) →
  (rect u \ rem).card = 2 →
  ∃ (d : ℕ) (w : Fin 25 × Fin 30 → ℕ), 0 < d ∧ (∀ e, w e ≤ 33*d) ∧
    5044*d ≤ (∑ e ∈ rem \ rect u, w e) ∧
    ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
      (∑ e ∈ (rem \ rect u) ∩ rect v, w e) ≤ 500*d) →
(let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
let gain := fun u => (rem ∩ rect u).card
∀ u : Finset (Fin 25), (∀ i, (∀ j ∈ cols u, ok i j) → i ∈ u) → 48 ≤ gain u →
  u.card < 6 → ∃ p : Fin 25 × Fin 30 → ℝ, (∀ e, 0 ≤ p e ∧ p e ≤ 33) ∧
    5044 ≤ (∑ e ∈ rem \ rect u, p e) ∧
    ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
      (∑ e ∈ (rem \ rect u) ∩ rect v, p e) ≤ 500) := by
  intro h₄ h₅₀ h₅₁ h₅₂ m ok cols rect fixed rem gain X _ hg hx
  have miss : ∀ i ∈ X, ∀ j ∈ cols X, Repeated.geometricPlane.a i j = 0 := by
    intro i hi j hj
    have h : Repeated.free i j := (mem_filter.mp hj).2 i hi
    exact ite_eq_left h
  have size : (rect X).card = X.card * (cols X).card := card_product _ _
  have parts : gain X + (rect X \ rem).card = (rect X).card := by
    unfold gain
    rw [inter_comm,add_comm]
    exact card_sdiff_add_card_inter _ _
  obtain ⟨shape,arc⟩ := Repeated.small_shape _ _ _ miss hx (by omega)
  have short (j : Fin 30) : (∑ i ∈ X, if ok i j then (0 : ℕ) else 1) ≤ 2 := by
    have h := arc j
    change (∑ i, (if ok i j then (0 : ℕ) else 1) * OddLines.mark X i) ≤ 2 at h
    simpa [OddLines.mark] using h
  have cert : ∃ (d : ℕ) (w : Fin 25 × Fin 30 → ℕ), 0 < d ∧ (∀ e, w e ≤ 33*d) ∧
      5044*d ≤ (∑ e ∈ rem \ rect X, w e) ∧
      ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
        (∑ e ∈ (rem \ rect X) ∩ rect v, w e) ≤ 500*d := by
    rcases shape with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b] at size
      have no_loss : (rect X \ rem).card = 0 := by omega
      exact h₄ X a b short no_loss
    rw [a,b] at size
    have t : (rect X \ rem).card = 0 ∨ (rect X \ rem).card = 1 ∨ (rect X \ rem).card = 2 := by omega
    rcases t with t|t|t
    · exact h₅₀ X a b short t
    · exact h₅₁ X a b short t
    · exact h₅₂ X a b short t
  obtain ⟨d,w,hd,cap,low,high⟩ := cert
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun e => (w e : ℝ) / d, ?_, ?_, ?_⟩
  · intro e
    refine ⟨div_nonneg (Nat.cast_nonneg _) pos.le, (div_le_iff₀ pos).mpr ?_⟩
    exact_mod_cast cap e
  · rw [← sum_div]
    apply (le_div_iff₀ pos).mpr
    exact_mod_cast low
  · intro v hv
    rw [← sum_div]
    apply (div_le_iff₀ pos).mpr
    exact_mod_cast high v hv
