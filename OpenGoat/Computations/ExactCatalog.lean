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

/-!
Empty lines in an affine plane of order five.

The proof counts incidences twice. For a set of points, look at its
line multiplicities d and distinguish lines with odd d. The first
two moments constrain how many such lines can occur. The parity of
the number through a point is prescribed, since each pair of points
has one common line. Counting intersections of the odd lines then
rules out the borderline cases without enumerating point subsets.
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
def odd (n : ℕ) := n % 2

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

theorem dualMoment (A : Plane) (y : J → ℕ)
    (hy : ∀ j, y j ≤ 1) :
    (∑ p, A.back y p * A.back y p) ≤ (∑ j, y j) * (∑ j, y j) + 4*(∑ j, y j) := by
  rw [swap]
  have cap (i : J) : A.read (A.back y) i ≤ (∑ j, y j) + 4*y i := by
    simp only [Plane.read,Plane.back,mul_sum]
    rw [sum_comm]
    have sub (j : J) : (∑ p, A.a p i * (A.a p j * y j)) ≤
        y j + (if i = j then 4 else 0) * y j := by
      simp only [← mul_assoc, ← sum_mul]
      simpa [add_mul] using Nat.mul_le_mul_right (y j) (A.lines i j)
    refine (sum_le_sum (fun j _ => sub j)).trans ?_
    rw [sum_add_distrib]
    simp
  have sq (i : J) : y i * A.read (A.back y) i ≤ y i * (∑ j, y j) + 4*y i := by
    have h := Nat.mul_le_mul_left (y i) (cap i)
    rcases (show y i = 0 ∨ y i = 1 by have := hy i; omega) with a | a
    · simp [a]
    · simpa [a] using h
  refine (sum_le_sum (fun i _ => sq i)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]


private theorem line_table : ∀ i : Fin 6, let d := i.val
    let a := flag d
    let b := odd d
    5*d ≤ d*d + 6*a ∧
    b + 4*d ≤ d*d + 4*a ∧
    3*b + 5*d ≤ d*d + 6*a + b*d ∧
    3*(b*d) + 5*d ≤ d*d + 6*a + 9*b := by decide +kernel

/-- If k points meet t lines, exactly h of these lines have odd
    multiplicity and s counts incidences with these h lines. -/
theorem line_counts (A : Plane) (x : P → ℕ) (hx : ∀ p, x p ≤ 1) :
    let k := ∑ p, x p
    let d := A.read x
    let t := ∑ j, flag (d j)
    let h := ∑ j, odd (d j)
    let s := ∑ j, odd (d j)*d j
    5*(6*k) ≤ (k+5)*k + 6*t ∧
    h + 4*(6*k) ≤ (k+5)*k + 4*t ∧
    3*h + 5*(6*k) ≤ (k+5)*k + 6*t + s ∧
    3*s + 5*(6*k) ≤ (k+5)*k + 6*t + 9*h := by
  intro k d t h s
  have sq : ∑ j, d j*d j = (k+5)*k := by
    have e (p : P) : x p * A.back d p = (k+5) * x p := by
      unfold d
      rw [second]
      change x p * (k + 5*x p) = (k+5)*x p
      rcases (show x p = 0 ∨ x p = 1 by have := hx p; omega) with f|f <;> simp [f]
    rw [← swap A x d]
    simp_rw [e]
    rw [← mul_sum]
  have total : ∑ j, d j = 6*k := degrees A x
  have sm (j : J) : d j ≤ 5 := by
    rw [← A.col j]
    exact sum_le_sum fun p _ => (Nat.mul_le_mul_left (A.a p j) (hx p)).trans (Nat.mul_one _).le
  let th (j : J) := line_table ⟨d j, Nat.lt_succ_of_le (sm j)⟩
  unfold t h s
  rw [← sq,← total]
  simp only [mul_sum,← sum_add_distrib]
  exact ⟨sum_le_sum (fun j _ => (th j).1),sum_le_sum (fun j _ => (th j).2.1),
    sum_le_sum (fun j _ => (th j).2.2.1),sum_le_sum (fun j _ => (th j).2.2.2)⟩


private theorem point_table : ∀ a : Fin 2, ∀ b : Fin 7,
    (b.val % 2 = a.val →
      a.val ≤ a.val*b.val ∧ 2*b.val ≤ b.val*b.val + a.val ∧
      2*b.val + 2*(a.val*b.val) ≤ b.val*b.val + 3*a.val) ∧
    (b.val % 2 ≠ a.val → 1 + a.val*b.val ≤ a.val + b.val) := by decide +kernel

theorem point_counts (A : Plane) (x : P → ℕ) (hx : ∀ p, x p ≤ 1) :
    let k := ∑ p, x p
    let d := A.read x
    let h := ∑ j, odd (d j)
    let s := ∑ j, odd (d j)*d j
    (k = 8 → k ≤ s ∧ 2*(5*h) ≤ h*h + 4*h + k ∧
                   2*(5*h) + 2*s ≤ h*h + 4*h + 3*k) ∧
    (k = 7 ∨ k = 9 → 25 + s ≤ k + 5*h) := by
  intro k d h s
  let y (j : J) := odd (d j)
  let r := A.back y
  have one (j : J) : y j ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  have small (p : P) : r p ≤ 6 := by
    rw [← A.row p]
    exact sum_le_sum fun j _ => (Nat.mul_le_mul_left (A.a p j) (one j)).trans (Nat.mul_one _).le
  have parity (p : P) : r p % 2 = (k + 5*x p)%2 := by
    let z (j : J) := d j / 2
    have e (j : J) : A.a p j * d j = A.a p j * y j + 2*(A.a p j*z j) := by
      have hh : d j = y j + 2*z j := (Nat.mod_add_div (d j) 2).symm
      conv => lhs; rw [hh]
      ring
    have tot : A.back d p = r p + 2*A.back z p := by
      unfold r Plane.back
      simp_rw [e]
      rw [sum_add_distrib, ← mul_sum]
    change A.back (A.read x) p = _ at tot
    rw [second] at tot
    unfold k
    omega
  have total : ∑ p, r p = 5*h := by
    change (∑ p, ∑ j, A.a p j * y j) = 5 * ∑ j, y j
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,A.col]
  have st : ∑ p, x p*r p = s := swap A x y
  have ss : ∑ p, r p * r p ≤ h*h + 4*h := dualMoment A y one
  let tab (p : P) := point_table ⟨x p,Nat.lt_succ_of_le (hx p)⟩
      ⟨r p,Nat.lt_succ_of_le (small p)⟩
  have kt : ∑ p, x p = k := rfl
  constructor
  · intro eight
    have e (p : P) : r p % 2 = x p := by
      have t := parity p
      have b := hx p
      omega
    let g (p : P) := (tab p).1 (e p)
    have h₁ : ∑ p, x p ≤ ∑ p, x p*r p := sum_le_sum (fun p _ => (g p).1)
    have h₂ : (∑ p, 2*r p) ≤ ∑ p, (r p*r p + x p) :=
      sum_le_sum (fun p _ => (g p).2.1)
    have h₃ : (∑ p, (2*r p + 2*(x p*r p))) ≤ ∑ p, (r p*r p + 3*x p) :=
      sum_le_sum (fun p _ => (g p).2.2)
    rw [← mul_sum,total,sum_add_distrib,kt] at h₂
    rw [sum_add_distrib,← mul_sum,← mul_sum,total,st,sum_add_distrib,← mul_sum,kt] at h₃
    rw [kt,st] at h₁
    exact ⟨h₁,h₂.trans (Nat.add_le_add_right ss _),h₃.trans (Nat.add_le_add_right ss _)⟩
  · intro nine
    have e (p : P) : r p % 2 ≠ x p := by
      have t := parity p
      have b := hx p
      omega
    have hm : (∑ p, (1 + x p*r p)) ≤ ∑ p, (x p + r p) :=
      sum_le_sum (fun p _ => (tab p).2 (e p))
    rw [sum_add_distrib,sum_add_distrib,kt,st,total] at hm
    simpa [P] using hm

theorem meets (A : Plane) (x : P → ℕ) (hx : ∀ p, x p ≤ 1) :
    let k := ∑ p, x p
    let size := ∑ j, flag (A.read x j)
    (k = 7 → 23 ≤ size) ∧ (k = 8 → 24 ≤ size) ∧ (k = 9 → 25 ≤ size) := by
  intro k size
  let h := ∑ j, odd (A.read x j)
  obtain ⟨a,b,c,d⟩ := line_counts A x hx
  obtain ⟨e,f⟩ := point_counts A x hx
  refine ⟨?_,?_,?_⟩
  · intro seven
    have ff := f (Or.inl seven)
    unfold k at seven
    rw [seven] at a b c d ff
    omega
  · intro eight
    obtain ⟨e₁,e₂,e₃⟩ := e eight
    unfold k at eight
    rw [eight] at a b c d e₁ e₂ e₃
    by_contra fail
    have gh : h = 3 ∨ h = 4 := by omega
    rcases gh with gh|gh
    · unfold h at gh
      rw [gh] at e₂
      omega
    · unfold h at gh
      rw [gh] at e₃ c
      omega
  · intro nine
    have ff := f (Or.inr nine)
    unfold k at nine
    rw [nine] at a b c d ff
    omega


private theorem support_table : ∀ i : Fin 7, let d := i.val
    3*d ≤ d*d + 2*flag d ∧ 7*d ≤ d*d + 12*flag d := by decide +kernel

theorem pointSupport (A : Plane) (x : P → ℕ) (hx : ∀ p, x p ≤ 1) :
    let k := ∑ p, x p
    let d := A.read x
    let t := ∑ j, flag (d j)
    3*(6*k) ≤ (k+5)*k + 2*t ∧
    7*(6*k) ≤ (k+5)*k + 12*t := by
  intro k d t
  have sq : ∑ j, d j*d j = (k+5)*k := by
    have e (p : P) : x p * A.back d p = (k+5) * x p := by
      unfold d
      rw [second]
      change x p * (k + 5*x p) = (k+5)*x p
      rcases (show x p = 0 ∨ x p = 1 by have := hx p; omega) with f|f <;> simp [f]
    rw [← swap A x d]
    simp_rw [e]
    rw [← mul_sum]
  have total : ∑ j, d j = 6*k := degrees A x
  have sm (j : J) : d j ≤ 5 := by
    rw [← A.col j]
    exact sum_le_sum fun p _ => (Nat.mul_le_mul_left (A.a p j) (hx p)).trans (Nat.mul_one _).le
  let th (j : J) := support_table ⟨d j, by have := sm j; omega⟩
  unfold t
  rw [← sq,← total]
  simp only [mul_sum,← sum_add_distrib]
  exact ⟨sum_le_sum (fun j _ => (th j).1),sum_le_sum (fun j _ => (th j).2)⟩

theorem lineSupport (A : Plane) (y : J → ℕ) (hy : ∀ j, y j ≤ 1) :
    let n := ∑ j, y j
    let r := A.back y
    let v := ∑ p, flag (r p)
    3*(5*n) ≤ n*n + 4*n + 2*v := by
  intro n r v
  have sm (p : P) : r p ≤ 6 := by
    rw [← A.row p]
    exact sum_le_sum fun j _ => (Nat.mul_le_mul_left (A.a p j) (hy j)).trans (Nat.mul_one _).le
  have total : ∑ p, r p = 5*n := by
    change (∑ p, ∑ j, A.a p j * y j) = 5 * ∑ j, y j
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,A.col]
  have h : (∑ p, 3*r p) ≤ ∑ p, (r p*r p + 2*flag (r p)) :=
    sum_le_sum fun p _ => (support_table ⟨r p,Nat.lt_succ_of_le (sm p)⟩).1
  rw [← mul_sum,total,sum_add_distrib,← mul_sum] at h
  exact h.trans (Nat.add_le_add_right (dualMoment A y hy) _)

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



/-!
Removing the prescribed set leaves four column sets.  The bounds
below distinguish ordinary sets from a small family of exceptional
five-column sets.  The second moment of the excess multiplicities
then forces either one fourfold column or three exceptional sets.
The latter possibility is eliminated using the remaining columns.
-/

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

def D : Col := univ.filter (free 23)
def B : Col := {2,4,7,8,12,19,23,24,28}
def K (T : Col) := (univ.filter fun p => ∀ j ∈ T, free p j).erase 10
def bit (T : Col) (j : J) : ℕ := if j ∈ T then 1 else 0
def target (j i : J) : ℕ := if i = j then 4 else if i ∈ D then 1 else 0
def price (T : Col) := 100000 / (K T).card
theorem fixed : B.card = 9 ∧ price B = 16666 := by decide +kernel

theorem total : ∀ j ∈ D, ∑ i, target j i = 27 := by decide +kernel

theorem bit_sum (X : Col) : (∑ i, bit X i) = X.card := by
  simp [bit]

theorem K_insert (X : Col) (j : J) : K (insert j X) = K X ∩ K {j} := by
  ext p
  simp only [K,mem_erase,mem_filter,mem_inter,mem_univ,true_and]
  simp [and_left_comm,and_assoc,and_comm]

theorem K_mono {X Y : Col} (h : X ⊆ Y) : K Y ⊆ K X := by
  intro p hp
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hp).2 j (h hj)⟩⟩

theorem K_positive {X : Col} (h : X ⊆ D) : 0 < (K X).card :=
  card_pos.mpr ⟨23,mem_erase.mpr ⟨by decide,
    mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp (h hj)).2⟩⟩⟩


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

theorem or_digit (x y : ℕ) (c d : Prop) [Decidable c] [Decidable d] :
    ((if c then 1 else 0) + 32*x) ||| ((if d then 1 else 0) + 32*y) =
    (if c ∨ d then 1 else 0) + 32*(x ||| y) := by
  have hc : (if c then 1 else 0 : ℕ) < 32 := by split <;> decide
  have hd : (if d then 1 else 0 : ℕ) < 32 := by split <;> decide
  have he : (if c ∨ d then 1 else 0 : ℕ) < 32 := by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 5
  · rw [low_bit _ _ _ hc hk, low_bit _ _ _ hd hk, low_bit _ _ _ he hk]
    by_cases h : c <;> by_cases h' : d <;> simp [h,h']
  · have hl : 5 ≤ k := by omega
    rw [high_bit _ _ _ hc hl, high_bit _ _ _ hd hl, high_bit _ _ _ he hl,
      Nat.testBit_or]

theorem code_union {n : ℕ} (X Y : Finset (Fin n)) :
    code X ||| code Y = code (X ∪ Y) := by
  unfold code
  induction List.finRange n with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [mem_union] at ih ⊢
    rw [or_digit, ih]

theorem col_inj {X Y : Col} (h : code X = code Y) : X = Y := by
  have he : code (X ∩ Y) = code Y := by
    rw [← code_inter,h,code_inter]
    simp
  have hc : (X ∩ Y).card = Y.card := by rw [← col_size,← col_size,he]
  have hd : X.card = Y.card := by rw [← col_size,← col_size,h]
  have ha : X ∩ Y = X := eq_of_subset_of_card_le (fun _ hx => (mem_inter.mp hx).1) (by omega)
  have hb : X ∩ Y = Y := eq_of_subset_of_card_le (fun _ hx => (mem_inter.mp hx).2) (by omega)
  exact ha.symm.trans hb


def baseFee (n : ℕ) := (1313407113546515968856347810488691459632747115701244033548920604799982916387960343639899096859508330038261853497210733109 >>> (16*n)) % 65536

def regular (n : ℕ) := if n = 5 then 11111 else baseFee n

def otherFee (n : ℕ) := if n = 9 then 20000 else regular n
theorem three_costly : ∀ i j k : Fin 19,
    39277 < baseFee i.val + otherFee j.val + otherFee k.val +
      otherFee (18 - (i.val+j.val+k.val)) := by decide +kernel

def winners : List Col :=
  [{1,2,5,11,17,20,21,26,27},
   {0,4,5,6,14,15,21,26,27},
   {1,6,8,13,15,18,20,26,27},
   {0,6,11,13,18,20,23,26,27},
   {1,5,8,11,13,15,20,21,27},
   {0,5,6,11,15,18,21,23,27},
   {2,11,17,21,27},
   {1,5,17,21,27},
   {5,11,15,21,27},
   {0,6,15,21,27},
   {0,5,14,21,27},
   {1,14,19,21,27},
   {6,13,19,21,27},
   {1,8,13,21,27},
   {0,13,18,20,27},
   {5,12,18,20,27},
   {1,8,18,20,27},
   {8,13,15,20,27},
   {4,11,15,20,27},
   {1,5,11,20,27},
   {1,6,13,18,27},
   {6,11,18,23,27},
   {1,11,18,24,27},
   {0,5,18,23,27},
   {1,7,11,17,27},
   {0,5,12,17,27},
   {4,5,14,15,27},
   {0,14,15,24,27},
   {0,7,13,15,27},
   {2,6,11,15,27},
   {0,6,13,23,27},
   {8,11,18,21,26},
   {2,5,11,21,26},
   {0,7,18,20,26},
   {1,11,17,20,26},
   {0,14,19,20,26},
   {0,6,11,20,26},
   {5,11,19,20,26},
   {4,6,11,18,26},
   {0,11,18,23,26},
   {0,6,14,15,26},
   {1,8,13,15,26},
   {0,5,11,14,17,18,21,24,25},
   {0,14,18,21,25},
   {8,11,17,20,25},
   {1,8,14,20,25},
   {5,11,18,24,25},
   {0,7,11,18,25},
   {0,8,14,17,25},
   {0,11,17,24,25},
   {0,6,17,23,25},
   {0,6,13,19,25},
   {0,1,5,11,13,15,18,21,28},
   {0,5,11,18,21},
   {0,11,15,21,28},
   {0,6,14,19,21},
   {0,8,14,18,20},
   {0,7,11,17,20},
   {1,8,11,15,20},
   {0,5,13,18,28},
   {0,5,14,17,24},
   {0,6,11,17,28},
   {0,6,11,15,23},
   {1,5,11,15,28}]

def tags : List ℕ :=
  [44917272475396385670323282127315252806688,
   44917272474128696423428312512563587842049,
   44917272434832765755248788314970172424224,
   44917313973207633996090920723681151811585,
   43556143007712593168659381381658681802784,
   43556184544821048787054572115161654493185,
   43556143006444981216241554296091443201024,
   43556143006444981216241518267294457790496,
   43556143006444942568394258490915047866368,
   43556143006444942568394222462119069089793,
   43556143006444942531795882219878278496257,
   43556143006484556613053014388675016917024,
   43556143006484556611909316256106098458624,
   43556143006444942530652184088407764369440,
   43556142967149011863616358021185352499201,
   43556142967149011863580617454542573797376,
   43556142967149011863579464534137445023776,
   43556142967147773961356004504967126712320,
   43556142967147773961319147044517215993856,
   43556142967147773923540215181560086790176,
   43556142965881361263388128619689723035680,
   43556184504256229541972299404309956657152,
   43557472193877146179224174967398529499168,
   43556184504256229541972263375511897505793,
   43556142965880162008938213448231300366368,
   43556142965880162008939330340904562065409,
   43556142965880123362271473234940938682368,
   43557472193875908278144377042001184423937,
   43556142965880123361127775102405271617537,
   43556142965880123361090917643021585482752,
   43556184504254991601969871483385457672193,
   1361129508249811001196160687793005133824,
   1361129508248573061156875306418627937280,
   1361129468952642394121013211533034913793,
   1361129468951443139707991528154385612832,
   1361129468991018536519451620737959329793,
   1361129468951404454081763860021868756993,
   1361129468991018535338896028817600544768,
   1361129467684991793892819838800065724416,
   1361171006059860072513848082769624694785,
   1361129467683753892813021913402719600641,
   1361129467683753891669323781931165286432,
   43864564426998057955307178806707486721,
   42535336431174456456139674815784026113,
   42535297132806593787414925455795421184,
   42535297132767909341742849242597163040,
   43864523862140163845147042061203013632,
   42535295866355247972243235035248852993,
   42535295865155994739741115879484555265,
   43864523860940909432089329919860932609,
   42576834240024272180177738034269126657,
   42535295904731389226947482874235846657,
   1393796574948730003531140879648593629151265,
   40566057147342662256966454214657,
   1393796574948728765591064700780171277369345,
   40604433289741064637409759592449,
   1268888541448106403588525260801,
   1267689285854493098461672505345,
   1267650638007197294350395506720,
   1393796574908165184286058570908944945905665,
   1329227995823602679723095911315800065,
   1393796574908163985031608655737454277427201,
   41538374868316399996135725888176129,
   1393796574908163946383761359932276808351776]

theorem tags_eq : winners.map code = tags := by decide +kernel

def fixedCode : ℕ := 1393797945674574213621734609182988759467008
theorem fixedCode_eq : code B = fixedCode := by decide +kernel

def aces : List ℕ :=
  [1267650638007197294350395506720,
   1267689285854493098461672505345,
   1267689285891350558877224535040,
   1268888541448106403588525260801,
   1307264681485397599091568934912,
   1307264682665953191010920039424,
   40564819245083425632390630866945,
   40566057147342662256966454214657,
   40566057147343779150773520171040,
   40604433288560509045522653250560,
   40604433288597366505938206326784,
   40604433289741064637409759592449,
   41538374868316399996135725888176129,
   41538374906964248408834708342833153,
   41538376106218660349653076911587360,
   41538414482359879313334306373369856,
   41538414482359915053900914858393601,
   41538414482361058752034584328667168,
   1329227995784953688729159264372785153,
   1329227995823601499167503991963649024,
   1329227995823602679723095911315800065,
   1329227997022855912225217231711109120,
   1329228035398997130072004654104838176,
   1329228035398997131188898461170795520,
   42535295865117345711889718782664376320,
   42535295865155994739741115879484555265,
   42535295866355247972243235035248852993,
   42535295904731389190090023522795521024,
   42535295904731389191206917329861476384,
   42535295904731389226947482874235846657,
   42535297132767908161187256257053982720,
   42535297132767909341742849242597163040,
   42535297132806593787414925455795421184,
   42535297172381989418283397321957835776,
   42535297172381989419436317728126795776,
   42535336429936515237415596427592073217,
   42535336429975200862490343056576872448,
   42535336431174456456139674815784026113,
   42535336469550596493394842654605312001,
   42535336469550596530288330767664677888,
   42576834239985624332917961653785461760,
   42576834240024272180177738034269126657,
   42576834279599667811082238696410316832,
   42576834279599667811118267527755464704,
   42576834279599667812235160200983609345,
   43864523860902223805861662885781963776,
   43864523860902223842719121171030212609,
   43864523860902261585910418550531555328,
   43864523860940909432089329919860932609,
   43864523862140163845147042061203013632,
   1361129467683753891669323781931165286432,
   1361129467683753892813021913402719600641,
   1361129467683792539479762127757194036224,
   1361129467684991793892819838800065724416,
   1361129467723367935111783520062811406337,
   1361129467723367935147524086671298527232,
   1361129468951404454081763860021868756993,
   1361129468951443139707991528154385612832,
   1361129468952642394121013211533034913793,
   1361129468991018535338896028817600544768,
   1361129468991018536519451620737959329793,
   1361129508248573061156875306418627937280,
   1361129508249811001196160687793005133824,
   1361129508288187142413971447517859020832,
   1361129508288187142414007475215367405568,
   1361129508288187143594563067170118434816,
   1361171006058622132474562703594237198368,
   1361171006058622132475679595202347008001,
   1361171006058622170253458537754379943937,
   1361171006058660819281345963648220135424,
   1361171006059860072513848082769624694785,
   1362458695679538770906993858604276121601,
   1362458695680776709765687618161763943424,
   1362458695719152850983534405584158720001,
   1362458695719152850984687327088732012576,
   1362458695719152851020427894831055896576,
   43556142965880123361090917643021585482752,
   43556142965880123361127775102405271617537,
   43556142965880123362271473234940938682368,
   43556142965880162008938213448231300366368,
   43556142965880162008939330340904562065409,
   43556142965880162008975070908646853443584,
   43556142965881361263352388054145348666368,
   43556142965881361263388128619689723035680,
   43556142965919737404570234841568784678912,
   43556142965919737405749673540814874084352,
   43556142967147773923540215181560086790176,
   43556142967147773923541332074302000857089,
   43556142967147773961319111015754555720704,
   43556142967147773961319147044517215993856,
   43556142967147773961356004504967126712320,
   43556142967149011863579464534137445023776,
   43556142967149011863580617454542573797376,
   43556142967149011863616358021185352499201,
   43556142967187388004797311321559840849920,
   43556142967187388004798464243064413094912,
   43556143006444942530616443520666514228224,
   43556143006444942530652184088407764369440,
   43556143006444942531795882219878278496257,
   43556143006444942568394222462119069089793,
   43556143006444942568394258490915047866368,
   43556143006444981216241518267294457790496,
   43556143006444981216241554296091443201024,
   43556143006444981216242671189898542710784,
   43556143006484556611909316256106098458624,
   43556143006484556613053014388675016917024,
   43556184504254991601933014024068343530496,
   43556184504254991601969871483385457672193,
   43556184504254991603113569617053888806912,
   43556184504255030287559205664470067053568,
   43556184504255030287596099151552334266368,
   43556184504256229541972263375511897505793,
   43556184504256229541972299404309956657152,
   43556184504256229543152854996229275255808,
   43556184504294605683227003652181156954112,
   43556184504294605684370701784751181660160,
   43557472193875908239184889587124705165312,
   43557472193875908240365445179078382452768,
   43557472193875908276963785422383285796864,
   43557472193875908278144377042001184423937,
   43557472193875946924811081226494561746945,
   43557472193875946924812234147964809904128,
   43557472193877146179224174967398529499168,
   43557472193877146180404730560418433466368,
   43557472193915522320441985727124457127968,
   43557472193915522320443138648662349971456,
   1393796574908163946383761359932276808351776,
   1393796574908163946383762476826083874308097,
   1393796574908163985031608655737454277427201,
   1393796574908165184286058570908944945905665,
   1393796574908165184287202269042614417227776,
   1393796574908203560427239560238150745849856,
   1393796574908203560427276417698566296830976,
   1393796574908203560428420115830037851144224,
   1393796574909431596946247514931266228060161,
   1393796574909431635631838002031657494773761,
   1393796574909471211027467753610817143046145,
   1393796574909471211028648345232632992235520,
   1393796574948728765553285768918313628336128,
   1393796574948728765591064700780171277369345,
   1393796574948728804238911996585382065995776,
   1393796574948730003493325018269791507447809,
   1393796616446538814624604573207097346360320,
   1393796616446538814662382388177346920185856,
   1393796616446578428705860552454389512536064,
   1393796616446578428705860588482087018823712,
   1393797904136159731261855331876379926986753,
   1393797904136199345343112428016414006182912,
   1393797904136199345343112464045177739149312,
   1393797904136199345343149321504527065546753]


abbrev RowWord := ℕ × ℕ × ℕ

def encode : List J → List RowWord
  | [] => []
  | j :: l => (code ({j} : Col),code (K {j}),code (j::l).toFinset) :: encode l

def orderAll : List J := [1,2,4,5,6,7,12,13,14,15,17,18,20,21,23,24,25,26,28,0,8,11,19,27]
def keysAll : List RowWord :=
  [(32,1372065753409174349283732001838367745,1438757753445836954579026515488330948281377),
   (1024,1370808243976271244192501026968862753,1438757753445836954579026515488330948281345),
   (1048576,42878282830592267852591564771591201,1438757753445836954579026515488330948280321),
   (33554432,42878321206734665138114482748294176,1438757753445836954579026515488330947231745),
   (1073741824,1372105010964909056225164848354329601,1438757753445836954579026515488330913677313),
   (34359738368,1372065753410344315615890655021137953,1438757753445836954579026515488329839935489),
   (1152921504606846976,1372105049341050310929377570614968353,1438757753445836954579026515488295480197121),
   (36893488147419103232,1372065713796302016854285127693370401,1438757753445836954579025362566790873350145),
   (1180591620717411303424,1370808244014919055747739593870443553,1438757753445836954578988469078643454246913),
   (37778931862957161709568,1370808204400875614404892006223479840,1438757753445836954577807877457926042943489),
   (38685626227668133590597632,42878322443465742863313486700642337,1438757753445836954540028945594968881233921),
   (1237940039285380274899124224,1372105050540303543431532974829470753,1438757753445836915854402717926835290636289),
   (1267650600228229401496703205376,1372065753371697612018183963723990048,1438757753445835677914363432546560391512065),
   (40564819207303340847894502572032,1370808242777015651696089707182064641,1438757753444568027314135203145063688306689),
   (41538374868278621028243970633760768,42878322444636926608524474787562529,1438757753404003208106831862297169185734657),
   (1329227995784915872903807060280344576,1372105050577781423278284593610916897,1438757711865628339828210834053198551973889),
   (42535295865117307932921825928971026432,1372106318229590578480223323607269376,1438756382637632554912337930246138271629313),
   (1361129467683753853853498429727072845824,1372106318229590578480187004257600545,1438713847341767437604405008420209300602881),
   (1393796574908163946345982392040522594123776,1372106277337636951083528532010239009,1437352717874083683750551509990482227757057),
   (1,1372105050578952571318958869709882400,43556142965919737404569117949959633633281),
   (1099511627776,1370808244013747945753440885979218977,43556142965919737404569117949959633633280),
   (36028797018963968,42878322405989079348747030225781761,43556142965919737404569117948860122005504),
   (39614081257132168796771975168,1372065752172443235853995119845868577,43556142965919737404569081920063103041536),
   (43556142965880123323311949751266331066368,1372106318229589359806164157152134177,43556142965880123323311949751266331066368)]

theorem keys_ok : encode orderAll = keysAll := by decide +kernel
theorem order_ok : ∀ j ∈ D, j ∈ orderAll := by decide +kernel

theorem sizeD : D.card = 24 := by decide +kernel
theorem col_bound (T : Col) (h : T ⊆ D) : T.card ≤ 24 :=
  (card_le_card h).trans sizeD.le

theorem row_bound (T : Col) : (K T).card ≤ 24 := by
  have he : (univ.erase (10 : P)).card = 24 := by decide +kernel
  exact (card_le_card (show K T ⊆ univ.erase 10 from fun i hi =>
    mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ i⟩)).trans he.le

def ace (T : Col) : Prop :=
  T.card = 5 ∧ price T = 10000 ∧ code T ∈ aces

def charged (T : Col) : Prop :=
  baseFee T.card ≤ price T ∧ (regular T.card ≤ price T ∨ ace T) ∧
  (otherFee T.card ≤ price T ∨ 1 < (B ∩ T).card ∨ code T ∈ tags)

def initialRows : ℕ := 1372106318229590578480223323608351777
theorem initial_ok : code (∅ : Col) = 0 ∧ code (K ∅) = initialRows := by decide +kernel


private theorem oddSizes : ∀ i : Fin 26, ∀ j : Fin 31, let k := i.val
    let n := j.val
    0 < k → 0 < n →
    3*(6*k) ≤ (k+5)*k + 2*(30-n) →
    5*(6*k) ≤ (k+5)*k + 6*(30-n) →
    7*(6*k) ≤ (k+5)*k + 12*(30-n) →
    3*(5*n) ≤ n*n + 4*n + 2*(25-k) →
    (k = 7 → n ≤ 7) → (k = 8 → n ≤ 6) → (k = 9 → n ≤ 5) →
    baseFee n ≤ 100000/k := by decide +kernel

open OddLines in
theorem planePrice (A : Plane) (R : Row) (T : Col) (hr : 0 < R.card) (ht : 0 < T.card)
    (miss : ∀ p ∈ R, ∀ j ∈ T, A.a p j = 0) :
    baseFee T.card ≤ 100000/R.card := by
  have rm : R.card ≤ 25 := by simpa [P] using card_le_univ R
  have tm : T.card ≤ 30 := by simpa [J] using card_le_univ T
  have aa := (line_counts A (mark R) (mark_le R)).1
  obtain ⟨a,b⟩ := pointSupport A (mark R) (mark_le R)
  have c := lineSupport A (mark T) (mark_le T)
  obtain ⟨d,e,f⟩ := meets A (mark R) (mark_le R)
  obtain ⟨g,h⟩ := avoid A R T miss
  rw [mark_sum] at a b c aa d e f
  refine oddSizes ⟨R.card,Nat.lt_succ_of_le rm⟩ ⟨T.card,Nat.lt_succ_of_le tm⟩ hr ht ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only
  · omega
  · omega
  · omega
  · omega
  · intro j; have := d j; omega
  · intro j; have := e j; omega
  · intro j; have := f j; omega

def incidence (p : P) (j : J) : ℕ := if free p j then 0 else 1

def geometricPlane : OddLines.Plane where
  a := incidence
  col := by decide +kernel
  row := by decide +kernel
  points := by decide +kernel
  lines := by decide +kernel

theorem geometry (T : Col) (hT : T.Nonempty) (ht : T ⊆ D) :
    baseFee T.card ≤ price T := by
  apply planePrice geometricPlane (K T) T (K_positive ht) (card_pos.mpr hT)
  intro p hp j hj
  have h := (mem_filter.mp (mem_erase.mp hp).2).2 j hj
  change incidence p j = 0
  simp [incidence,h]



/- Find exceptional sets with given width and height threshold. -/
def seek (test : ℕ → Bool) (n h : ℕ) : List RowWord → ℕ → ℕ → Bool
  | [], x, y => if x%31 = n ∧ h ≤ y%31 then test x else true
  | w :: l, x, y =>
    if h ≤ y%31 ∧ n ≤ (x ||| w.2.2)%31 then
      if x%31 = n then test x
      else seek test n h l x y && seek test n h l (x ||| w.1) (y &&& w.2.1)
    else true

theorem seek_sound (test : ℕ → Bool) (n h : ℕ)
    (T : Col) (hn : T.card = n) (ht : h ≤ (K T).card)
    (l : List J) (X : Col) (hx : X ⊆ T)
    (hl : ∀ i ∈ T, i ∉ X → i ∈ l)
    (hc : seek test n h (encode l) (code X) (code (K X)) = true) :
    test (code T) = true := by
  induction l generalizing X with
  | nil =>
    have he : X = T := by
      exact Subset.antisymm hx (fun i hi =>
        Classical.byContradiction fun hn => List.not_mem_nil (hl i hi hn))
    subst X
    rw [encode,seek,col_size,row_size,ite_eq_left (And.intro hn ht)] at hc
    exact hc
  | cons j l ih =>
    have hu : T ⊆ X ∪ (j::l).toFinset := by
      intro i hi
      by_cases hm : i ∈ X
      · exact mem_union_left _ hm
      · exact mem_union_right _ (List.mem_toFinset.mpr (hl i hi hm))
    have kr : (K T).card ≤ (K X).card := card_le_card (K_mono (X:=X) (Y:=T) hx)
    have hw : h ≤ (K X).card ∧ n ≤ (X ∪ (j::l).toFinset).card :=
      ⟨ht.trans kr,hn.ge.trans (card_le_card hu)⟩
    rw [encode,seek] at hc
    change (if h ≤ code (K X)%31 ∧ n ≤ (code X ||| code (j::l).toFinset)%31 then
        if code X%31 = n then test (code X)
        else seek test n h (encode l) (code X) (code (K X)) &&
          seek test n h (encode l) (code X ||| code ({j} : Col)) (code (K X) &&& code (K {j}))
        else true) = true at hc
    rw [code_union,col_size,row_size,ite_eq_left hw,col_size] at hc
    split at hc
    next he =>
      have heq : X = T := eq_of_subset_of_card_le hx (hn.le.trans he.ge)
      rwa [heq] at hc
    next _ =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨ha,hb⟩ := hc
      by_cases hj : j ∈ T
      · have hi : X ∪ {j} = insert j X := by ext; simp
        rw [code_union,hi,code_inter,← K_insert] at hb
        refine ih _ (insert_subset hj hx) ?_ hb
        intro i hi hn
        have hne : i ≠ j := fun h => hn (mem_insert.mpr (.inl h))
        exact (List.mem_cons.mp (hl i hi (fun h => hn (mem_insert_of_mem h)))).resolve_left hne
      · refine ih _ hx ?_ ha
        intro i hi hn
        exact (List.mem_cons.mp (hl i hi hn)).resolve_left (fun h => hj (h ▸ hi))


def hitFive (x : ℕ) := decide (x ∈ aces ∧
  (1 < ((fixedCode &&& x)%31) ∨ x ∈ tags))

def firstWord : RowWord := (32,1372065753409174349283732001838367745,1438757753445836954579026515488330948281377)
def otherKeys := keysAll.drop 1

theorem first_keys : keysAll = firstWord :: otherKeys := by decide +kernel

theorem left_ok : seek hitFive 5 10 otherKeys 0 initialRows = true := by decide +kernel

theorem right_ok : seek hitFive 5 10 otherKeys (0 ||| firstWord.1)
    (initialRows &&& firstWord.2.1) = true := by decide +kernel

theorem join_first (t : ℕ → Bool) (w : RowWord) (l : List RowWord) (y : ℕ)
    (hl : seek t 5 10 l 0 y = true)
    (hr : seek t 5 10 l (0 ||| w.1) (y &&& w.2.1) = true) :
    seek t 5 10 (w::l) 0 y = true := by
  rw [seek]
  split
  · simp only [ite_eq_right (by decide : ¬ 0%31 = 5),hl,hr,Bool.true_and]
  · rfl

theorem verified_five : seek hitFive 5 10 keysAll 0 initialRows = true := by
  rw [first_keys]
  exact join_first hitFive firstWord otherKeys initialRows left_ok right_ok

theorem fives (T : Col) (hD : T ⊆ D) (hw : T.card = 5) (hh : 10 ≤ (K T).card) :
    code T ∈ aces ∧ (1 < (B ∩ T).card ∨ code T ∈ tags) := by
  have hc : seek hitFive 5 10 (encode orderAll) (code (∅ : Col)) (code (K ∅)) = true := by
    rw [keys_ok,initial_ok.1,initial_ok.2]
    exact verified_five
  have ht := seek_sound hitFive 5 10 T hw hh orderAll ∅ (empty_subset _)
    (fun i hi _ => order_ok _ (hD hi)) hc
  simp only [hitFive,decide_eq_true_eq,← fixedCode_eq,code_inter,col_size] at ht
  exact ht


def tailOrder : List J := [1,5,6,13,14,15,17,18,20,21,25,26,0,11,27]
def keysNine : List RowWord :=
  [(32,1372065753409174349283732001838367745,44959807771262740957291906305342188814369),
   (33554432,42878321206734665138114482748294176,44959807771262740957291906305342188814337),
   (1073741824,1372105010964909056225164848354329601,44959807771262740957291906305342155259905),
   (36893488147419103232,1372065713796302016854285127693370401,44959807771262740957291906305341081518081),
   (1180591620717411303424,1370808244014919055747739593870443553,44959807771262740957255012817193662414849),
   (37778931862957161709568,1370808204400875614404892006223479840,44959807771262740956074421196476251111425),
   (38685626227668133590597632,42878322443465742863313486700642337,44959807771262740918295489333519089401857),
   (1237940039285380274899124224,1372105050540303543431532974829470753,44959807771262702232669261665385498804225),
   (1267650600228229401496703205376,1372065753371697612018183963723990048,44959807771261464292629976285110599680001),
   (40564819207303340847894502572032,1370808242777015651696089707182064641,44959807769993813692401746883613896474625),
   (42535295865117307932921825928971026432,1372106318229590578480223323607269376,44959807729428994485098406035719393902593),
   (1361129467683753853853498429727072845824,1372106318229590578480187004257600545,44917272433563877177165484209790422876161),
   (1,1372105050578952571318958869709882400,43556142965880123323311985780063350030337),
   (36028797018963968,42878322405989079348747030225781761,43556142965880123323311985780063350030336),
   (43556142965880123323311949751266331066368,1372106318229589359806164157152134177,43556142965880123323311949751266331066368)]

theorem nine_keys : encode tailOrder = keysNine := by decide +kernel
theorem tail_all : ∀ i ∈ D, i ∉ B → i ∈ tailOrder := by decide +kernel

def hitNine (x : ℕ) := decide (x ∈ tags)
def initial (S : Col) := seek hitNine 9 6 keysNine (code S) (code (K S))

theorem root0 : initial ∅ = true := by decide +kernel
theorem root1 : initial {2} = true := by decide +kernel
theorem root2 : initial {4} = true := by decide +kernel
theorem root3 : initial {7} = true := by decide +kernel
theorem root4 : initial {8} = true := by decide +kernel
theorem root5 : initial {12} = true := by decide +kernel
theorem root6 : initial {19} = true := by decide +kernel
theorem root7 : initial {23} = true := by decide +kernel
theorem root8 : initial {24} = true := by decide +kernel
theorem root9 : initial {28} = true := by decide +kernel

theorem one_mark (j : J) (hj : j ∈ B) : initial {j} = true := by
  have he : j = 2 ∨ j = 4 ∨ j = 7 ∨ j = 8 ∨ j = 12 ∨ j = 19 ∨ j = 23 ∨ j = 24 ∨ j = 28 := by
    simpa [B] using hj
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9


theorem nines (T : Col) (hD : T ⊆ D) (hw : T.card = 9)
    (hh : 6 ≤ (K T).card) (hn : (B ∩ T).card ≤ 1) : code T ∈ tags := by
  have hs : initial (B ∩ T) = true := by
    by_cases h : (B ∩ T).Nonempty
    · obtain ⟨i,hi⟩ := h
      have he : B ∩ T = {i} := Subset.antisymm
        (fun v hv => mem_singleton.mpr (card_le_one.mp hn v hv i hi))
        (singleton_subset_iff.mpr hi)
      rw [he]
      exact one_mark i (mem_inter.mp hi).1
    · rw [eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x,hx⟩)]
      exact root0
  have hl (i : J) (hi : i ∈ T) (hn : i ∉ B ∩ T) : i ∈ tailOrder :=
    tail_all i (hD hi) (fun h => hn (mem_inter.mpr ⟨h,hi⟩))
  unfold initial at hs
  rw [← nine_keys] at hs
  have hc := seek_sound hitNine 9 6 T hw hh tailOrder (B ∩ T)
    (fun _ h => (mem_inter.mp h).2) hl hs
  exact of_decide_eq_true hc


theorem five_price : ∀ i : Fin 25, baseFee 5 ≤ 100000/i.val →
    100000/i.val < 11111 → i.val = 10 ∧ 100000/i.val = 10000 := by decide +kernel

theorem nine_price : ∀ i : Fin 25, baseFee 9 ≤ 100000/i.val →
    100000/i.val < 20000 → i.val = 6 := by decide +kernel

theorem at_five (n : ℕ) (hn : n ≤ 24) (hl : baseFee 5 ≤ 100000/n)
    (hu : 100000/n < 11111) : n = 10 ∧ 100000/n = 10000 :=
  five_price ⟨n,Nat.lt_succ_of_le hn⟩ hl hu

theorem at_nine (n : ℕ) (hn : n ≤ 24) (hl : baseFee 9 ≤ 100000/n)
    (hu : 100000/n < 20000) : n = 6 := nine_price ⟨n,Nat.lt_succ_of_le hn⟩ hl hu

theorem limits (T : Col) (hT : T.Nonempty) (ht : T ⊆ D) : charged T := by
  have hg := geometry T hT ht
  have ha : regular T.card ≤ price T ∨ ace T := by
    by_cases hw : T.card = 5
    · rw [regular,ite_eq_left hw]
      by_cases hl : 11111 ≤ price T
      · exact .inl hl
      have hu := Nat.lt_of_not_ge hl
      rw [hw] at hg
      obtain ⟨hh,hp⟩ := at_five (K T).card (row_bound T) hg hu
      exact .inr ⟨hw,hp,(fives T ht hw hh.ge).1⟩
    · rw [regular,ite_eq_right hw]
      exact .inl hg
  refine ⟨hg,ha,?_⟩
  by_cases hw : T.card = 9
  · rw [otherFee,ite_eq_left hw]
    by_cases hl : 20000 ≤ price T
    · exact .inl hl
    have hu := Nat.lt_of_not_ge hl
    rw [hw] at hg
    have hh := at_nine (K T).card (row_bound T) hg hu
    by_cases hm : (B ∩ T).card ≤ 1
    · exact .inr (.inr (nines T ht hw hh.ge hm))
    · exact .inr (.inl (Nat.lt_of_not_ge hm))
  · rw [otherFee,ite_eq_right hw]
    rcases ha with hl | hu
    · exact .inl hl
    · rw [hu.1] at hg
      have hh := at_five (K T).card (row_bound T) hg (show price T < 11111 by rw [hu.2.1]; decide)
      exact .inr (fives T ht hu.1 hh.1.ge).2

def surcharge (e v : ℕ) : ℕ :=
  29*((5369000*(24+e))^2 / (1250000*(120000+10000*e+20000*v+27*(24+e)^2)))

def budget (e v p : ℕ) : Prop := 100*(16666+p) + surcharge e v ≤ 6988540
instance (e v p : ℕ) : Decidable (budget e v p) := by
  unfold budget
  infer_instance

theorem cheaper {e v u p q : ℕ} (h : budget e v p) (hu : v ≤ u) (hq : q ≤ p) :
    budget e u q := by
  unfold budget at h ⊢
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left 100 (Nat.add_le_add (le_refl 16666) hq)) ?_) h
  unfold surcharge
  apply Nat.mul_le_mul_left
  have hd : 1250000*(120000+10000*e+20000*v+27*(24+e)^2) ≤
      1250000*(120000+10000*e+20000*u+27*(24+e)^2) := by omega
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  exact le_trans (Nat.mul_le_mul_left _ hd) (Nat.div_mul_le_self _ _)

def peak (e : ℕ) := if e % 3 = 0 then 3*e else 3*e-2

/- Minimum sums at fixed total width.  The second table applies
   when neither set is an exceptional set of five columns. -/
def two (n : ℕ) := (29132930528172544096768662018636720293923987207407094711696063614016199555893389511848765612219914603839088703077261422692755389183586900324865949642759207452303690950865423952023918288267002261707974312499410276266692560115733215194916129684626015338 >>> (17*n)) % 131072

def twoPlain (n : ℕ) := (29132930528172544096768662018636720293923987207407094711696063614016199555893389511848765612219914632251096245050805310072862835866888916830251211145529530980099715402095108645217383141916061740178359047671803979310037771049007499225372817667741385834 >>> (17*n)) % 131072


theorem pair_bounds : ∀ i j : Fin 25,
    two (i.val+j.val) ≤ baseFee i.val + baseFee j.val ∧
    twoPlain (i.val+j.val) ≤ regular i.val + regular j.val := by decide +kernel

theorem possible : ∀ i j : Fin 49, 15 ≤ i.val+j.val →
    let e := i.val+j.val-15
    let p := two i.val + two j.val
    budget e (peak e) p →
      3 ≤ e ∧ e ≤ 6 ∧ ¬ budget e (peak e-2) p ∧
        (e = 3 ∨ ¬ budget e (peak e) (two i.val + twoPlain j.val)) := by
  decide +kernel

theorem costs {i j e v p : ℕ} (hi : i ≤ 48) (hj : j ≤ 48)
    (hs : i+j = 15+e) (hv : v = peak e ∨ v+2 ≤ peak e)
    (hp : budget e v p) (hl : two i + two j ≤ p) :
    3 ≤ e ∧ e ≤ 6 ∧ v = peak e ∧ (e = 3 ∨ p < two i + twoPlain j) := by
  have hh : v ≤ peak e := by omega
  have he := possible ⟨i,by omega⟩ ⟨j,by omega⟩ (by change 15 ≤ i+j; omega)
  change budget (i+j-15) (peak (i+j-15)) (two i+two j) →
      3 ≤ i+j-15 ∧ i+j-15 ≤ 6 ∧ ¬ budget (i+j-15) (peak (i+j-15)-2) (two i+two j) ∧
      (i+j-15 = 3 ∨ ¬ budget (i+j-15) (peak (i+j-15)) (two i+twoPlain j)) at he
  rw [show i+j-15=e by omega] at he
  obtain ⟨ha,hb,hc,hd⟩ := he (cheaper hp hh hl)
  refine ⟨ha,hb,?_,?_⟩
  · rcases hv with h|h
    · exact h
    · exact (hc (cheaper hp (by omega) hl)).elim
  · exact hd.imp_right (fun hn => Nat.lt_of_not_ge (fun h => hn (cheaper hp hh h)))


/- With three exceptional sets fixed, each of the remaining columns
   must be used by the last set. Using another column is optional,
   but the set of repeated columns must have size at most two. -/
def sparse (n h : ℕ) :=
  (n = 4 → h ≤ 10) ∧ (n = 5 → h ≤ 9) ∧ (n = 6 → h ≤ 7)
instance (n h : ℕ) : Decidable (sparse n h) := by
  unfold sparse
  infer_instance

def extendLast (u : ℕ) : List RowWord → ℕ → ℕ → ℕ → Bool
  | [], x, y, _ => decide (sparse (x%31) (y%31))
  | w :: l, x, y, r =>
    let s := u &&& w.1
    let t := r ||| s
    (if s%31 = 1 then extendLast u l x y r else true) &&
    (if t%31 ≤ 2 then extendLast u l (x ||| w.1) (y &&& w.2.1) t else true)

def center : ℕ := 1393797945674574213621734609182988759467008
theorem center_eq : code B = center := by decide +kernel

def triple (u r y z : ℕ) :=
  let t := r ||| (u &&& z)
  if y ≤ z ∧ t%31 ≤ 2 then extendLast (u ||| z) keysAll 0 initialRows t
  else true

def paired (x y : ℕ) :=
  let u := center ||| x
  let r := (center &&& x) ||| (u &&& y)
  if x ≤ y ∧ r%31 ≤ 2 then aces.all (triple (u ||| y) r y)
  else true

def chooseFirst (x : ℕ) := aces.all (paired x)


def block0 := (aces.drop 0).take 2
theorem block0_ok : block0.all chooseFirst = true := by decide +kernel

def block1 := (aces.drop 2).take 3
theorem block1_ok : block1.all chooseFirst = true := by decide +kernel

def block2 := (aces.drop 5).take 3
theorem block2_ok : block2.all chooseFirst = true := by decide +kernel

def block3 := (aces.drop 8).take 6
theorem block3_ok : block3.all chooseFirst = true := by decide +kernel

def block4 := (aces.drop 14).take 8
theorem block4_ok : block4.all chooseFirst = true := by decide +kernel

def block5 := (aces.drop 22).take 3
theorem block5_ok : block5.all chooseFirst = true := by decide +kernel

def block6 := (aces.drop 25).take 1
theorem block6_ok : block6.all chooseFirst = true := by decide +kernel

def block7 := (aces.drop 26).take 3
theorem block7_ok : block7.all chooseFirst = true := by decide +kernel

def block8 := (aces.drop 29).take 2
theorem block8_ok : block8.all chooseFirst = true := by decide +kernel

def block9 := (aces.drop 31).take 1
theorem block9_ok : block9.all chooseFirst = true := by decide +kernel

def block10 := (aces.drop 32).take 4
theorem block10_ok : block10.all chooseFirst = true := by decide +kernel

def block11 := (aces.drop 36).take 1
theorem block11_ok : block11.all chooseFirst = true := by decide +kernel

def block12 := (aces.drop 37).take 2
theorem block12_ok : block12.all chooseFirst = true := by decide +kernel

def block13 := (aces.drop 39).take 7
theorem block13_ok : block13.all chooseFirst = true := by decide +kernel

def block14 := (aces.drop 46).take 4
theorem block14_ok : block14.all chooseFirst = true := by decide +kernel

def block15 := (aces.drop 50).take 3
theorem block15_ok : block15.all chooseFirst = true := by decide +kernel

def block16 := (aces.drop 53).take 4
theorem block16_ok : block16.all chooseFirst = true := by decide +kernel

def block17 := (aces.drop 57).take 3
theorem block17_ok : block17.all chooseFirst = true := by decide +kernel

def block18 := (aces.drop 60).take 7
theorem block18_ok : block18.all chooseFirst = true := by decide +kernel

def block19 := (aces.drop 67).take 12
theorem block19_ok : block19.all chooseFirst = true := by decide +kernel

def block20 := (aces.drop 79).take 20
theorem block20_ok : block20.all chooseFirst = true := by decide +kernel

def block21 := (aces.drop 99).take 51
theorem block21_ok : block21.all chooseFirst = true := by decide +kernel

theorem triples_done : aces.all chooseFirst = true := by
  have he : aces = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 := by decide +kernel
  rw [he]
  simp only [List.all_append,Bool.and_true,
    block0_ok,
    block1_ok,
    block2_ok,
    block3_ok,
    block4_ok,
    block5_ok,
    block6_ok,
    block7_ok,
    block8_ok,
    block9_ok,
    block10_ok,
    block11_ok,
    block12_ok,
    block13_ok,
    block14_ok,
    block15_ok,
    block16_ok,
    block17_ok,
    block18_ok,
    block19_ok,
    block20_ok,
    block21_ok]


theorem extend_sound (U Q d : Col) (hq : Q.card ≤ 2)
    (hcov : D ⊆ U ∪ d) (ho : U ∩ d ⊆ Q)
    (l : List J) (X R : Col) (hx : X ⊆ d) (hr : R ⊆ Q)
    (hl : ∀ i ∈ d, i ∉ X → i ∈ l)
    (hdom : ∀ i ∈ l, i ∈ D)
    (hc : extendLast (code U) (encode l) (code X) (code (K X)) (code R) = true) :
    sparse d.card (K d).card := by
  induction l generalizing X R with
  | nil =>
    have he : X = d := by
      exact Subset.antisymm hx (fun i hi =>
        Classical.byContradiction fun hn => List.not_mem_nil (hl i hi hn))
    subst X
    rw [encode,extendLast,col_size,row_size] at hc
    exact of_decide_eq_true hc
  | cons j l ih =>
    have hd : ∀ i ∈ l, i ∈ D := fun i hi => hdom i (List.mem_cons_of_mem _ hi)
    rw [encode,extendLast,Bool.and_eq_true] at hc
    obtain ⟨ha,hb⟩ := hc
    by_cases hj : j ∈ d
    · have hq' : R ∪ (U ∩ {j}) ⊆ Q := by
        intro i hi
        rcases mem_union.mp hi with h|h
        · exact hr h
        · obtain ⟨hu,he⟩ := mem_inter.mp h
          exact ho (mem_inter.mpr ⟨hu,(mem_singleton.mp he).symm ▸ hj⟩)
      change (if (code R ||| (code U &&& code ({j} : Col)))%31 ≤ 2 then
          extendLast (code U) (encode l) (code X ||| code ({j} : Col))
          (code (K X) &&& code (K {j})) (code R ||| (code U &&& code ({j} : Col)))
          else true) = true at hb
      have hi : X ∪ {j} = insert j X := by ext; simp
      rw [code_inter,code_union,col_size,ite_eq_left ((card_le_card hq').trans hq),
        code_union,hi,code_inter,← K_insert] at hb
      refine ih _ _ (insert_subset hj hx) hq' ?_ hd hb
      intro i hi hn
      have hne : i ≠ j := fun h => hn (mem_insert.mpr (.inl h))
      exact (List.mem_cons.mp (hl i hi (fun h => hn (mem_insert_of_mem h)))).resolve_left hne
    · have hm := mem_union.mp (hcov (hdom j (List.mem_cons_self ..)))
      have hu := hm.resolve_right hj
      have he : U ∩ {j} = {j} := Subset.antisymm (fun _ hx => (mem_inter.mp hx).2)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu,mem_singleton_self _⟩))
      change (if (code U &&& code ({j} : Col))%31 = 1 then
        extendLast (code U) (encode l) (code X) (code (K X)) (code R)
        else true) = true at ha
      rw [code_inter,col_size,he,card_singleton,ite_eq_left rfl] at ha
      refine ih _ _ hx hr ?_ hd ha
      intro i hi hn
      exact (List.mem_cons.mp (hl i hi hn)).resolve_left (fun h => hj (h ▸ hi))


def seen2 (a b : Col) := B ∪ a ∪ b
def seen3 (a b c : Col) := seen2 a b ∪ c
def overlap2 (a b : Col) := (B ∩ a) ∪ ((B ∪ a) ∩ b)
def overlap3 (a b c : Col) := overlap2 a b ∪ (seen2 a b ∩ c)

theorem overlap_test (a b c : Col) (i : J) :
    (i ∈ seen3 a b c ↔ 1 ≤ bit B i + bit a i + bit b i + bit c i) ∧
    (i ∈ overlap3 a b c ↔ 2 ≤ bit B i + bit a i + bit b i + bit c i) := by
  by_cases h : i ∈ B <;> by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    by_cases hc : i ∈ c <;> simp [seen3,seen2,overlap3,overlap2,bit,h,ha,hb,hc]

def hits (a b c d : Col) (i : J) :=
  bit B i + bit a i + bit b i + bit c i + bit d i

def covers (Q a b c d : Col) :=
  (∀ i ∈ D, 1 ≤ hits a b c d i) ∧ (∀ i, 2 ≤ hits a b c d i → i ∈ Q)

theorem triple_sound (check : aces.all chooseFirst = true)
    (Q a b c d : Col) (hq : Q.card ≤ 2) (hd : d ⊆ D)
    (hab : code a ≤ code b) (hbc : code b ≤ code c)
    (ha : ace a) (hb : ace b) (hc : ace c) (h : covers Q a b c d) :
    sparse d.card (K d).card := by
  have ho : overlap3 a b c ⊆ Q := by
    intro i hi
    have hu := (overlap_test a b c i).2.mp hi
    apply h.2 i
    unfold hits
    omega
  have h₂ : (overlap2 a b).card ≤ 2 :=
    (card_le_card (show overlap2 a b ⊆ Q from fun _ hi => ho (mem_union_left _ hi))).trans hq
  have h₃ := (card_le_card ho).trans hq
  have hy : D ⊆ seen3 a b c ∪ d := by
    intro i hi
    by_cases hn : i ∈ d
    · exact mem_union_right _ hn
    · have hp := h.1 i hi
      simp only [hits,show bit d i = 0 by simp [bit,hn],add_zero] at hp
      exact mem_union_left _ ((overlap_test _ _ _ _).1.mpr hp)
  have hz : seen3 a b c ∩ d ⊆ Q := by
    intro i hi
    obtain ⟨hu,hr⟩ := mem_inter.mp hi
    have hp := (overlap_test a b c i).1.mp hu
    apply h.2 i
    unfold hits
    rw [show bit d i = 1 by simp [bit,hr]]
    omega
  have h₁ := List.all_eq_true.mp check _ ha.2.2
  unfold chooseFirst at h₁
  have hpair := List.all_eq_true.mp h₁ _ hb.2.2
  have hp : paired (code a) (code b) =
      aces.all (triple (code (seen2 a b)) (code (overlap2 a b)) (code b)) := by
    simp only [paired,← center_eq,code_union,code_inter,col_size,seen2,overlap2] 
    exact ite_eq_left (And.intro hab h₂)
  rw [hp] at hpair
  have ht := List.all_eq_true.mp hpair _ hc.2.2
  have hh : triple (code (seen2 a b)) (code (overlap2 a b)) (code b) (code c) =
      extendLast (code (seen3 a b c)) keysAll 0 initialRows (code (overlap3 a b c)) := by
    simp only [triple,code_union,code_inter,col_size,seen3,overlap3]
    exact ite_eq_left (And.intro hbc h₃)
  rw [hh] at ht
  have hs : ∀ i ∈ orderAll, i ∈ D := by decide +kernel
  refine extend_sound (seen3 a b c) Q d hq hy hz orderAll ∅ (overlap3 a b c)
    (empty_subset _) ho (fun i hi _ => order_ok _ (hd hi)) hs ?_
  rw [keys_ok,initial_ok.1,initial_ok.2]
  exact ht


theorem sorted_sound (check : aces.all chooseFirst = true)
    (Q a b c d : Col) (hq : Q.card ≤ 2) (hd : d ⊆ D)
    (ha : ace a) (hb : ace b) (hc : ace c) (h : covers Q a b c d) :
    sparse d.card (K d).card := by
  rcases Nat.le_total (code a) (code b) with ab|ba
  · rcases Nat.le_total (code b) (code c) with bc|cb
    · exact triple_sound check Q a b c d hq hd ab bc ha hb hc h
    · rcases Nat.le_total (code a) (code c) with ac|ca
      · have hh : hits a c b d = hits a b c d := by
          funext i; unfold hits; ac_rfl
        apply triple_sound check Q a c b d hq hd ac cb ha hc hb
        unfold covers; rw [hh]; exact h
      · have hh : hits c a b d = hits a b c d := by
          funext i; unfold hits; ac_rfl
        apply triple_sound check Q c a b d hq hd ca ab hc ha hb
        unfold covers; rw [hh]; exact h
  · rcases Nat.le_total (code a) (code c) with ac|ca
    · have hh : hits b a c d = hits a b c d := by
        funext i; unfold hits; ac_rfl
      apply triple_sound check Q b a c d hq hd ba ac hb ha hc
      unfold covers; rw [hh]; exact h
    · rcases Nat.le_total (code b) (code c) with bc|cb
      · have hh : hits b c a d = hits a b c d := by
          funext i; unfold hits; ac_rfl
        apply triple_sound check Q b c a d hq hd bc ca hb hc ha
        unfold covers; rw [hh]; exact h
      · have hh : hits c b a d = hits a b c d := by
          funext i; unfold hits; ac_rfl
        apply triple_sound check Q c b a d hq hd cb ba hc hb ha
        unfold covers; rw [hh]; exact h


theorem last_price : ∀ i j : Fin 25, 4 ≤ i.val → i.val ≤ 6 → 0 < j.val →
    sparse i.val j.val → ¬ budget i.val (peak i.val) (30000+100000/j.val) := by
  decide +kernel

theorem last_price_nat (i j : ℕ) (hi : i ≤ 24) (hj : j ≤ 24)
    (lo : 4 ≤ i) (hu : i ≤ 6) (hp : 0 < j) (hs : sparse i j) :
    ¬ budget i (peak i) (30000+100000/j) :=
  last_price ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ lo hu hp hs

theorem no_three (check : aces.all chooseFirst = true)
    (Q a b c d : Col) (hq : Q.card ≤ 2) (hd : d ⊆ D)
    (ha : ace a) (hb : ace b) (hc : ace c) (h : covers Q a b c d)
    (e : ℕ) (lo : 4 ≤ e) (hi : e ≤ 6)
    (hs : a.card + b.card + c.card + d.card = 15 + e)
    (hp : budget e (peak e) (price a + price b + price c + price d)) :
    False := by
  have ht := sorted_sound check Q a b c d hq hd ha hb hc h
  rw [ha.1,hb.1,hc.1] at hs
  have hw : e = d.card := by omega
  subst e
  rw [ha.2.1,hb.2.1,hc.2.1] at hp
  exact last_price_nat d.card (K d).card (col_bound d hd) (row_bound d)
    lo hi (K_positive (X:=d) hd) ht hp


def mult (L : List Col) (j : J) := L.countP fun T => j ∈ T

theorem mult_cons (X : Col) (L : List Col) (j : J) :
    mult (X :: L) j = bit X j + mult L j := by
  by_cases h : j ∈ X <;> simp [mult,bit,h,Nat.add_comm]

theorem mult_zero (L : List Col) (j : J) (h : ∀ T ∈ L, j ∉ T) : mult L j = 0 := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    rw [mult_cons,ih (fun T ht => h T (List.mem_cons_of_mem _ ht))]
    simp [bit,h X (List.mem_cons_self ..)]

theorem peel (L : List Col) (hB : B ∈ L) :
    ∃ M : List Col, M.length + 1 = L.length ∧ (∀ X ∈ M, X ∈ L) ∧
      (∀ i, mult L i = bit B i + mult M i) ∧ L.Perm (B :: M) ∧
      ∀ f : Col → ℕ, (L.map f).sum = f B + (M.map f).sum := by
  induction L with
  | nil => simp at hB
  | cons x l ih =>
    rcases List.mem_cons.mp hB with he | h
    · subst x
      exact ⟨l,rfl,fun _ ht => List.mem_cons_of_mem _ ht,mult_cons _ _,List.Perm.refl _,fun _ => by simp⟩
    · obtain ⟨M,hM,hsub,hm,he,hf⟩ := ih h
      refine ⟨x :: M,?_,?_,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · intro X hX
        exact List.mem_cons.mpr ((List.mem_cons.mp hX).imp_right (hsub X))
      · intro i
        rw [mult_cons,mult_cons,hm,add_left_comm]
      · exact (List.Perm.cons _ he).trans (List.Perm.swap _ _ _)
      · intro f
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,hf,add_left_comm]

theorem four (L : List Col) (hl : L.length = 4) :
    ∃ a b c d, L = [a,b,c,d] := by
  cases L with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        cases l with
        | nil => simp at hl
        | cons d l =>
          have he : l = [] := by simpa using hl
          subst l
          exact ⟨a,b,c,d,rfl⟩



theorem mult_sum (L : List Col) :
    ∑ i, mult L i = (L.map Finset.card).sum := by
  induction L with
  | nil => simp [mult]
  | cons X L ih => simp only [mult_cons,sum_add_distrib,bit_sum,ih,List.map_cons,List.sum_cons]



/- If z is a column multiplicity minus one, then z² equals 3z except
   for z = 1 or 2, when it is smaller by two. -/
def loss (L : List Col) := ∑ i, (mult L i - 1)
def variance (L : List Col) := ∑ i, (mult L i - 1)^2
def support (L : List Col) : Col := univ.filter (fun i => 2 ≤ mult L i)
def middle (n : ℕ) : ℕ := if n = 2 ∨ n = 3 then 1 else 0
def heavy (n : ℕ) : ℕ := if n = 4 then 1 else 0

theorem single : ∀ i : Fin 5,
    (i.val-1)^2 + 2*middle i.val = 3*(i.val-1) ∧
    3*heavy i.val ≤ i.val-1 ∧ i.val-1 ≤ 3*heavy i.val + 2*middle i.val ∧
    (if 2 ≤ i.val then 3 else 0) + (i.val-1)^2 ≤ 4*(i.val-1) :=
  by decide +kernel

theorem global_moments (L : List Col) (hm : ∀ i, mult L i < 5) :
    (variance L = peak (loss L) ∨ variance L + 2 ≤ peak (loss L)) ∧
    3*(support L).card + variance L ≤ 4*loss L := by
  let f (i : J) := mult L i
  have hh (i : J) := single ⟨f i,hm i⟩
  have he : (∑ i, ((f i-1)^2 + 2*middle (f i))) = ∑ i, 3*(f i-1) :=
    sum_congr rfl (fun i _ => (hh i).1)
  have hlo : (∑ i, 3*heavy (f i)) ≤ ∑ i, (f i-1) :=
    sum_le_sum (fun i _ => (hh i).2.1)
  have hhi : (∑ i, (f i-1)) ≤ ∑ i, (3*heavy (f i) + 2*middle (f i)) :=
    sum_le_sum (fun i _ => (hh i).2.2.1)
  have hd : (∑ i, ((if 2 ≤ f i then 3 else 0) + (f i-1)^2)) ≤ ∑ i, 4*(f i-1) :=
    sum_le_sum (fun i _ => (hh i).2.2.2)
  simp only [sum_add_distrib,← mul_sum] at he hlo hhi hd
  rw [← sum_filter] at hd
  have hn : (∑ _i ∈ univ.filter (fun i => 2 ≤ f i), (3 : ℕ)) = (support L).card * 3 := by
    simp [support,f]
  rw [hn] at hd
  unfold loss variance peak
  unfold f at he hlo hhi hd
  split <;> omega


theorem enough (L : List Col) (j : J) (h : ∃ T ∈ L, j ∈ T) : 1 ≤ mult L j := by
  obtain ⟨T,ht,hj⟩ := h
  have hh : mult L j ≠ 0 := by
    unfold mult
    rw [List.countP_eq_length_filter]
    have hm : T ∈ L.filter (fun X => j ∈ X) :=
      List.mem_filter.mpr ⟨ht,decide_eq_true hj⟩
    intro h
    have hn := List.eq_nil_of_length_eq_zero h
    rw [hn] at hm
    exact List.not_mem_nil hm
  omega

theorem total_mass (L : List Col)
    (ht : ∀ X ∈ L, X.Nonempty ∧ X ⊆ D) (hc : ∀ j ∈ D, ∃ T ∈ L, j ∈ T) :
    (L.map Finset.card).sum = 24 + loss L := by
  have hh (i : J) : mult L i = bit D i + (mult L i - 1) := by
    by_cases hi : i ∈ D
    · have h := enough L i (hc i hi)
      rw [bit,ite_eq_left hi]; omega
    · have h := mult_zero L i (fun X hx hh => hi ((ht X hx).2 hh))
      simp [h,bit,hi]
  rw [← mult_sum,loss,← sizeD,← bit_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => hh i)

theorem one_column (L : List Col)
    (ht : ∀ X ∈ L, X.Nonempty ∧ X ⊆ D) (hc : ∀ j ∈ D, ∃ T ∈ L, j ∈ T)
    (he : loss L = 3) (hd : (support L).card ≤ 1) :
    ∃ j ∈ D, mult L j = 4 ∧ ∀ k ∈ D, k ≠ j → mult L k = 1 := by
  have hx : (support L).Nonempty := by
    by_contra hn
    have hh : loss L = 0 := by
      apply sum_eq_zero
      intro i _
      have hi : ¬ 2 ≤ mult L i := fun hi => hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      omega
    omega
  obtain ⟨j,hj⟩ := hx
  have hh := (mem_filter.mp hj).2
  have hD : j ∈ D := by
    by_contra h
    have hz := mult_zero L j (fun X hx hj => h ((ht X hx).2 hj))
    omega
  have hs : ∀ i, i ≠ j → mult L i ≤ 1 := by
    intro i hi
    by_contra hn
    apply hi
    exact card_le_one.mp hd i (mem_filter.mpr ⟨mem_univ _,by omega⟩) j hj
  refine ⟨j,hD,?_,fun i hi hn => le_antisymm (hs i hn) (enough L i (hc i hi))⟩
  have heq : loss L = mult L j - 1 := by
    unfold loss
    apply sum_eq_single j
    · intro i _ hi
      have := hs i hi
      omega
    · simp
  omega


def paid (T : Col) :=
  T ⊆ D ∧ baseFee T.card ≤ price T ∧ (regular T.card ≤ price T ∨ ace T)

theorem compare_pairs (a b c d : Col) (e v : ℕ)
    (ha : paid a) (hb : paid b) (hc : paid c) (hd : paid d)
    (hs : a.card + b.card + c.card + d.card = 15 + e)
    (hv : v = peak e ∨ v+2 ≤ peak e)
    (hp : budget e v (price a + price b + price c + price d)) :
    3 ≤ e ∧ e ≤ 6 ∧ v = peak e ∧ (e = 3 ∨ ace c ∨ ace d) := by
  have xa := col_bound a ha.1
  have xb := col_bound b hb.1
  have xc := col_bound c hc.1
  have xd := col_bound d hd.1
  have p := pair_bounds ⟨a.card,Nat.lt_succ_of_le xa⟩ ⟨b.card,Nat.lt_succ_of_le xb⟩
  have q := pair_bounds ⟨c.card,Nat.lt_succ_of_le xc⟩ ⟨d.card,Nat.lt_succ_of_le xd⟩
  have h₁ : two (a.card+b.card) ≤ price a + price b :=
    p.1.trans (Nat.add_le_add ha.2.1 hb.2.1)
  have h₂ : two (c.card+d.card) ≤ price c + price d :=
    q.1.trans (Nat.add_le_add hc.2.1 hd.2.1)
  have h₃ : two (a.card+b.card) + two (c.card+d.card) ≤
      price a + price b + price c + price d := by omega
  obtain ⟨he,hf,hg,hh⟩ := costs (by omega) (by omega) (by omega) hv hp h₃
  refine ⟨he,hf,hg,hh.imp_right ?_⟩
  intro hn
  by_contra ht
  have hc' := hc.2.2.resolve_right (fun x => ht (.inl x))
  have hd' := hd.2.2.resolve_right (fun x => ht (.inr x))
  have hu : twoPlain (c.card+d.card) ≤ price c + price d :=
    q.2.trans (Nat.add_le_add hc' hd')
  omega


theorem forced (check : aces.all chooseFirst = true)
    (Q a b c d : Col) (e v : ℕ)
    (ha : paid a) (hb : paid b) (hc : paid c) (hd : paid d)
    (hs : a.card + b.card + c.card + d.card = 15 + e)
    (hv : v = peak e ∨ v+2 ≤ peak e)
    (hq : 3*Q.card + v ≤ 4*e)
    (h : covers Q a b c d)
    (hp : budget e v (price a + price b + price c + price d)) :
    e = 3 ∧ Q.card ≤ 1 := by
  obtain ⟨hl,hu,he,hcd⟩ := compare_pairs a b c d e v ha hb hc hd hs hv hp
  have hh : Q.card ≤ 2 := by unfold peak at he; split at he <;> omega
  by_cases hn : e = 3
  · rw [hn] at he hq
    have h₃ : peak 3 = 9 := by decide
    exact ⟨hn,by omega⟩
  have hl' : 4 ≤ e := by omega
  exfalso
  have hbd := (compare_pairs a c b d e v ha hc hb hd (by omega) hv
    (show budget e v (price a + price c + price b + price d) by
      rw [show price a + price c + price b + price d = price a + price b + price c + price d by ac_rfl]
      exact hp)).2.2.2.resolve_left hn
  have hbc := (compare_pairs a d b c e v ha hd hb hc (by omega) hv
    (show budget e v (price a + price d + price b + price c) by
      rw [show price a + price d + price b + price c = price a + price b + price c + price d by ac_rfl]
      exact hp)).2.2.2.resolve_left hn
  have had := (compare_pairs b c a d e v hb hc ha hd (by omega) hv
    (show budget e v (price b + price c + price a + price d) by
      rw [show price b + price c + price a + price d = price a + price b + price c + price d by ac_rfl]
      exact hp)).2.2.2.resolve_left hn
  have hac := (compare_pairs b d a c e v hb hd ha hc (by omega) hv
    (show budget e v (price b + price d + price a + price c) by
      rw [show price b + price d + price a + price c = price a + price b + price c + price d by ac_rfl]
      exact hp)).2.2.2.resolve_left hn
  have hab := (compare_pairs c d a b e v hc hd ha hb (by omega) hv
    (show budget e v (price c + price d + price a + price b) by
      rw [show price c + price d + price a + price b = price a + price b + price c + price d by ac_rfl]
      exact hp)).2.2.2.resolve_left hn
  have resist (x y z t : Col) (ht : paid t)
      (hx : ace x) (hy : ace y) (hz : ace z)
      (hhit : hits x y z t = hits a b c d)
      (hsize : x.card + y.card + z.card + t.card = 15 + e)
      (hprice : price x + price y + price z + price t = price a + price b + price c + price d) :
      False := by
    have hcov : covers Q x y z t := by unfold covers; rw [hhit]; exact h
    apply no_three check Q x y z t hh ht.1 hx hy hz hcov e hl' hu hsize
    rw [hprice,← he]
    exact hp
  by_cases xa : ace a
  · by_cases xb : ace b
    · rcases hcd.resolve_left hn with xc | xd
      · exact resist a b c d hd xa xb xc rfl hs rfl
      · exact resist a b d c hc xa xb xd (by funext i; unfold hits; ac_rfl) (by omega) (by ac_rfl)
    · exact resist a c d b hb xa (hbc.resolve_left xb) (hbd.resolve_left xb)
        (by funext i; unfold hits; ac_rfl) (by omega) (by ac_rfl)
  · exact resist b c d a ha (hab.resolve_left xa) (hac.resolve_left xa) (had.resolve_left xa)
      (by funext i; unfold hits; ac_rfl) (by omega) (by ac_rfl)


def good (L : List Col) : Prop :=
  (L.length = 5 ∧ B ∈ L ∧ (∀ T ∈ L, T.Nonempty ∧ T ⊆ D)) ∧
  (∀ j ∈ D, ∃ T ∈ L, j ∈ T) ∧ (∀ j, mult L j < 5) ∧
  100*(L.map price).sum + surcharge (loss L) (variance L) ≤ 6988540

theorem single_for_good (check : aces.all chooseFirst = true)
    (rates_ok : ∀ X : Col, X.Nonempty → X ⊆ D → paid X)
    (L : List Col) (h : good L) :
    ∃ j ∈ D, mult L j = 4 ∧ ∀ k ∈ D, k ≠ j → mult L k = 1 := by
  obtain ⟨⟨hl,hB,hT⟩,hc,hm,hp⟩ := h
  obtain ⟨M,hlen,hsub,hcount,_,hsum⟩ := peel L hB
  obtain ⟨a,b,c,d,he⟩ := four M (by omega)
  subst M
  have pay (T : Col) (h : T ∈ [a,b,c,d]) : paid T := by
    obtain ⟨hn,hD⟩ := hT T (hsub T h)
    exact rates_ok T hn hD
  have ha := pay a (by simp)
  have hb := pay b (by simp)
  have hC := pay c (by simp)
  have hd := pay d (by simp)
  have hh (i : J) : mult L i = hits a b c d i := by
    have hu := hcount i
    simp only [mult_cons,show mult [] i = 0 from rfl,add_zero] at hu
    unfold hits
    omega
  have hu : covers (support L) a b c d := by
    constructor
    · intro i hi
      rw [← hh]
      exact enough L i (hc i hi)
    · intro i hi
      rw [← hh] at hi
      exact mem_filter.mpr ⟨mem_univ _,hi⟩
  have hs := total_mass L hT hc
  rw [hsum Finset.card,fixed.1] at hs
  rw [hsum price,fixed.2] at hp
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp hs
  have hp' : budget (loss L) (variance L) (price a + price b + price c + price d) := by
    unfold budget
    omega
  obtain ⟨hv,hq⟩ := global_moments L hm
  obtain ⟨he,hq'⟩ := forced check _ _ _ _ _ _ _ ha hb hC hd (by omega) hv hq hu hp'
  exact one_column L hT hc he hq'

theorem supported (L : List Col) (h : good L) :
    ∃ j ∈ D, mult L j = 4 ∧ ∀ k ∈ D, k ≠ j → mult L k = 1 := by
  refine single_for_good triples_done ?_ L h
  intro X hx hd
  have hh := limits X hx hd
  exact ⟨hd,hh.1,hh.2.1⟩

def fine (T : Col) : Prop :=
  baseFee T.card ≤ price T ∧ (otherFee T.card ≤ price T ∨ T ∈ winners)

theorem bound (j : J) (T : Col) (hT : T.Nonempty) (ht : T ⊆ D)
    (hu : ∀ i, bit B i + bit T i ≤ target j i) :
    fine T := by
  have hh := limits T hT ht
  refine ⟨hh.1,?_⟩
  rcases hh.2.2 with h|h|h
  · exact .inl h
  · have hs : B ∩ T ⊆ {j} := by
      intro i hi
      obtain ⟨ha,hb⟩ := mem_inter.mp hi
      by_cases hn : i = j
      · exact mem_singleton.mpr hn
      · have ht' := hu i
        simp [target,bit,ha,hb,hn,ht hb] at ht'
    exact (Nat.not_le_of_gt h ((card_le_card hs).trans (card_singleton j).le)).elim
  · rw [← tags_eq] at h
    obtain ⟨Y,hy,he⟩ := List.mem_map.mp h
    exact .inr ((col_inj he) ▸ hy)


/- Assign the remaining columns to the last two sets.  The two
   numeric masks are the current sets K, encoded with five-bit
   spacing.  This makes both intersection and cardinality cheap. -/
def masks : List ℕ :=
  [1372105050578952571318958869709882400,
   1372065753409174349283732001838367745,
   1370808243976271244192501026968862753,
   1330567942123371881273109831144703009,
   42878282830592267852591564771591201,
   42878321206734665138114482748294176,
   1372105010964909056225164848354329601,
   1372065753410344315615890655021137953,
   1370808244013747945753440885979218977,
   1330567943322626331188282422330426401,
   1330567943360101851040743972028843040,
   42878322405989079348747030225781761,
   1372105049341050310929377570614968353,
   1372065713796302016854285127693370401,
   1370808244014919055747739593870443553,
   1370808204400875614404892006223479840,
   1330567943361274177367159706833945601,
   42878322443465742863313486700642337,
   1372105050540303543431532974829470753,
   1372065752172443235853995119845868577,
   1372065753371697612018183963723990048,
   1370808242777015651696089707182064641,
   1330567903747230700319810555128872993,
   42878322444636926608524474787562529,
   1372105050577781423278284593610916897,
   1372106318229590578480223323607269376,
   1372106318229590578480187004257600545,
   1372106318229589359806164157152134177,
   1372106277337636951083528532010239009,
   40891954846070790277406164001]

def available (i : J) := masks.getD i.val 0
theorem available_ok : ∀ i : J, available i = code (K {i}) := by decide +kernel



abbrev Label := Multiset ℕ

/- The first component of each row serves only as a cheap fingerprint.
   The second test below checks equality of the complete multisets. -/
def ledger : List (ℕ × Label) :=
  [(2017563172236381754963292278076552434850166211307655431799411934584572068747019265,(([1393797945674574213621734609182988759467008,44917272434832765755248788314970172424224,40564819207303340848994014199808,36028797052518400,42535295865155994739741115879484555265] : List ℕ) : Label)),
   (1902697423136122434030240611055500030377962990524205402543020227274178218633987073,(([1393797945674574213621734609182988759467008,43598678302310098524174440094322940444672,36028798092705792,1268888541448106403588525260801,1361129467683753891669323781931165286432] : List ℕ) : Label)),
   (1898992072964239199335293650269803368991439644566083268653177271942370860780749825,(([1393797945674574213621734609182988759467008,1361129508249811001196160687794078875648,33554464,42535295865155994739741115879484555265,43556142967147773961356004504967126712320] : List ℕ) : Label)),
   (1898992072964239199335293650269800537331932923339303614366644775277878937357648897,(([1393797945674574213621734609182988759467008,1361129508249811001196160687793038688256,1073741856,42535295865155994739741115879484555265,43556142967147773961356004504967126712320] : List ℕ) : Label)),
   (1898992076277181912402947408962946224334812356403519472939819132674223312948167681,(([1393797945674574213621734609182988759467008,1361129467683753892813021914502231228417,1237940039285380274932678656,42535297132806593787414925455795421184,43556143006444942530652184088407764369440] : List ℕ) : Label)),
   (1898992072964239199335293650269800537331930201080370782157721960496858293828846593,(([1393797945674574213621734609182988759467008,42535295865155994739741115880558297089,33554464,1361129508249811001196160687793005133824,43556142967147773961356004504967126712320] : List ℕ) : Label)),
   (1898992072964239199335293650269800448842573253230375099163661796795206669640401921,(([1393797945674574213621734609182988759467008,42535295865155994739741115879518109697,1073741856,1361129508249811001196160687793005133824,43556142967147773961356004504967126712320] : List ℕ) : Label)),
   (1898992076277181912402947408959955991984838773381995823360992924856978265495045121,(([1393797945674574213621734609182988759467008,1237940039285381374410752000,43556143006444942530652184088407797923872,42535297132806593787414925455795421184,1361129467683753892813021913402719600641] : List ℕ) : Label)),
   (1898992076277181912499464125243261595231343412358479421655576046386814653789373441,(([1393797945674574213621734609182988759467008,1237940039285381374410752000,1361129467683753891669323781932239028256,42535297132806593787414925455795421184,43556143006444942531795882219878278496257] : List ℕ) : Label)),
   (1898992076277289752189716445146898015277983173652122384206552065732381108571472897,(([1393797945674574213621734609182988759467008,1099545182208,43556143006446180470691469468682663493664,42535297132806593787414925455795421184,1361129467683753892813021913402719600641] : List ℕ) : Label)),
   (1898992076277181912499464125243352208332945040625261136796472054235121557769815041,(([1393797945674574213621734609182988759467008,1237940039285381374410752000,43556143006444942531795882219879352238081,42535297132806593787414925455795421184,1361129467683753891669323781931165286432] : List ℕ) : Label)),
   (1898992076277289752286233161430206450183910141336005468734076339048206078434083841,(([1393797945674574213621734609182988759467008,1100585369600,43556143006446180471835167600153177620481,42535297132806593787414925455795421184,1361129467683753891669323781931165286432] : List ℕ) : Label)),
   (1898992072750285161311845735944212209965840121063443736107444997023233058434712644,(([1393797945674574213621734609182988759467008,37815825351104580812801,42535336431174456456139674815784026113,1361129468951404454081763860021868756993,43556142965880162008938177419399955218465] : List ℕ) : Label)),
   (1898992072964239199335293650269800445988077867815859109389659856102694856446444545,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,1361129508249811001196160687793005133824,43556142967147773961356004504967126712320,1107296288] : List ℕ) : Label)),
   (1898992072964239199335293552190085830482075067031914551794465301911832689979163649,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,1361129508249811001196124658997059911680,43556142967147773961356004504967126712320,36028797052518432] : List ℕ) : Label)),
   (1898992072746830816226587424993830017601713822134346449195408987519922162647434241,(([1393797945674574213621734609182988759467008,1268888541448106403588525260801,42535336429975200862490343056609378304,1361129467683753891669323781931165286432,43556142965880123323311985780064423772160] : List ℕ) : Label)),
   (1898992072743595622626520033899045009468737615352016970812791734077106199092790273,(([1393797945674574213621734609182988759467008,43556142965881361263351235132640741818368,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,40564819208483932468613021171713] : List ℕ) : Label)),
   (1898992072743595622629633476264018755002203641109387517720043367566004334626866177,(([1393797945674574213621734609182988759467008,43556142965881361263351235132640741818368,40564819207340234337141466857504,42535297132806593787414925455795421184,1361129467683753892813021913402719600641] : List ℕ) : Label)),
   (1898992076277074075798223180215350243057798892264268099950633029183057443445277697,(([1393797945674574213621734609182988759467008,1361129467683753853890391918974003576832,1268888540267514782872187699232,42535295865155994739741115879484555265,43556143006444942568394258490915047866368] : List ℕ) : Label)),
   (1898992076277074075798122746590582966181612501538088429830195501811741285830099969,(([1393797945674574213621734609182988759467008,42535295865155993559149495162073251840,1268888541448106403588525260801,1361129467683753853890391918975077318688,43556143006444942568394258490915047866368] : List ℕ) : Label)),
   (1898992076277074075798223180215353166061157941438563778850993387345671359083578369,(([1393797945674574213621734609182988759467008,1268888540267514782871113957376,42535295865155994739741115879484555265,1361129467683753853890391918975077318688,43556143006444942568394258490915047866368] : List ℕ) : Label)),
   (1898992072853915724288870290034089626967331558479749991229170993644783320405378049,(([1393797945674574213621734609182988759467008,1267650638007161265553376542720,42535295865155994739741115879484555265,1361129508248573061156875307518139564032,43556142965881361263388128619689723035680] : List ℕ) : Label)),
   (1898992076277181912396620090314998782397416074876459982307724253130774159430779905,(([1393797945674574213621734609182988759467008,1237941219877002091822055424,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,43556143006444942530615290599161940934657] : List ℕ) : Label)),
   (1898992076277181912499464125243258672228068753211017796989165238682356011216405505,(([1393797945674574213621734609182988759467008,1237940039285381375484493824,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,43556143006444942531795882219878278496257] : List ℕ) : Label)),
   (1898992076277181912402947408959953068981561389400300795744296948779806888806056961,(([1393797945674574213621734609182988759467008,1237940039285381374444306432,42535297132806593787414925455795421184,43556143006444942530652184088407764369440,1361129467683753892813021913402719600641] : List ℕ) : Label)),
   (1898992072964239196041073699818370994595536490603626061207072675628304926980965377,(([1393797945674574213621734609182988759467008,37815825352204092440576,42535295865155994739741115879484555265,1361129508249811001196124658997059911680,43556142967147773923540215181560086790176] : List ℕ) : Label)),
   (1898992072853915724394830807699704953732301024425942343541224283168973952372442180,(([1393797945674574213621734609182988759467008,1361129467683753892813021913402719600641,43556142967149011863616358021185352499201,40564819207303376876691555090433,42535295865155993559149494062561624097] : List ℕ) : Label)),
   (1898992072853915724394830810764693112463588950230277096808130959231909918081549380,(([1393797945674574213621734609182988759467008,1361129467683753892813021913402719600641,43556142967149011863616358021185352499201,40564819207303340847894536126497,42535295865155993559185522859580588033] : List ℕ) : Label)),
   (1898992072750281794612735332845165018443914277953340131372550919356277875797918788,(([1393797945674574213621734609182988759467008,42535336431174456456139674815784026113,1361129468951404454081763860021868756993,38685626227668133624152097,43556142965880123361127775102370911879169] : List ℕ) : Label)),
   (1898992072750285161311845735944212209963052527913627405741293166490862154472752196,(([1393797945674574213621734609182988759467008,42535336431174456456139674815784026113,1361129468951404454081763860021868756993,37815825351104580812833,43556142965880162008938177419399955218433] : List ℕ) : Label)),
   (1898992072853807884608259500217424687969143048335074368365381777767831389262054468,(([1393797945674574213621734609182988759467008,40566057147342662256966454214657,1361129467683753892813021913402719600641,42535295865155993559149494062561624097,43556142967147773923577072640910453374977] : List ℕ) : Label)),
   (1898992072964239196044284535627388270334289721723150516898259907928707909516526593,(([1393797945674574213621734609182988759467008,1361129508249811001196160687793005133824,43556142967147773961356004504967126712320,42535295865117309113513447745893957664,38685626227668134697893889] : List ℕ) : Label)),
   (1898992072743595622729364068635842338802579797422884629446885916176956283672331265,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,43556142965881361264531826753358153121792,40564819207303340847895609868289] : List ℕ) : Label)),
   (1898992072743595622626520033899138545573439683511303702664072602750856611904881665,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,43556142965881361263351235132641815560192,40564819208483932468611947429889] : List ℕ) : Label)),
   (1898992072743595622626520033899047932472009554981994681183144261153355105268925441,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,43556142965881361263351235132640775372800,40564819208483932468612987617281] : List ℕ) : Label)),
   (1898992072743487782942795899608648886419622411360462392370357819461624573582115841,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,40566057147342626229269987065856,43556142965880123324492541371983775924225] : List ℕ) : Label)),
   (1898992076277181912396620090314905246292539787462221713102818350495614599690191873,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,1237941219877002092895797248,43556143006444942530615290599160867192833] : List ℕ) : Label)),
   (1898992076277181912396620090314998782397328962590447094898545462303580019193021441,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753891669323781931165286432,1237941219877002091822055425,43556143006444942530615290599161940934656] : List ℕ) : Label)),
   (1898992072853919094282304117494729492542551850749027873070853273552553900410668033,(([1393797945674574213621734609182988759467008,42535297132767909341742849242597163040,1361129508249811001196160687793005133824,43556142965880123361127775103470423506944,38685626227668134697893889] : List ℕ) : Label)),
   (1898992072853919094279090241310524079643934040156268451767235429822927521611514881,(([1393797945674574213621734609182988759467008,42535297132767909341742849242597163040,1361129508249811001196160687793005133824,38685663121157380554883072,43556142965880123361090881614224566517761] : List ℕ) : Label)),
   (1898992072853915724285759891109391197085324985241621721773341027887604074610164737,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142967149011863579464534137445023776,1361129467683753853890391918975077318656,40564819245082308739648716800000] : List ℕ) : Label)),
   (1898992072964235829341859724732342387298893413762332640420718125089988780700468225,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142967147773961356004504967126712320,1361129508248573061156839278721087045664,1237940039321409073025384448] : List ℕ) : Label)),
   (1898992072853807887793311137761158326312031441569319769133077225966812723121488897,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142967147773961356004504967126712320,1361129467683753853853498430827658215456,40566057147342662256966454214656] : List ℕ) : Label)),
   (1898992072853807887793311235837876954716155246336232058327693595610275335110657025,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142967147773961356004504967126712320,40566057147342626229268913324064,1361129467683753853853534458525199106048] : List ℕ) : Label)),
   (1898992072853811257786544196040085009946170401430440957483181057436594737652958209,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142967147773961356004504967126712320,40564819207303340848994047754272,1361129467684991793892819838800064675840] : List ℕ) : Label)),
   (1898992072964235829341859822809066861531166025065351197224522417361226820980048897,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142967147773961356004504967126712320,1237940039285381375484493856,1361129508248573061156875306418627936256] : List ℕ) : Label)),
   (1898992072853811254492421638844229775137356550372279112559174449452576298097443841,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,1361129508249811001196160687793005133824,1267650638044054753700795645952,43556142965880123323311949751267438362656] : List ℕ) : Label)),
   (1898992072853807884602035753849779208943150009781377737581667132847739004619064321,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,1361129467683753891669323781931165286432,40566057147342626229269987065856,43556142967147773923540215181560086790144] : List ℕ) : Label)),
   (1898992076277074072610058097340522454653640367602513168448794681441364527309390849,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,1361129467683753891669323781931165286432,1268888540267514782872187699200,43556143006444942530615326627957886156800] : List ℕ) : Label)),
   (1898992072746830816226587424993832937750490376266731578513945138300157056985859073,(([1393797945674574213621734609182988759467008,1268888541448106403588525260801,1361129467683753891669323781931165286432,42535336429975200862490343056575823872,43556142965880123323311985780064457326592] : List ℕ) : Label)),
   (1898992076277074072609954528229966256269877223023305706642576958907443631777383425,(([1393797945674574213621734609182988759467008,1268888541448106403588525260801,1361129467683753891669323781931165286432,42535295865155993559185523959092215808,43556143006444942530615290599161940934656] : List ℕ) : Label)),
   (1898992076277074072609957663715752346117944536049155597817316629927137549112837121,(([1393797945674574213621734609182988759467008,1268888541448106403588525260801,1361129467683753891669323781931165286432,42535295865155993559149495163146993664,43556143006444942530615326627957886156800] : List ℕ) : Label)),
   (1898992072853915724288870191954372179888237424030336323995285329999937396119962625,(([1393797945674574213621734609182988759467008,1267650638007197294350395506720,42535295865155994739741115879484555265,1361129508248573061156839278721120600064,43556142965881361263388128619689723035648] : List ℕ) : Label)),
   (1898992076277074072616281846871927387500856045727267455884340907144264016078046209,(([1393797945674574213621734609182988759467008,43556143006444942530652184088407764369440,1361129467683753892813021913402719600641,1268888540267514782871147511808,42535295865155993559185523959092215808] : List ℕ) : Label)),
   (1898992076277181912402947405894961895992346727146480518389245296720381575128155137,(([1393797945674574213621734609182988759467008,43556143006444942530652184088407764369440,1361129467683753892813021913402719600641,1237940039321410171463270400,42535297132806593787378896658776457216] : List ℕ) : Label)),
   (1898992072853915724391616934774949167320718212752281579510196955702017734140232705,(([1393797945674574213621734609182988759467008,43556142967149011863579464534137445023776,1361129467683753892813021913402719600641,40564819207340234337141466857472,42535295865155993559185523959092215808] : List ℕ) : Label)),
   (1898992072853807887793311137761158326312031356498809170935382431809094897060807681,(([1393797945674574213621734609182988759467008,43556142967147773961356004504967126712320,40566057147342662256966454214657,42535295865155994739741115879484555264,1361129467683753853853498430827658215456] : List ℕ) : Label)),
   (1898992072853807989814593691675932848576183951929188449132397939340928404533806081,(([1393797945674574213621734609182988759467008,43556142967147773961356004504967126712320,40566057147342662256966454214657,42535295865117309113513447745893957664,1361129467683792539479726098961248813056] : List ℕ) : Label)),
   (1898992076277074072712798563155232990747366046726328094402301038200020734692033537,(([1393797945674574213621734609182988759467008,1361129467683753891669323781931165286432,43556143006444942531795882219878278496257,1268888540267514782872187699200,42535295865155993559185523959092215808] : List ℕ) : Label)),
   (1898992076277181912499464122178267499238854090957197519709066987439037706370286593,(([1393797945674574213621734609182988759467008,1361129467683753891669323781931165286432,43556143006444942531795882219878278496257,1237940039321410172503457792,42535297132806593787378896658776457216] : List ℕ) : Label)),
   (1898992076277181912499464125243258672227981640925086115968260916224720447645680641,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,43556143006444942531795882219878278496257,1237940039285381375484493856,1361129467683753891669323781931165286400] : List ℕ) : Label)),
   (1898992076277185282389853050612894364081235233644150919531158235631242762359145473,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,43556143006444942531795882219878278496257,37815825352204092440608,1361129467684991793892783811102557339648] : List ℕ) : Label)),
   (1898992072743487782846279183418131099034694763455962397196754015782044766906090497,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753892813021913402719600641,40566057147342626229268946878464,43556142965880123323348843240513261797408] : List ℕ) : Label)),
   (1898992072743595622629633476264018755004991234256607776411628071616916288224363521,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753892813021913402719600641,40564819207340234337141466857472,43556142965881361263351235132640741818400] : List ℕ) : Label)),
   (1898992072743595622629633476264021678005475580739365304842678256620911581668049921,(([1393797945674574213621734609182988759467008,42535297132806593787414925455795421184,1361129467683753892813021913402719600641,40564819207340234337141433303072,43556142965881361263351235132640775372800] : List ℕ) : Label)),
   (1898992076277185282287112489786450346816390568620545835472110790866095616997458945,(([1393797945674574213621734609182988759467008,42535297132767909341742849242597163040,43556143006444942568394258490915047866368,38685663121157381595070464,1361129467684991793892783811101483597825] : List ℕ) : Label)),
   (1898992076277185282287109449315384959080504478343995223550960815658471920209232897,(([1393797945674574213621734609182988759467008,42535297132767909341742849242597163040,43556143006444942568394222462119069089793,38685663121157380554883072,1361129467684991793892819839898502561792] : List ℕ) : Label)),
   (1898992072743487888052613273543274070784446080955065805304991304964774395427947521,(([1393797945674574213621734609182988759467008,42535297132767909341742849242597163040,40566057147342662256966454214657,1361129467683792539479726098961248813056,43556142965880123361127775103470423506944] : List ℕ) : Label)),
   (1898992072743491149545489919006225002419759275712708901774635321062279369145189377,(([1393797945674574213621734609182988759467008,42535297132767909341742849242597163040,40566057147342662256966454214657,1361129467683753891632430293784819924992,43556142965880162008975070908646852395008] : List ℕ) : Label)),
   (1898992076277074075798223180215350243057886004550118651330704893319767959661446145,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556143006444942568394258490915047866368,1268888540267514782872187699200,1361129467683753853890391918974003576864] : List ℕ) : Label)),
   (1898992076277074075798223180215353166061070829152713227470921523208960705428456449,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556143006444942568394258490915047866368,1268888540267514782871113957408,1361129467683753853890391918975077318656] : List ℕ) : Label)),
   (1898992072853807884602035753849779208945850490645343434863706869897315255595303937,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142967147773923540215181560086790176,40566057147342626229269987065856,1361129467683753891669323781931165286400] : List ℕ) : Label)),
   (1898992072853915724288870191954372179891025017180071601475309709604759113081816065,(([1393797945674574213621734609182988759467008,42535295865155994739741115879484555265,43556142965881361263388128619689723035680,1267650638007197294350395506688,1361129508248573061156839278721120600064] : List ℕ) : Label)),
   (1898992076277077439212651787224248188489131307022925962784627298550207357820863489,(([1393797945674574213621734609182988759467008,1268888541448106403588525260801,43556143006444981216241518267294457790496,42535295865117345711889718782663327744,1361129467683753853890391918975077318656] : List ℕ) : Label)),
   (1898992076277074075798122746590580134522190172996761080699226841805540981464892417,(([1393797945674574213621734609182988759467008,1268888541448106403588525260801,43556143006444942568394258490915047866368,42535295865155993559149495163146993664,1361129467683753853890391918974003576864] : List ℕ) : Label))]

def catalog := ledger.map Prod.snd

def pack (u v x y : ℕ) : Label :=
  {fixedCode} + {u} + {v} + {x} + {y}

def readout (u v x y : ℕ) : Bool :=
  ledger.any (fun t => decide (u*u + v*v + x*x + y*y = t.1) &&
    decide (t.2 = pack u v x y))

theorem readout_ok (u v x y : ℕ) (h : readout u v x y = true) :
    pack u v x y ∈ catalog := by
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  exact List.mem_map.mpr ⟨t,ht,he.2⟩

def one (j : J) : ℕ := 1 <<< (5*j.val)
theorem one_ok : ∀ j : J, one j = code ({j} : Col) := by decide +kernel

theorem add_one (X : Col) (j : J) :
    code X ||| one j = code (insert j X) := by
  rw [one_ok,code_union]
  have h : X ∪ {j} = insert j X := by ext; simp
  rw [h]

def splitTest (p u v : ℕ) : List J → ℕ → ℕ → ℕ → ℕ → Bool
  | [], c, d, x, y =>
    if p + 100000/(x%31) + 100000/(y%31) ≤ 39277 then readout u v c d
    else true
  | j :: js, c, d, x, y =>
    splitTest p u v js (c ||| one j) d (x &&& available j) y &&
    splitTest p u v js c (d ||| one j) x (y &&& available j)

def report (p u v : ℕ) (l : List J) (a b : Col) :=
  splitTest p u v l (code a) (code b) (code (K a)) (code (K b))

theorem bit_insert (j i : J) (X : Col) (h : j ∉ X) :
    bit (insert j X) i = bit X i + if i = j then 1 else 0 := by
  by_cases hi : i = j
  · subst i; simp [bit,h]
  · simp [bit,hi]

theorem bit_subset {X Y : Col} (h : X ⊆ Y) (i : J) : bit X i ≤ bit Y i := by
  by_cases hx : i ∈ X
  · simp [bit,hx,h hx]
  · simp [bit,hx]

theorem bit_inj {X Y : Col} (h : ∀ i, bit X i = bit Y i) : X = Y := by
  ext i
  have hh := h i
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [bit,hx,hy] at hh ⊢


theorem bit_gap {X Y : Col} {i : J} (h : bit X i < bit Y i) :
    i ∈ Y ∧ i ∉ X := by
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [bit,hx,hy] at h ⊢

theorem split_sound (p u v : ℕ) (c d : Col)
    (hp : p + price c + price d ≤ 39277)
    (l : List J) (a b : Col) (hl : l.Nodup)
    (ha : a ⊆ c) (hb : b ⊆ d)
    (ht : ∀ i, bit c i + bit d i = bit a i + bit b i + if i ∈ l then 1 else 0)
    (hc : report p u v l a b = true) :
    pack u v (code c) (code d) ∈ catalog := by
  unfold report at hc
  induction l generalizing a b with
  | nil =>
    have he : a = c := by
      apply bit_inj
      intro i
      have hh := ht i
      simp only [List.not_mem_nil,ite_false,add_zero] at hh
      have hx := bit_subset ha i
      have hy := bit_subset hb i
      omega
    have hf : b = d := by
      apply bit_inj
      intro i
      have hh := ht i
      simp only [List.not_mem_nil,ite_false,add_zero,he] at hh
      omega
    subst a b
    unfold price at hp
    rw [splitTest,row_size,row_size,ite_eq_left hp] at hc
    exact readout_ok _ _ _ _ hc
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    have hh := ht j
    rw [ite_eq_left (List.mem_cons_self ..)] at hh
    have hd : bit a j < bit c j ∨ bit b j < bit d j := by omega
    rw [splitTest,add_one,add_one,available_ok,code_inter,code_inter,← K_insert,← K_insert] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hx,hy⟩ := hc
    rcases hd with h|h
    · obtain ⟨h₁,h₂⟩ := bit_gap h
      refine ih _ _ hn (insert_subset h₁ ha) hb ?_ hx
      intro i
      rw [bit_insert j i _ h₂,ht]
      by_cases hi : i = j
      · subst i; simp [hj,add_assoc,add_comm]
      · simp [hi]
    · obtain ⟨h₁,h₂⟩ := bit_gap h
      refine ih _ _ hn ha (insert_subset h₁ hb) ?_ hy
      intro i
      rw [bit_insert j i _ h₂,ht]
      by_cases hi : i = j
      · subst i; simp [hj,add_assoc]
      · simp [hi]


def shared (a b : Col) := (B ∩ a) ∪ (B ∩ b) ∪ (a ∩ b)
def extra (a b : Col) :=
  shared a b \ (B ∩ a ∩ b)
def rest (a b : Col) :=
  (List.finRange 30).filter fun i => decide (i ∈ D ∧ i ∉ B ∧ i ∉ a ∧ i ∉ b)

def assess (a b : Col) :=
  if code b ≤ code a ∧ (shared a b).card = 1 then
    report (price a + price b) (code a) (code b) (rest a b) (shared a b) (extra a b)
  else true
def challenge (a : Col) := winners.all (assess a)


/- Cache the mask and fee once for each admissible set. -/
abbrev Entry := Col × ℕ × ℕ
def entry (a : Col) : Entry := (a,code a,price a)
def records : List Entry :=
  [({1,2,5,11,17,20,21,26,27},44917272475396385670323282127315252806688,16666),
   ({0,4,5,6,14,15,21,26,27},44917272474128696423428312512563587842049,16666),
   ({1,6,8,13,15,18,20,26,27},44917272434832765755248788314970172424224,16666),
   ({0,6,11,13,18,20,23,26,27},44917313973207633996090920723681151811585,16666),
   ({1,5,8,11,13,15,20,21,27},43556143007712593168659381381658681802784,16666),
   ({0,5,6,11,15,18,21,23,27},43556184544821048787054572115161654493185,16666),
   ({2,11,17,21,27},43556143006444981216241554296091443201024,10000),
   ({1,5,17,21,27},43556143006444981216241518267294457790496,10000),
   ({5,11,15,21,27},43556143006444942568394258490915047866368,10000),
   ({0,6,15,21,27},43556143006444942568394222462119069089793,10000),
   ({0,5,14,21,27},43556143006444942531795882219878278496257,10000),
   ({1,14,19,21,27},43556143006484556613053014388675016917024,10000),
   ({6,13,19,21,27},43556143006484556611909316256106098458624,10000),
   ({1,8,13,21,27},43556143006444942530652184088407764369440,10000),
   ({0,13,18,20,27},43556142967149011863616358021185352499201,10000),
   ({5,12,18,20,27},43556142967149011863580617454542573797376,10000),
   ({1,8,18,20,27},43556142967149011863579464534137445023776,10000),
   ({8,13,15,20,27},43556142967147773961356004504967126712320,10000),
   ({4,11,15,20,27},43556142967147773961319147044517215993856,10000),
   ({1,5,11,20,27},43556142967147773923540215181560086790176,10000),
   ({1,6,13,18,27},43556142965881361263388128619689723035680,10000),
   ({6,11,18,23,27},43556184504256229541972299404309956657152,10000),
   ({1,11,18,24,27},43557472193877146179224174967398529499168,10000),
   ({0,5,18,23,27},43556184504256229541972263375511897505793,10000),
   ({1,7,11,17,27},43556142965880162008938213448231300366368,10000),
   ({0,5,12,17,27},43556142965880162008939330340904562065409,10000),
   ({4,5,14,15,27},43556142965880123362271473234940938682368,10000),
   ({0,14,15,24,27},43557472193875908278144377042001184423937,10000),
   ({0,7,13,15,27},43556142965880123361127775102405271617537,10000),
   ({2,6,11,15,27},43556142965880123361090917643021585482752,10000),
   ({0,6,13,23,27},43556184504254991601969871483385457672193,10000),
   ({8,11,18,21,26},1361129508249811001196160687793005133824,10000),
   ({2,5,11,21,26},1361129508248573061156875306418627937280,10000),
   ({0,7,18,20,26},1361129468952642394121013211533034913793,10000),
   ({1,11,17,20,26},1361129468951443139707991528154385612832,10000),
   ({0,14,19,20,26},1361129468991018536519451620737959329793,10000),
   ({0,6,11,20,26},1361129468951404454081763860021868756993,10000),
   ({5,11,19,20,26},1361129468991018535338896028817600544768,10000),
   ({4,6,11,18,26},1361129467684991793892819838800065724416,10000),
   ({0,11,18,23,26},1361171006059860072513848082769624694785,10000),
   ({0,6,14,15,26},1361129467683753892813021913402719600641,10000),
   ({1,8,13,15,26},1361129467683753891669323781931165286432,10000),
   ({0,5,11,14,17,18,21,24,25},43864564426998057955307178806707486721,16666),
   ({0,14,18,21,25},42535336431174456456139674815784026113,10000),
   ({8,11,17,20,25},42535297132806593787414925455795421184,10000),
   ({1,8,14,20,25},42535297132767909341742849242597163040,10000),
   ({5,11,18,24,25},43864523862140163845147042061203013632,10000),
   ({0,7,11,18,25},42535295866355247972243235035248852993,10000),
   ({0,8,14,17,25},42535295865155994739741115879484555265,10000),
   ({0,11,17,24,25},43864523860940909432089329919860932609,10000),
   ({0,6,17,23,25},42576834240024272180177738034269126657,10000),
   ({0,6,13,19,25},42535295904731389226947482874235846657,10000),
   ({0,1,5,11,13,15,18,21,28},1393796574948730003531140879648593629151265,16666),
   ({0,5,11,18,21},40566057147342662256966454214657,10000),
   ({0,11,15,21,28},1393796574948728765591064700780171277369345,10000),
   ({0,6,14,19,21},40604433289741064637409759592449,10000),
   ({0,8,14,18,20},1268888541448106403588525260801,10000),
   ({0,7,11,17,20},1267689285854493098461672505345,10000),
   ({1,8,11,15,20},1267650638007197294350395506720,10000),
   ({0,5,13,18,28},1393796574908165184286058570908944945905665,10000),
   ({0,5,14,17,24},1329227995823602679723095911315800065,10000),
   ({0,6,11,17,28},1393796574908163985031608655737454277427201,10000),
   ({0,6,11,15,23},41538374868316399996135725888176129,10000),
   ({1,5,11,15,28},1393796574908163946383761359932276808351776,10000)]
def win0 := (winners.drop 0).take 8
def rec0 := (records.drop 0).take 8
theorem win0_ok : win0.map entry = rec0 := by decide +kernel

def win1 := (winners.drop 8).take 8
def rec1 := (records.drop 8).take 8
theorem win1_ok : win1.map entry = rec1 := by decide +kernel

def win2 := (winners.drop 16).take 8
def rec2 := (records.drop 16).take 8
theorem win2_ok : win2.map entry = rec2 := by decide +kernel

def win3 := (winners.drop 24).take 8
def rec3 := (records.drop 24).take 8
theorem win3_ok : win3.map entry = rec3 := by decide +kernel

def win4 := (winners.drop 32).take 8
def rec4 := (records.drop 32).take 8
theorem win4_ok : win4.map entry = rec4 := by decide +kernel

def win5 := (winners.drop 40).take 8
def rec5 := (records.drop 40).take 8
theorem win5_ok : win5.map entry = rec5 := by decide +kernel

def win6 := (winners.drop 48).take 8
def rec6 := (records.drop 48).take 8
theorem win6_ok : win6.map entry = rec6 := by decide +kernel

def win7 := (winners.drop 56).take 8
def rec7 := (records.drop 56).take 8
theorem win7_ok : win7.map entry = rec7 := by decide +kernel

theorem records_eq : winners.map entry = records := by
  have he : winners = win0 ++ win1 ++ win2 ++ win3 ++ win4 ++ win5 ++ win6 ++ win7 := by decide +kernel
  have hf : records = rec0 ++ rec1 ++ rec2 ++ rec3 ++ rec4 ++ rec5 ++ rec6 ++ rec7 := by decide +kernel
  rw [he,hf]
  simp only [List.map_append,
    win0_ok,
    win1_ok,
    win2_ok,
    win3_ok,
    win4_ok,
    win5_ok,
    win6_ok,
    win7_ok]


def common (x y : ℕ) :=
  ((fixedCode &&& x) ||| (fixedCode &&& y)) ||| (x &&& y)

theorem common_eq (a b : Col) : common (code a) (code b) = code (shared a b) := by
  simp only [common,← fixedCode_eq,code_inter,code_union,shared]

def quick (a b : Entry) :=
  if b.2.1 ≤ a.2.1 ∧ common a.2.1 b.2.1 % 31 = 1 then
    report (a.2.2+b.2.2) a.2.1 b.2.1
      (rest a.1 b.1) (shared a.1 b.1) (extra a.1 b.1)
  else true
def run (a : Entry) := records.all (quick a)

theorem quick_eq (a b : Col) : quick (entry a) (entry b) = assess a b := by
  simp only [entry,quick,common_eq,col_size,assess]
def pool0 := (records.drop 0).take 2
theorem pool0_ok : pool0.all run = true := by decide +kernel

def pool1 := (records.drop 2).take 2
theorem pool1_ok : pool1.all run = true := by decide +kernel

def pool2 := (records.drop 4).take 2
theorem pool2_ok : pool2.all run = true := by decide +kernel

def pool3 := (records.drop 6).take 2
theorem pool3_ok : pool3.all run = true := by decide +kernel

def pool4 := (records.drop 8).take 2
theorem pool4_ok : pool4.all run = true := by decide +kernel

def pool5 := (records.drop 10).take 2
theorem pool5_ok : pool5.all run = true := by decide +kernel

def pool6 := (records.drop 12).take 2
theorem pool6_ok : pool6.all run = true := by decide +kernel

def pool7 := (records.drop 14).take 2
theorem pool7_ok : pool7.all run = true := by decide +kernel

def pool8 := (records.drop 16).take 2
theorem pool8_ok : pool8.all run = true := by decide +kernel

def pool9 := (records.drop 18).take 2
theorem pool9_ok : pool9.all run = true := by decide +kernel

def pool10 := (records.drop 20).take 2
theorem pool10_ok : pool10.all run = true := by decide +kernel

def pool11 := (records.drop 22).take 2
theorem pool11_ok : pool11.all run = true := by decide +kernel

def pool12 := (records.drop 24).take 2
theorem pool12_ok : pool12.all run = true := by decide +kernel

def pool13 := (records.drop 26).take 2
theorem pool13_ok : pool13.all run = true := by decide +kernel

def pool14 := (records.drop 28).take 2
theorem pool14_ok : pool14.all run = true := by decide +kernel

def pool15 := (records.drop 30).take 2
theorem pool15_ok : pool15.all run = true := by decide +kernel

def pool16 := (records.drop 32).take 2
theorem pool16_ok : pool16.all run = true := by decide +kernel

def pool17 := (records.drop 34).take 2
theorem pool17_ok : pool17.all run = true := by decide +kernel

def pool18 := (records.drop 36).take 2
theorem pool18_ok : pool18.all run = true := by decide +kernel

def pool19 := (records.drop 38).take 2
theorem pool19_ok : pool19.all run = true := by decide +kernel

def pool20 := (records.drop 40).take 2
theorem pool20_ok : pool20.all run = true := by decide +kernel

def pool21 := (records.drop 42).take 2
theorem pool21_ok : pool21.all run = true := by decide +kernel

def pool22 := (records.drop 44).take 2
theorem pool22_ok : pool22.all run = true := by decide +kernel

def pool23 := (records.drop 46).take 2
theorem pool23_ok : pool23.all run = true := by decide +kernel

def pool24 := (records.drop 48).take 2
theorem pool24_ok : pool24.all run = true := by decide +kernel

def pool25 := (records.drop 50).take 2
theorem pool25_ok : pool25.all run = true := by decide +kernel

def pool26 := (records.drop 52).take 2
theorem pool26_ok : pool26.all run = true := by decide +kernel

def pool27 := (records.drop 54).take 2
theorem pool27_ok : pool27.all run = true := by decide +kernel

def pool28 := (records.drop 56).take 2
theorem pool28_ok : pool28.all run = true := by decide +kernel

def pool29 := (records.drop 58).take 2
theorem pool29_ok : pool29.all run = true := by decide +kernel

def pool30 := (records.drop 60).take 2
theorem pool30_ok : pool30.all run = true := by decide +kernel

def pool31 := (records.drop 62).take 2
theorem pool31_ok : pool31.all run = true := by decide +kernel

theorem fast_checked : records.all run = true := by
  have he : records = pool0 ++ pool1 ++ pool2 ++ pool3 ++ pool4 ++ pool5 ++ pool6 ++ pool7 ++ pool8 ++ pool9 ++ pool10 ++ pool11 ++ pool12 ++ pool13 ++ pool14 ++ pool15 ++ pool16 ++ pool17 ++ pool18 ++ pool19 ++ pool20 ++ pool21 ++ pool22 ++ pool23 ++ pool24 ++ pool25 ++ pool26 ++ pool27 ++ pool28 ++ pool29 ++ pool30 ++ pool31 := by decide +kernel
  rw [he]
  simp only [List.all_append,Bool.and_true,
    pool0_ok,
    pool1_ok,
    pool2_ok,
    pool3_ok,
    pool4_ok,
    pool5_ok,
    pool6_ok,
    pool7_ok,
    pool8_ok,
    pool9_ok,
    pool10_ok,
    pool11_ok,
    pool12_ok,
    pool13_ok,
    pool14_ok,
    pool15_ok,
    pool16_ok,
    pool17_ok,
    pool18_ok,
    pool19_ok,
    pool20_ok,
    pool21_ok,
    pool22_ok,
    pool23_ok,
    pool24_ok,
    pool25_ok,
    pool26_ok,
    pool27_ok,
    pool28_ok,
    pool29_ok,
    pool30_ok,
    pool31_ok]

theorem checked : winners.all challenge = true := by
  have he (a : Col) (ha : a ∈ winners) : entry a ∈ records := by
    rw [← records_eq]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  apply List.all_eq_true.mpr
  intro a ha
  have hh := List.all_eq_true.mp fast_checked (entry a) (he a ha)
  unfold run at hh
  unfold challenge
  apply List.all_eq_true.mpr
  intro b hb
  rw [← quick_eq]
  exact List.all_eq_true.mp hh (entry b) (he b hb)


theorem rest_ok (a b : Col) (i : J) :
    i ∈ rest a b ↔ i ∈ D ∧ i ∉ B ∧ i ∉ a ∧ i ∉ b := by
  have hh : ∀ i : J, i ∈ List.finRange 30 := by decide +kernel
  simp only [rest,List.mem_filter,hh i,decide_eq_true_eq,true_and]

theorem rest_distinct (a b : Col) : (rest a b).Nodup := by
  have hn : (List.finRange 30).Nodup := by decide +kernel
  exact hn.filter _


def fit (j : J) (a b c d : Col) :=
  ∀ i, bit B i + bit a i + bit b i + bit c i + bit d i = target j i

theorem bit_le (a : Col) (i : J) : bit a i ≤ 1 := by unfold bit; split <;> decide

theorem shares (a b : Col) (i : J) :
    (i ∈ shared a b ↔ 2 ≤ bit B i + bit a i + bit b i) ∧
    (i ∈ extra a b ↔ bit B i + bit a i + bit b i = 2) := by
  by_cases hi : i ∈ B <;> by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [shared,extra,bit,hi,ha,hb]

theorem overlap {j : J} {a b c d : Col} (h : fit j a b c d) :
    shared a b = {j} := by
  ext i
  rw [(shares a b i).1,mem_singleton]
  have hi := h i
  have hc := bit_le c i
  have hd := bit_le d i
  unfold target at hi
  by_cases he : i = j
  · rw [ite_eq_left he] at hi
    exact ⟨fun _ => he,fun _ => by omega⟩
  · rw [ite_eq_right he] at hi
    refine ⟨fun h => ?_,fun h => (he h).elim⟩
    split at hi <;> omega


theorem lower_first {j : J} {a b c d : Col} (ha : a ∈ winners) (hb : b ∈ winners)
    (h : fit j a b c d) (hj : j ∈ c) (hle : code b ≤ code a)
    (hp : price a + price b + price c + price d ≤ 39277) :
    pack (code a) (code b) (code c) (code d) ∈ catalog := by
  have he := overlap h
  have hh' := List.all_eq_true.mp checked a ha
  unfold challenge at hh'
  have hh := List.all_eq_true.mp hh' b hb
  unfold assess at hh
  rw [ite_eq_left (And.intro hle (show (shared a b).card = 1 by rw [he,card_singleton]))] at hh
  have hs : shared a b ⊆ c := by rw [he]; exact singleton_subset_iff.mpr hj
  have hv : extra a b ⊆ d := by
    intro i hi
    have hu := (shares a b i).2.mp hi
    have hi' : i ∈ shared a b := (shares a b i).1.mpr hu.ge
    rw [he,mem_singleton] at hi'
    subst i
    have ht := h j
    by_contra hn
    simp only [target,ite_true,show bit d j = 0 by simp [bit,hn]] at ht
    have hw := bit_le c j
    omega
  refine split_sound _ _ _ c d hp _ _ _ (rest_distinct _ _) hs hv ?_ hh
  intro i
  have hi := h i
  by_cases hij : i = j
  · subst i
    have h₁ : bit c j = 1 := by simp [bit,hj]
    have h₂ : bit (shared a b) j = 1 := by simp [bit,he]
    have h₃ : j ∉ rest a b := by
      intro hm
      obtain ⟨_,hB,ha,hb⟩ := (rest_ok _ _ _).mp hm
      have hh : j ∈ shared a b := by rw [he]; simp
      simp [shared,hB,ha,hb] at hh
    simp only [target,ite_true] at hi
    rw [h₂,ite_eq_right h₃]
    have hd := bit_le d j
    have ht := (shares a b j).2
    by_cases hn : j ∈ extra a b
    · have hhh := ht.mp hn
      rw [show bit (extra a b) j = 1 by simp [bit,hn]]
      omega
    · have hhh := mt ht.mpr hn
      rw [show bit (extra a b) j = 0 by simp [bit,hn]]
      omega
  · have hne : i ∉ shared a b := by simp [he,hij]
    have hne' : i ∉ extra a b := fun h => hne (mem_sdiff.mp h).1
    have hz : bit (shared a b) i = 0 := by simp [bit,hne]
    have hz' : bit (extra a b) i = 0 := by simp [bit,hne']
    rw [hz,hz']
    unfold target at hi
    rw [ite_eq_right hij] at hi
    by_cases hm : i ∈ rest a b
    · obtain ⟨hd,hB,ha,hb⟩ := (rest_ok _ _ _).mp hm
      simp only [ite_eq_left hd,show bit B i = 0 by simp [bit,hB],
        show bit a i = 0 by simp [bit,ha],show bit b i = 0 by simp [bit,hb]] at hi
      rw [ite_eq_left hm]
      omega
    · rw [ite_eq_right hm]
      by_cases hd : i ∈ D
      · rw [ite_eq_left hd] at hi
        have hn : 0 < bit B i + bit a i + bit b i := by
          by_contra hn
          apply hm
          refine (rest_ok _ _ _).mpr ⟨hd,?_,?_,?_⟩
          · intro h
            have hh : bit B i = 1 := by simp [bit,h]
            omega
          · intro h
            have hh : bit a i = 1 := by simp [bit,h]
            omega
          · intro h
            have hh : bit b i = 1 := by simp [bit,h]
            omega
        omega
      · rw [ite_eq_right hd] at hi
        omega


theorem ordered {j : J} {a b c d : Col} (ha : a ∈ winners) (hb : b ∈ winners)
    (h : fit j a b c d) (hj : j ∈ c)
    (hp : price a + price b + price c + price d ≤ 39277) :
    pack (code a) (code b) (code c) (code d) ∈ catalog := by
  rcases Nat.le_total (code b) (code a) with hba | hab
  · exact lower_first ha hb h hj hba hp
  · have hs : fit j b a c d := by
      intro i
      have hi := h i
      omega
    have hh := lower_first hb ha hs hj hab (by omega)
    rw [show pack (code a) (code b) (code c) (code d) = pack (code b) (code a) (code c) (code d) by unfold pack; ac_rfl]
    exact hh


theorem matched {j : J} {a b c d : Col} (ha : a ∈ winners) (hb : b ∈ winners)
    (h : fit j a b c d)
    (hp : price a + price b + price c + price d ≤ 39277) :
    pack (code a) (code b) (code c) (code d) ∈ catalog := by
  by_cases hj : j ∈ c
  · exact ordered ha hb h hj hp
  have hd : j ∈ d := by
    by_contra hn
    have hh := h j
    rw [target,ite_eq_left rfl,show bit c j = 0 by simp [bit,hj],
      show bit d j = 0 by simp [bit,hn]] at hh
    have h₀ := bit_le B j
    have h₁ := bit_le a j
    have h₂ := bit_le b j
    omega
  have hm : fit j a b d c := by
    intro i
    rw [add_right_comm _ (bit d i)]
    exact h i
  have hh := ordered ha hb hm hd (by omega)
  rw [show pack (code a) (code b) (code c) (code d) = pack (code a) (code b) (code d) (code c) by unfold pack; ac_rfl]
  exact hh

theorem too_dear (a b c d : Col)
    (hs : a.card + b.card + c.card + d.card = 18)
    (h₁ : fine a) (h₂ : fine b) (h₃ : fine c) (h₄ : fine d)
    (hb : b ∉ winners) (hc : c ∉ winners) (hd : d ∉ winners) :
    39277 < price a + price b + price c + price d := by
  have ha := h₁.1
  have hx := h₂.2.resolve_right hb
  have hy := h₃.2.resolve_right hc
  have hz := h₄.2.resolve_right hd
  have he := three_costly ⟨a.card,by omega⟩ ⟨b.card,by omega⟩ ⟨c.card,by omega⟩
  change 39277 < baseFee a.card + otherFee b.card + otherFee c.card +
      otherFee (18 - (a.card+b.card+c.card)) at he
  rw [show 18 - (a.card+b.card+c.card) = d.card by omega] at he
  omega


theorem finish_four (j : J) (a b c d : Col) (hj : j ∈ D)
    (va : a.Nonempty ∧ a ⊆ D) (vb : b.Nonempty ∧ b ⊆ D)
    (vc : c.Nonempty ∧ c ⊆ D) (vd : d.Nonempty ∧ d ⊆ D)
    (h : fit j a b c d)
    (hp : price a + price b + price c + price d ≤ 39277) :
    pack (code a) (code b) (code c) (code d) ∈ catalog := by
  have hh : (∑ i, (bit B i + bit a i + bit b i + bit c i + bit d i)) =
      ∑ i, target j i := sum_congr rfl (fun i _ => h i)
  simp only [sum_add_distrib,bit_sum,fixed.1,total j hj] at hh
  have hs : a.card + b.card + c.card + d.card = 18 := by omega
  have ha := bound j a va.1 va.2 (by intro i; rw [← h i]; omega)
  have hb := bound j b vb.1 vb.2 (by intro i; rw [← h i]; omega)
  have hc := bound j c vc.1 vc.2 (by intro i; rw [← h i]; omega)
  have hd := bound j d vd.1 vd.2 (by intro i; rw [← h i]; omega)
  by_cases wa : a ∈ winners
  · by_cases wb : b ∈ winners
    · have hm : fit j a b c d := by
        intro i
        have hi := h i
        omega
      have hz := matched wa wb hm (by omega)
      exact hz
    · by_cases wc : c ∈ winners
      · have hm : fit j a c b d := by
          intro i
          have hi := h i
          omega
        have hz := matched wa wc hm (by omega)
        rw [show pack (code a) (code b) (code c) (code d) = pack (code a) (code c) (code b) (code d) by unfold pack; ac_rfl]
        exact hz
      · by_cases wd : d ∈ winners
        · have hm : fit j a d b c := by
            intro i
            have hi := h i
            omega
          have hz := matched wa wd hm (by omega)
          rw [show pack (code a) (code b) (code c) (code d) = pack (code a) (code d) (code b) (code c) by unfold pack; ac_rfl]
          exact hz
        · have hz := too_dear a b c d (by omega) ha hb hc hd wb wc wd
          exfalso; omega
  · by_cases wb : b ∈ winners
    · by_cases wc : c ∈ winners
      · have hm : fit j b c a d := by
          intro i
          have hi := h i
          omega
        have hz := matched wb wc hm (by omega)
        rw [show pack (code a) (code b) (code c) (code d) = pack (code b) (code c) (code a) (code d) by unfold pack; ac_rfl]
        exact hz
      · by_cases wd : d ∈ winners
        · have hm : fit j b d a c := by
            intro i
            have hi := h i
            omega
          have hz := matched wb wd hm (by omega)
          rw [show pack (code a) (code b) (code c) (code d) = pack (code b) (code d) (code a) (code c) by unfold pack; ac_rfl]
          exact hz
        · have hz := too_dear b a c d (by omega) hb ha hc hd wa wc wd
          exfalso; omega
    · by_cases wc : c ∈ winners
      · by_cases wd : d ∈ winners
        · have hm : fit j c d a b := by
            intro i
            have hi := h i
            omega
          have hz := matched wc wd hm (by omega)
          rw [show pack (code a) (code b) (code c) (code d) = pack (code c) (code d) (code a) (code b) by unfold pack; ac_rfl]
          exact hz
        · have hz := too_dear c a b d (by omega) hc ha hb hd wa wb wd
          exfalso; omega
      · have hz := too_dear d a b c (by omega) hd ha hb hc wa wb wc
        exfalso; omega

theorem finish (L : List Col) (hl : L.length = 5) (hB : B ∈ L)
    (hv : ∀ X ∈ L, X.Nonempty ∧ X ⊆ D)
    (j : J) (hj : j ∈ D) (hm : mult L j = 4) (hn : ∀ i ∈ D, i ≠ j → mult L i = 1)
    (hp : (L.map price).sum ≤ 55943) : (L : Multiset Col).map code ∈ catalog := by
  obtain ⟨M,hlen,hsub,hcount,hperm,hsum⟩ := peel L hB
  obtain ⟨a,b,c,d,he⟩ := four M (by omega)
  subst M
  have ha := hv a (hsub a (by simp))
  have hb := hv b (hsub b (by simp))
  have hc := hv c (hsub c (by simp))
  have hd := hv d (hsub d (by simp))
  have h : fit j a b c d := by
    intro i
    have hc := hcount i
    simp only [mult_cons,show mult [] i = 0 from rfl,add_zero] at hc
    have ht : mult L i = target j i := by
      by_cases he : i = j
      · subst i; simp [target,hm]
      · by_cases hi : i ∈ D
        · simp [target,he,hi,hn i hi he]
        · have hz := mult_zero L i (fun T hT hh => hi ((hv T hT).2 hh))
          simp [target,he,hi,hz]
    omega
  rw [hsum price,fixed.2] at hp
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp
  have hz := finish_four j a b c d hj ha hb hc hd h (by omega)
  have he : (L : Multiset Col) = ([B,a,b,c,d] : List Col) :=
    Multiset.coe_eq_coe.mpr hperm
  rw [he]
  rw [show (([B,a,b,c,d] : List Col) : Multiset Col).map code =
      pack (code a) (code b) (code c) (code d) by
    unfold pack
    rw [← fixedCode_eq]
    rfl]
  exact hz
theorem inflate : ∀ j ∈ D,
    (∑ i, (target j i - 1)) = 3 ∧ (∑ i, (target j i - 1)^2) = 9 := by decide +kernel


theorem full_profile (L : List Col) (h : good L) :
    (∃ j ∈ D, mult L j = 4 ∧ ∀ k ∈ D, k ≠ j → mult L k = 1) ∧
    loss L = 3 ∧ (L.map price).sum ≤ 55943 := by
  have hs := supported L h
  refine ⟨hs,?_⟩
  obtain ⟨j,hj,hj',hn⟩ := hs
  have ht := h.1.2.2
  have he : mult L = target j := by
    funext i
    by_cases hij : i = j
    · subst i; simp [target,hj']
    by_cases hi : i ∈ D
    · simp [target,hij,hi,hn i hi hij]
    · have hz := mult_zero L i (fun T hT hh => hi ((ht T hT).2 hh))
      simp [target,hij,hi,hz]
  have hx := inflate j hj
  have hg : loss L = 3 := by rw [loss,he,hx.1]
  have hv : variance L = 9 := by rw [variance,he,hx.2]
  have hp := h.2.2.2
  rw [hg,hv] at hp
  change 100*(L.map price).sum + 1394204 ≤ 6988540 at hp
  exact ⟨hg,by omega⟩

theorem classifies (L : List Col) (h : good L) :
    (L : Multiset Col).map code ∈ catalog := by
  obtain ⟨⟨j,hj,hm,hn⟩,_,hp⟩ := full_profile L h
  exact finish L h.1.1 h.1.2.1 h.1.2.2 j hj hm hn hp


/- A reverse inclusion from actual column sets.  Check coverage, costs,
   and row counts on the representatives, then transfer along permutations. -/
def compress : List J → ℕ × ℕ
  | [] => (0,1372106318229590578480223323608351777)
  | j :: l =>
    let z := compress l
    (z.1 ||| one j,z.2 &&& available j)

set_option maxHeartbeats 150000 in
theorem compress_ok (l : List J) :
    compress l = (code l.toFinset,code (K l.toFinset)) := by
  induction l with
  | nil => decide +kernel
  | cons j l ih =>
    rw [compress,ih,List.toFinset_cons]
    simp only [add_one,available_ok,code_inter,← K_insert]


def m (L : List Col) (j : J) := L.countP fun T => j ∈ T
def f (L : List Col) := (L.map fun T => 100000/(K T).card).sum
def admissible (L : List Col) :=
  let e := ∑ j, (m L j-1)
  let v := ∑ j, (m L j-1)^2
  (L.length = 5 ∧ B ∈ L ∧ (∀ T ∈ L, T.Nonempty ∧ T ⊆ D)) ∧
  (∀ j ∈ D, ∃ T ∈ L, j ∈ T) ∧ (∀ j, m L j < 5) ∧
  100*f L + 29*((5369000*(24+e))^2 / (1250000*(120000+10000*e+20000*v+27*(24+e)^2))) ≤ 6988540

instance (L : List Col) : Decidable (admissible L) := by
  unfold admissible
  infer_instance

abbrev Bag := Multiset Col
def asBag (L : List Col) : Bag := ↑L

theorem transfer (L M : List Col) (h : asBag L = asBag M) (hg : admissible L) :
    admissible M := by
  have hp : L.Perm M := Multiset.coe_eq_coe.mp h
  have hm : m L = m M := by
    funext j
    unfold m
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
    exact (hp.filter _).length_eq
  have hf : f L = f M := (hp.map _).sum_eq
  unfold admissible at hg
  rw [hm,hf] at hg
  obtain ⟨⟨hl,hB,hT⟩,hcov,hn,hc⟩ := hg
  refine ⟨⟨hp.length_eq.symm.trans hl,hp.mem_iff.mp hB,?_⟩,?_,hn,hc⟩
  · exact fun T ht => hT T (hp.mem_iff.mpr ht)
  · intro j hj
    obtain ⟨T,ht,he⟩ := hcov j hj
    exact ⟨T,hp.mem_iff.mp ht,he⟩

def stamp (T : Col) := (∑ j ∈ T, (2 : ℕ)^j.val)^2
def label (M : Bag) := (M.map stamp).sum

theorem filtered_count (X : List Bag) (h : X.Nodup)
    (p : Bag → Prop) [DecidablePred p] :
    (X.toFinset.filter p).card = X.countP (fun a => p a) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    obtain ⟨ha,hX⟩ := List.nodup_cons.mp h
    have hn : a ∉ X.toFinset.filter p :=
      fun h => ha (List.mem_toFinset.mp (mem_filter.mp h).1)
    rw [List.toFinset_cons]
    by_cases hp : p a
    · have he : (insert a X.toFinset).filter p = insert a (X.toFinset.filter p) := by
        ext b
        by_cases hb : b = a <;> simp [hb,hp]
      rw [he,card_insert_of_notMem hn,ih hX]
      simp [hp]
    · have he : (insert a X.toFinset).filter p = X.toFinset.filter p := by
        ext b
        by_cases hb : b = a <;> simp [hb,hp]
      rw [he,ih hX]
      simp [hp]


abbrev Pair := ℕ × ℕ
abbrev Data := List (List J)
def realize (Y : Data) := B :: Y.map List.toFinset
def pair (T : Col) : Pair := (code T,code (K T))
def packed (Y : Data) : List Pair := (1393797945674574213621734609182988759467008,41538374868278657921732119160160289) :: Y.map compress

theorem packed_eq (Y : Data) : (realize Y).map pair = packed Y := by
  have he : pair B = (1393797945674574213621734609182988759467008,41538374868278657921732119160160289) := by decide +kernel
  have hh : pair ∘ List.toFinset = compress := by
    funext l
    exact (compress_ok l).symm
  rw [realize,List.map_cons,List.map_map,he,hh]
  rfl

def count (C : List Pair) (j : J) :=
  (C.map (fun p => (p.1 &&& one j) % 31)).sum
def expected (j i : J) :=
  if i = j then 4 else (1438757753445836954579026515488330948281377 &&& one i) % 31
def bill (C : List Pair) :=
  (C.map (fun p => 100000/(p.2%31))).sum

theorem expected_ok : ∀ i j : J, expected j i = target j i := by decide +kernel

theorem singleton_bit (T : Col) (j : J) :
    (code T &&& one j) % 31 = bit T j := by
  rw [one_ok,code_inter,col_size]
  by_cases hj : j ∈ T
  · have he : T ∩ {j} = {j} := Subset.antisymm (fun _ hx => (mem_inter.mp hx).2)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hj,mem_singleton_self _⟩))
    simp [he,bit,hj]
  · have he : T ∩ {j} = ∅ := by
      ext k
      by_cases hk : k = j <;> simp [hk,hj]
    simp [he,bit,hj]

theorem count_ok (L : List Col) (j : J) : count (L.map pair) j = m L j := by
  induction L with
  | nil => rfl
  | cons T L ih =>
    have he : m (T :: L) j = bit T j + m L j := by
      by_cases h : j ∈ T <;> simp [m,bit,h,Nat.add_comm]
    unfold count at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,he]
    rw [show (pair T).1 = code T from rfl,singleton_bit]

theorem bill_ok (L : List Col) : bill (L.map pair) = f L := by
  simp [bill,f,List.map_map,Function.comp_def,pair,row_size]

def validRow (C : List Pair) :=
  C.length = 5 ∧ (∀ p ∈ C, 0 < p.1%31) ∧ bill C ≤ 55943 ∧
  ((∀ i, count C i = expected 0 i) ∨ ∀ i, count C i = expected 8 i)

instance (C : List Pair) : Decidable (validRow C) := by
  unfold validRow
  infer_instance


theorem covered (L : List Col) (j : J) : 0 < m L j ↔ ∃ T ∈ L, j ∈ T := by
  induction L with
  | nil => simp [m]
  | cons X L ih =>
    have he : m (X :: L) j = bit X j + m L j := by
      by_cases h : j ∈ X <;> simp [m,bit,h,Nat.add_comm]
    rw [he]
    by_cases h : j ∈ X
    · exact ⟨fun _ => ⟨X,List.mem_cons_self ..,h⟩,fun _ => by simp [bit,h]⟩
    · simp [bit,h,ih]

theorem good_of_row (L : List Col) (hb : B ∈ L) (h : validRow (L.map pair)) :
    admissible L := by
  obtain ⟨hl,hn,hp,he⟩ := h
  rw [List.length_map] at hl
  rw [bill_ok] at hp
  have hw : ∃ j ∈ D, ∀ i, m L i = target j i := by
    rcases he with h|h
    · refine ⟨0,by decide +kernel,fun i => ?_⟩
      rw [← count_ok,← expected_ok]
      exact h i
    · refine ⟨8,by decide +kernel,fun i => ?_⟩
      rw [← count_ok,← expected_ok]
      exact h i
  obtain ⟨j,hj,he⟩ := hw
  unfold admissible
  refine ⟨⟨hl,hb,?_⟩,?_,?_,?_⟩
  · intro T ht
    have hc := hn (pair T) (List.mem_map.mpr ⟨T,ht,rfl⟩)
    rw [show (pair T).1 = code T from rfl,col_size] at hc
    refine ⟨card_pos.mp hc,?_⟩
    intro i hi
    have hh := (covered L i).mpr ⟨T,ht,hi⟩
    by_contra hd
    have hh' : i ≠ j := fun h => hd (h.symm ▸ hj)
    simp [he,target,hd,hh'] at hh
  · intro i hi
    apply (covered _ _).mp
    rw [he,target]
    split <;> simp [hi]
  · intro i
    rw [he,target]
    split
    · decide
    · split <;> decide
  · have hh := inflate j hj
    rw [show m L = target j from funext he,hh.1,hh.2]
    change 100*f L + 1394204 ≤ 6988540
    omega

def part0 : List Data :=
  [[[1,6,8,13,15,18,20,26,27],[8,21],[5,11],[0,8,14,17,25]],
   [[5,8,17,21,25,27],[6,11],[0,8,14,18,20],[1,8,13,15,26]],
   [[6,8,11,18,21,26],[1,5],[0,8,14,17,25],[8,13,15,20,27]],
   [[5,8,11,18,21,26],[1,6],[0,8,14,17,25],[8,13,15,20,27]],
   [[0,6,8,14,15,26],[5,18],[8,11,17,20,25],[1,8,13,21,27]]]

theorem part0_good : part0.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part1 : List Data :=
  [[[0,6,8,14,17,25],[1,5],[8,11,18,21,26],[8,13,15,20,27]],
   [[0,5,8,14,17,25],[1,6],[8,11,18,21,26],[8,13,15,20,27]],
   [[8,18],[1,5,8,13,21,27],[8,11,17,20,25],[0,6,14,15,26]],
   [[8,18],[1,6,8,13,15,26],[8,11,17,20,25],[0,5,14,21,27]],
   [[5,8],[1,8,13,18,21,27],[8,11,17,20,25],[0,6,14,15,26]]]

theorem part1_good : part1.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part2 : List Data :=
  [[[8,18],[0,5,6,14,21,27],[8,11,17,20,25],[1,8,13,15,26]],
   [[6,8],[0,5,14,18,21,27],[8,11,17,20,25],[1,8,13,15,26]],
   [[0,13,15],[0,14,18,21,25],[0,6,11,20,26],[0,1,5,17,27]],
   [[0,8,14,17,25],[8,11,18,21,26],[8,13,15,20,27],[1,5,6]],
   [[0,8,14,17,25],[6,8,18,21,26],[8,13,15,20,27],[1,5,11]]]

theorem part2_good : part2.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part3 : List Data :=
  [[[0,8,14,18,20],[5,8,17,21,25],[1,8,13,15,26],[6,11,27]],
   [[8,18,27],[8,11,17,20,25],[1,8,13,15,26],[0,5,6,14,21]],
   [[8,18,27],[1,5,8,13,21],[8,11,17,20,25],[0,6,14,15,26]],
   [[8,13,26],[1,6,8,18,20],[0,8,14,17,25],[5,11,15,21,27]],
   [[8,17,25],[0,8,14,18,20],[1,6,8,13,26],[5,11,15,21,27]]]

theorem part3_good : part3.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part4 : List Data :=
  [[[8,18,20],[0,8,14,17,25],[1,6,8,13,26],[5,11,15,21,27]],
   [[8,15,20],[0,8,14,17,25],[5,8,11,21,26],[1,6,13,18,27]],
   [[8,14,18],[8,11,17,20,25],[1,8,13,15,26],[0,5,6,21,27]],
   [[6,8,18],[8,11,17,20,25],[1,8,13,15,26],[0,5,14,21,27]],
   [[5,8,18],[8,11,17,20,25],[1,8,13,21,27],[0,6,14,15,26]]]

theorem part4_good : part4.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part5 : List Data :=
  [[[8,13,15],[0,8,14,17,25],[6,8,18,21,26],[1,5,11,20,27]],
   [[0,6,14,15,26],[0,13,18,20,27],[0,5,11,21],[0,1,17,25]],
   [[0,6,14,15,26],[0,13,18,20,27],[0,1,5,21],[0,11,17,25]],
   [[0,14,18,21,25],[0,6,11,20,26],[0,1,5,17],[0,13,15,27]],
   [[0,14,18,21,25],[0,6,11,20,26],[0,1,13,15],[0,5,17,27]]]

theorem part5_good : part5.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part6 : List Data :=
  [[[0,5,11,18,21],[0,6,14,15,26],[0,1,17,25],[0,13,20,27]],
   [[8,11,18,21,26],[8,13,15,20,27],[1,8,14,25],[0,5,6,17]],
   [[8,11,17,20,25],[1,8,13,15,26],[8,14,18,27],[0,5,6,21]],
   [[8,11,17,20,25],[1,8,13,15,26],[6,8,18,27],[0,5,14,21]],
   [[8,11,17,20,25],[1,8,13,15,26],[5,8,18,27],[0,6,14,21]]]

theorem part6_good : part6.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part7 : List Data :=
  [[[8,11,17,20,25],[1,8,13,15,26],[6,8,18,21],[0,5,14,27]],
   [[8,11,17,20,25],[1,8,13,15,26],[6,8,14,18],[0,5,21,27]],
   [[8,11,17,20,25],[1,8,13,15,26],[0,8,14,18],[5,6,21,27]],
   [[1,8,14,20,25],[8,11,18,21,26],[8,13,15,27],[0,5,6,17]],
   [[1,8,14,20,25],[8,11,18,21,26],[5,8,13,17],[0,6,15,27]]]

theorem part7_good : part7.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part8 : List Data :=
  [[[0,8,14,17,25],[1,8,18,20,27],[6,8,13,26],[5,11,15,21]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,8,21,26],[5,6,11,18]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,6,8,26],[5,11,18,21]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,8,18,21],[5,6,11,26]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,5,8,21],[6,11,18,26]]]

theorem part8_good : part8.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part9 : List Data :=
  [[[0,8,14,17,25],[8,13,15,20,27],[1,6,8,18],[5,11,21,26]],
   [[0,8,14,17,25],[8,11,18,21,26],[8,13,15,20],[1,5,6,27]],
   [[0,8,14,17,25],[1,8,13,15,26],[6,8,18,21],[5,11,20,27]],
   [[0,8,14,17,25],[1,8,13,15,26],[6,8,18,20],[5,11,21,27]],
   [[0,8,14,18,20],[1,8,13,15,26],[8,17,21,25],[5,6,11,27]]]

theorem part9_good : part9.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part10 : List Data :=
  [[[0,8,14,18,20],[1,8,13,15,26],[8,11,17,25],[5,6,21,27]],
   [[0,8,14,18,20],[1,8,13,15,26],[6,8,17,25],[5,11,21,27]],
   [[1,8,11,15,20],[0,8,14,17,25],[5,8,21,26],[6,13,18,27]],
   [[1,8,13,21,27],[0,6,14,15,26],[5,8,18,20],[8,11,17,25]],
   [[1,8,13,21,27],[0,6,14,15,26],[5,8,11,18],[8,17,20,25]]]

theorem part10_good : part10.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part11 : List Data :=
  [[[1,8,18,20,27],[0,6,14,15,26],[5,8,13,21],[8,11,17,25]],
   [[8,13,15,20,27],[0,5,11,18,21],[8,14,17,25],[1,6,8,26]],
   [[8,13,15,20,27],[0,5,11,18,21],[1,8,14,25],[6,8,17,26]],
   [[1,8,13,15,26],[0,5,14,21,27],[6,8,18,20],[8,11,17,25]],
   [[1,8,13,15,26],[0,5,14,21,27],[6,8,11,18],[8,17,20,25]]]

theorem part11_good : part11.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part12 : List Data :=
  [[[8,11,17,20,25],[0,5,14,21,27],[1,6,8,18],[8,13,15,26]],
   [[8,11,17,20,25],[0,5,14,21,27],[1,8,13,15],[6,8,18,26]],
   [[8,11,17,20,25],[0,6,14,15,26],[5,8,18,21],[1,8,13,27]],
   [[8,11,17,20,25],[0,6,14,15,26],[5,8,13,21],[1,8,18,27]],
   [[8,11,17,20,25],[0,6,14,15,26],[1,8,13,21],[5,8,18,27]]]

theorem part12_good : part12.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part13 : List Data :=
  [[[1,8,14,20,25],[5,11,15,21,27],[6,8,13,17],[0,8,18,26]],
   [[1,8,14,20,25],[0,6,15,21,27],[5,8,13,17],[8,11,18,26]],
   [[1,8,14,20,25],[0,5,11,18,21],[6,8,17,26],[8,13,15,27]],
   [[1,8,14,20,25],[0,5,11,18,21],[6,8,15,26],[8,13,17,27]],
   [[0,8,14,17,25],[5,11,15,21,27],[6,8,18,20],[1,8,13,26]]]

theorem part13_good : part13.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part14 : List Data :=
  [[[0,8,14,17,25],[5,11,15,21,27],[1,8,18,20],[6,8,13,26]],
   [[0,8,14,17,25],[1,5,11,20,27],[6,8,18,21],[8,13,15,26]],
   [[0,8,14,17,25],[1,6,13,18,27],[8,11,15,20],[5,8,21,26]],
   [[0,8,14,18,20],[1,5,17,21,27],[8,11,15,25],[6,8,13,26]],
   [[0,8,14,18,20],[5,11,15,21,27],[6,8,17,25],[1,8,13,26]]]

theorem part14_good : part14.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def rows := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14

def families := rows.map realize

theorem all_good : rows.all (fun Y => decide (validRow (packed Y))) = true := by
  simp only [rows,List.all_append,Bool.and_true,
    part0_good,
    part1_good,
    part2_good,
    part3_good,
    part4_good,
    part5_good,
    part6_good,
    part7_good,
    part8_good,
    part9_good,
    part10_good,
    part11_good,
    part12_good,
    part13_good,
    part14_good]

def stamps : List ℕ :=
  [128731343069747349,
   119923620786427797,
   110782610708435989,
   110782606262326421,
   110813474542229525,
   110782606130091157,
   110782603973154005,
   110813448999425685,
   110814546778363605,
   110884912826570261,
   110814555633559125,
   110886014912009685,
   110498805730697948,
   110782601816220949,
   110782326165681173,
   110318776832448405,
   110317619059041877,
   110318659640120981,
   110746032206190741,
   110744979970955413,
   110746040892627093,
   110526354435298453,
   110810097462715989,
   110814538216740309,
   110813440291526165,
   110771739142599701,
   110532005959885404,
   110532135219290844,
   110474607348081372,
   110498805193466460,
   110462183767073372,
   110773801453430357,
   110321956981220949,
   110317636001961429,
   110317627530499605,
   110252620259235285,
   110810080050091477,
   110810097190643605,
   110562643685484117,
   110560395039757845,
   110525649214445461,
   110746034656946069,
   110465675390032021,
   110465911337691029,
   110499993009313813,
   110746285888182421,
   110490089310430485,
   110460568489531285,
   110741497401415573,
   110318783132411797,
   110740033391241109,
   110740440623716245,
   110526074862892949,
   110743342197397013,
   110813299094607381,
   110530036989285909,
   110465675327350485,
   110474467008030165,
   110744440189720021,
   110814397019952597,
   110814537949189845,
   110844233352189397,
   110251555615823381,
   110318660169618965,
   110318668112090645,
   110841172224874389,
   110840898552747541,
   110263309240083925,
   110276504977647061,
   110746032469415829,
   110746040629401493,
   110460568762004501,
   110526075396510869,
   110764762824512533,
   110744975691716501]


def familiesM := families.map asBag
def sample := familiesM.toFinset
theorem stamps_eq : familiesM.map label = stamps := by decide +kernel

theorem distinct : familiesM.Nodup := by
  apply List.Nodup.of_map label
  rw [stamps_eq]
  decide +kernel

theorem number : sample.card = 75 := by
  rw [sample,List.toFinset_card_of_nodup distinct]
  decide +kernel

def freq (j : J) := (sample.filter fun M => M.countP (fun T => j ∈ T) = 4).card
def widths (d : List ℕ) :=
  (sample.filter fun M => M.map Finset.card = (d : Multiset ℕ)).card

theorem freq0 : freq 0 = 6 := by
  rw [freq,sample,filtered_count _ distinct]
  decide +kernel

theorem freq8 : freq 8 = 69 := by
  rw [freq,sample,filtered_count _ distinct]
  decide +kernel

theorem widths1 : widths [2,2,5,9,9] = 1 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem widths2 : widths [2,5,5,6,9] = 11 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem widths3 : widths [3,5,5,5,9] = 14 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem widths4 : widths [4,4,5,5,9] = 49 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem valid (L : List Col) (h : asBag L ∈ sample) : admissible L := by
  obtain ⟨M,hm,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  apply transfer M L he
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hm
  have hh : validRow (packed Y) := of_decide_eq_true (List.all_eq_true.mp all_good Y hy)
  rw [← packed_eq] at hh
  exact good_of_row (realize Y) (List.mem_cons_self ..) hh



def labelOf (M : Bag) : Label := M.map code

theorem label_inj : Function.Injective labelOf := by
  have hc : Function.Injective (code : Col → ℕ) := fun _ _ he => col_inj he
  let d := Function.invFun (code : Col → ℕ)
  have he : d ∘ (code : Col → ℕ) = id := funext (Function.leftInverse_invFun hc)
  have hinv (M : Bag) : (labelOf M).map d = M := by
    unfold labelOf
    rw [Multiset.map_map,he]
    simp
  intro M N heq
  exact (hinv M).symm.trans ((congrArg (Multiset.map d) heq).trans (hinv N))


/- Any collection of 75 valid representatives accounts for all labels.
   This avoids checking the large multisets for equality twice. -/
theorem complete_catalog (R : Finset Bag) (hr : R.card = 75)
    (hs : ∀ M ∈ R, labelOf M ∈ catalog) (M : Bag) (h : labelOf M ∈ catalog) :
    M ∈ R := by
  have hsub : R.image labelOf ⊆ catalog.toFinset := by
    intro t ht
    obtain ⟨N,hn,rfl⟩ := mem_image.mp ht
    exact List.mem_toFinset.mpr (hs N hn)
  have he : R.image labelOf = catalog.toFinset := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective _ label_inj,hr]
    exact (List.toFinset_card_le catalog).trans (show catalog.length ≤ 75 by decide +kernel)
  have ht : labelOf M ∈ R.image labelOf := by rw [he]; exact List.mem_toFinset.mpr h
  obtain ⟨N,hn,hN⟩ := mem_image.mp ht
  exact label_inj hN ▸ hn


theorem represented (hc : ∀ L : List Col, good L → (L : Multiset Col).map code ∈ catalog)
    (L : List Col) : good L ↔ (L : Bag) ∈ sample := by
  constructor
  · intro h
    have hs : ∀ M ∈ sample, labelOf M ∈ catalog := by
      intro M hm
      change M ∈ (families.map asBag).toFinset at hm
      obtain ⟨A,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact hc A (valid A hm)
    exact complete_catalog sample number hs L (hc L h)
  · intro h
    exact valid L h

theorem solution :
    let table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let allow := fun (i : Fin 25) (j : Fin 30) => (table.getD i.val 0).testBit j.val = false
    let Block := Finset (Fin 30)
    let domain : Block := Finset.univ.filter (fun j => allow 23 j)
    let fixed : Block := {2,4,7,8,12,19,23,24,28}
    let rows := fun T : Block => (Finset.univ.filter (fun i : Fin 25 => ∀ j ∈ T, allow i j)).erase 10
    let hits := fun (L : List Block) (j : Fin 30) => L.countP (fun T => decide (j ∈ T))
    let loss := fun (L : List Block) => ∑ j : Fin 30, (hits L j - 1)
    let charge := fun (L : List Block) =>
      let h := loss L
      let v := ∑ j : Fin 30, (hits L j - 1)^2
      let p := (L.map (fun T => 100000 / (rows T).card)).sum
      100*p + 29 * ((5369000*(24+h))^2 / (1250000*(120000 + 10000*h + 20000*v + 27*(24+h)^2)))
    let valid := fun (L : List Block) => L.length = 5 ∧ fixed ∈ L ∧
      (∀ T ∈ L, T.Nonempty ∧ T ⊆ domain) ∧ (∀ j ∈ domain, ∃ T ∈ L, j ∈ T) ∧
      (∀ j : Fin 30, hits L j < 5) ∧ charge L ≤ 6988540
    ∃ patterns : Finset (Multiset Block),
      let freq := fun j : Fin 30 => (patterns.filter fun M => M.countP (fun T => j ∈ T) = 4).card
      let shape := fun widths : List ℕ => (patterns.filter fun M => M.map (fun T => T.card) = (widths : Multiset ℕ)).card
      
      patterns.card = 75 ∧ freq 0 = 6 ∧ freq 8 = 69 ∧
      shape [2,2,5,9,9] = 1 ∧ shape [2,5,5,6,9] = 11 ∧ shape [3,5,5,5,9] = 14 ∧ shape [4,4,5,5,9] = 49 ∧
      ∀ L : List Block, (valid L ↔ (L : Multiset Block) ∈ patterns) := by
  intro table₀ allow₀ Block₀ domain₀ fixed₀ rows₀ hits₀ loss₀ charge₀ valid₀
  refine ⟨sample,number,freq0,freq8,widths1,widths2,widths3,widths4,?_⟩
  intro L
  have he := represented classifies L
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact he.mp ⟨⟨a,b,c⟩,d,e,f⟩
  · intro h
    obtain ⟨⟨a,b,c⟩,d,e,f⟩ := he.mpr h
    exact ⟨a,b,c,d,e,f⟩

end Repeated
