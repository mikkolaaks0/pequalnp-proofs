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

/-!
## A singleton parallel opening cannot belong to a 14-rectangle cover

This proof works for every column j and every parallel set A containing j.
Count the singleton at every eligible point and count only A ∖ {j} at
points eligible for the other opening. The contribution at a row is t≤4.
If k = |A|−1, then precisely 20−5k rows are eligible for the latter.
No lower bound on |A| is needed.

1. The first two incidence moments and parity bound the width of
   every further rectangle as a function of its height.
2. Work with orthogonal projectors over the rationals. On column
   coordinates, remove the two openings, all remaining supports, and
   the five independent contrasts of parallel classes. The trace is
   at least 11. For the individual row estimates keep the singleton
   vector and the variance correction for its own class. On point
   coordinates the trace is at least 9 after killing four contrasts
   of this class. Its five omitted columns then contribute exactly
   the all-ones correction.
3. Two tables assign prices for widths and heights. The kernel checks
   every transition of the proposed dynamic-programming lower bounds,
   and verifies the associated Gram inequalities over the integers.
   Row prices total at least 24,213,005 + 5,500,000 and column prices
   at least 25 × 111,728 + 4,500 × 74. Together they exceed
   12 × 2,733,795 by 33,665. The latter is the geometric upper bound.
-/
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


def upper (n : ℕ) : ℕ :=
  ([25,20,16,13,11,10,8,7,6,6,5,4,4,3,3,3,2,2,2,2,1,1,1,1,1,0,0,0,0,0,0] : List ℕ).getD n 0

private theorem boundTable : ∀ i : Fin 26, ∀ j : Fin 31, let k := i.val
    let n := j.val
    0 < k → 0 < n →
    3*(6*k) ≤ (k+5)*k + 2*(30-n) →
    5*(6*k) ≤ (k+5)*k + 6*(30-n) →
    7*(6*k) ≤ (k+5)*k + 12*(30-n) →
    3*(5*n) ≤ n*n + 4*n + 2*(25-k) →
    (k = 7 → n ≤ 7) → (k = 8 → n ≤ 6) → (k = 9 → n ≤ 5) →
    k ≤ upper n := by decide +kernel

open OddLines in
theorem planeRange (A : Plane) (R : Row) (T : Col) (hr : 0 < R.card) (ht : 0 < T.card)
    (miss : ∀ p ∈ R, ∀ j ∈ T, A.a p j = 0) :
    R.card ≤ upper T.card := by
  have rm : R.card ≤ 25 := by simpa [P] using card_le_univ R
  have tm : T.card ≤ 30 := by simpa [J] using card_le_univ T
  have aa := (line_counts A (mark R) (mark_le R)).1
  obtain ⟨a,b⟩ := pointSupport A (mark R) (mark_le R)
  have c := lineSupport A (mark T) (mark_le T)
  obtain ⟨d,e,f⟩ := meets A (mark R) (mark_le R)
  obtain ⟨g,h⟩ := avoid A R T miss
  rw [mark_sum] at a b c aa d e f
  refine boundTable ⟨R.card,Nat.lt_succ_of_le rm⟩ ⟨T.card,Nat.lt_succ_of_le tm⟩ hr ht ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only
  · omega
  · omega
  · omega
  · omega
  · intro j; have := d j; omega
  · intro j; have := e j; omega
  · intro j; have := f j; omega



end Repeated

namespace Price
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/- Tables of lower bounds on the sum of prices for a prescribed
   number of terms and sum of widths. Each lower bound occupies 24
   bits. The proof checks the initial state and every transition. -/
def scan (n : ℕ) (f : ℕ → Bool) := (List.range n).all f

theorem use_scan {n i : ℕ} {f : ℕ → Bool} (h : scan n f = true)
    (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

def cap (t : ℕ) := if t = 1 then 33 else 43
def maxW (t : ℕ) := if t = 1 then 20 else 24
def read (b i : ℕ) := (b >>> (24*i)) % 16777216


def rates (t : ℕ) :=
  if t = 0 then 258499115166747199995306903035398688361782704779706812702913528765858283104682132630434610462413664948759110693395378541192091363610147850091768822497596282443439516124852292419584 else 348792985017714127047893890504890820522582152285142125699866160863109971537600155106255640453615964223599857448541496164886049246285018185296263512064

def slab (t d : ℕ) :=
      if t = 0 then (if d = 0 then 460209469955374851339624569110063956778542975233856596622244352423860372591754408315971761702820173190039499643917841642427621738171275796921931147996952849946042565311710371751740415199758800903957485605078217564197152565417420440773025252950794191051748608559404360157675622605443877001412822152092965750702080000000 else 
      if d = 1 then 460209469955374851339624569110063956778542975233856596622244352423860372591754408315971761702820173190039499643917841642427621738171275794707126101012238702803336476505995293011863975572937533710620456879330884711219955921173814675342084116493802801174790720615223061462562851141802678161162693816877142832984142419584 else 
      if d = 2 then 86157425478042100864755604125542715415352347025784969273266434205022034689509084275320073081610659593479106760447471184252160788948042126160671767080129923259441542550720482194054367110303180829345570451202582696053333488447953840685535633556202501738188768759217909922241498604933298031085276141369250311425217828480 else 
      if d = 3 then 87362944201196701957094834332242265333871919474404718631861829494825334635882343704575279666411369647055186636766500339973072481490065899971113979497379032047185560856512042567621935627230809363162185203716857174833310921714621037779337836546539510008486766010714512752297867085797800858986216545951581951940225439360 else 
      if d = 4 then 89235996731173553594556619633819527626537514767491751610773436943013448152674728806394947964157764104739994953486376884273426259808493298585475565333900196737310020678912106693874020093344584602336770137729937544116454529057016827649394994185349634059626047119253870699155616565944844364597419520412203151293213611648 else 
      if d = 5 then 90895281957245807402121302066051178793523327322710681099361082933828522858237697567000530582649435168917009599415827146332476222251012895025732216722897293020945455068465058579776457752701886817694709449670537178913566962570573676221975237940800237899723394728634251827551623805289869048532901610150223570838278936192 else 
      if d = 6 then 92255062870250370973720864057181165613334229324312568265913528756394666168571012111817864432941438921507172613361112340153790482553493074237131580055953108465977227252114054057266486647814995043976345619773878624321820822998474508665613567057441493596891852721808238538529218355095718790403130639850260642819997210240 else 
      if d = 7 then 93482763774019453794418711946656703207921996480372232920074697376928673112153462229358843994287542994827502355555362174170904695350399237980651205296288098060857623195434513638471807664377932794323830286668941825330107912021474638270156110415240589232020290632789635329910720563462269765316113071640508058611763156608 else 
      if d = 8 then 96401090025917047005408047108364084655333113210023566995634308725321489753160085865515280331833112977305641790728803113514389872612594590022352667135846532136024019285371543102602271987673247576158722763465834689071215549135614756854625187626393019800658391228538409494368247177335772776603472590060034544674834781824 else 
      if d = 9 then 98313996671828399301992663545054481547031227772449897717823290917907864953049220738064384500924574102696837795303169833331772121559495205635573453196615616517287014491045998590397524000155854625287117284786226866804195911749685835873196287869952148454148687717361386404195658010949242816003503405561820162889327613568 else 
      if d = 10 then 99673731567825004652285880055640680174926498355061513679067026476127259478687451145253743701140249438121349193205221985992163985470728883087076279535547639057904188269152137464098007245179516426261728986081560655456991703852239737302721877595568283975458016214321031620277927124488431342171449503871683562881643222656 else 
      if d = 11 then 100967472530532683764314477273975574530481558627118240222219356253467936914760562812933871163271597704302257006660406792586590972884518773001119271628161021372387942040442757807045041081482024048194464127228807289233720308482812468535481826506628465429411413622511693068927696236463354148617488108301539768854017250944 else 
      if d = 12 then 103951838841371616562963352922950688280072325381284793275130638960098665520307433194692316878901388208721737729429759432054592874583939242434441588008268300089312423552923913799273625202455163625327312940248560304706621208973641967070971001504336827476062894027283022762648344434201993702298473550486675552865044960896 else 0) else 
      if t = 1 then (if d = 0 then 260469329309551155961282708099472022617388452977025899232816144963134789902624682010231484019438376392105992931872924586030380194331637706202544881403470884709346722403587519205920826874732572673496436266377622476359803974249634022796820480000000 else 
      if d = 1 then 260469329309551155961282708099472022617388452977025899232816144963134789902624682010231484019407507697727143478582608492424008168193376442086728293515141210276292343243302708503127054723198980680729446835889542109988222496117765820168497553512064 else 
      if d = 2 then 4669850412301752886272991057149813617433559450517632040333003764279457211335948508703954014726544279290886649365995117795400828779784245032232360279784530202721751414436047343027775536809582537674524555378237298213202552559808282523565421008512 else 
      if d = 3 then 4710796189895785338556395301369046415540486026413940217326096923678917829094967148027296099623411482233034370964786630242990112003759604380813503905916069476737023050990757457845535714092707282137937458976684766138433146389025494258940049397376 else 
      if d = 4 then 4780289402813455069911608551665589466622531940471418715796794754221691138050701150680736449448403454006146721936205012005087150558211217197193891428285992078537991688140156700530113313149759248724139273394300424130971351151778832133271731082880 else 
      if d = 5 then 4780315449746386025027204679938042548777039852491040822601382716029841074839612678238406134987741200854477226368677592365030286136787883196489688384219740839531261878600917890263879811454839209581365747609688248177343493101955268707396491974272 else 
      if d = 6 then 4780341496679316980142839886605573164849233299420721782510364260227864083718949505524218207669154735208431244091828297531948356080343659029770526031275954810799307704294739989358361714757883196638866805260589332875170448082895211425513602586240 else 
      if d = 7 then 4789822579702621196750337896073552715740320788928191291887547968446883005167804549650836421218232030837387639918386934474089500321899971293397014129188187190289548169460439926052815144707830689208574845982227713632425754704467229365128819938944 else 
      if d = 8 then 4789848637635142958705979992242673783913851626990405627020708980668349466849706475565702677789447569314469395655362922269781352359427875791320699419467932999687617898002799446436355714920939896130236152716542322779374625664943760310305111447168 else 
      if d = 9 then 4974417195446043642474935152225220842587801007033873858356375211564798041135260745134728663942851882851473260338183762479086492914850203104258843169784021344614187297795472405991285624779962163580290293707045948843630553692940942129876749031040 else 
      if d = 10 then 5009033568049085692763221665083617156356175924039013018445300575274335601442620147291081506608755181035449782371042983540467295128895667110691634261694731181110328845429163778607172331832733789797322722074239725215888116037982001560111535396480 else 
      if d = 11 then 5022473785205475734724448292054842357074357605308165058437190148585594184412429409920929395213624649902532975121297368227122197508994349441456411753028621345225116434973723168722940512179851362701582992349183331262112203062023975426066407265920 else 
      if d = 12 then 5031954868228779951331946301522821907965445094815634567814373856804613105861284454047547608762701945531489370947856005169263341750550661705082899850940853725009298301558951083044277073133732285178445338672721028943672626208184425817432389097088 else 0) else 0


def unitCost (t w : ℕ) := read (rates t) w
def bound (t d S : ℕ) := read (slab t d) S

def validSteps (t d : ℕ) : Bool :=
    scan (cap t + 1) fun s =>
      scan (maxW t) fun k =>
        decide (cap t < s + (k+1)) ||
        decide (bound t (d+1) (s+(k+1)) ≤ bound t d s + unitCost t (k+1))


private theorem ticket_0_0 : validSteps 0 0 = true := by decide +kernel
private theorem ticket_0_1 : validSteps 0 1 = true := by decide +kernel
private theorem ticket_0_2 : validSteps 0 2 = true := by decide +kernel
private theorem ticket_0_3 : validSteps 0 3 = true := by decide +kernel
private theorem ticket_0_4 : validSteps 0 4 = true := by decide +kernel
private theorem ticket_0_5 : validSteps 0 5 = true := by decide +kernel
private theorem ticket_0_6 : validSteps 0 6 = true := by decide +kernel
private theorem ticket_0_7 : validSteps 0 7 = true := by decide +kernel
private theorem ticket_0_8 : validSteps 0 8 = true := by decide +kernel
private theorem ticket_0_9 : validSteps 0 9 = true := by decide +kernel
private theorem ticket_0_10 : validSteps 0 10 = true := by decide +kernel
private theorem ticket_0_11 : validSteps 0 11 = true := by decide +kernel
private theorem ticket_0 (d : ℕ) (hd : d < 12) : validSteps 0 d = true := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket_0_0
  · exact ticket_0_1
  · exact ticket_0_2
  · exact ticket_0_3
  · exact ticket_0_4
  · exact ticket_0_5
  · exact ticket_0_6
  · exact ticket_0_7
  · exact ticket_0_8
  · exact ticket_0_9
  · exact ticket_0_10
  · exact ticket_0_11
private theorem ticket_1_0 : validSteps 1 0 = true := by decide +kernel
private theorem ticket_1_1 : validSteps 1 1 = true := by decide +kernel
private theorem ticket_1_2 : validSteps 1 2 = true := by decide +kernel
private theorem ticket_1_3 : validSteps 1 3 = true := by decide +kernel
private theorem ticket_1_4 : validSteps 1 4 = true := by decide +kernel
private theorem ticket_1_5 : validSteps 1 5 = true := by decide +kernel
private theorem ticket_1_6 : validSteps 1 6 = true := by decide +kernel
private theorem ticket_1_7 : validSteps 1 7 = true := by decide +kernel
private theorem ticket_1_8 : validSteps 1 8 = true := by decide +kernel
private theorem ticket_1_9 : validSteps 1 9 = true := by decide +kernel
private theorem ticket_1_10 : validSteps 1 10 = true := by decide +kernel
private theorem ticket_1_11 : validSteps 1 11 = true := by decide +kernel
private theorem ticket_1 (d : ℕ) (hd : d < 12) : validSteps 1 d = true := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ticket_1_0
  · exact ticket_1_1
  · exact ticket_1_2
  · exact ticket_1_3
  · exact ticket_1_4
  · exact ticket_1_5
  · exact ticket_1_6
  · exact ticket_1_7
  · exact ticket_1_8
  · exact ticket_1_9
  · exact ticket_1_10
  · exact ticket_1_11

theorem steps (t d : ℕ) (ht : t ≤ 1) (hd : d < 12) : validSteps t d = true := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
  · exact ticket_0 d hd
  · exact ticket_1 d hd

theorem extend (t d s w : ℕ) (ht : t ≤ 1) (hd : d < 12)
    (hw : 1 ≤ w) (hk : w ≤ maxW t) (hs : s + w ≤ cap t) :
    bound t (d+1) (s+w) ≤ bound t d s + unitCost t w := by
  obtain ⟨k,rfl⟩ : ∃ k, w = k + 1 := ⟨w-1,by omega⟩
  have he := use_scan (use_scan (steps t d ht hd)
    (show s < cap t + 1 by omega)) (show k < maxW t by omega)
  simpa [not_lt.mpr hs] using he

theorem lower {α : Type} (t : ℕ) (ht : t ≤ 1) (A : Finset α) (w : α → ℕ)
    (hd : A.card ≤ 12) (hw : ∀ i ∈ A, 1 ≤ w i ∧ w i ≤ maxW t)
    (hs : (∑ i ∈ A, w i) ≤ cap t) :
    bound t A.card (∑ i ∈ A, w i) ≤ ∑ i ∈ A, unitCost t (w i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h : ∀ i : Fin 2, bound i.val 0 0 = 0 := by decide +kernel
    have hh : bound t 0 0 = 0 := h ⟨t,by omega⟩
    simp [hh]
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at hd ⊢
    rw [sum_insert ha,add_comm] at hs
    have hh := ih (by omega) (fun i hi => hw i (mem_insert_of_mem hi)) (by omega)
    rw [sum_insert ha,sum_insert ha,add_comm (w a),add_comm (unitCost t (w a))]
    have hv := hw a (mem_insert_self ..)
    exact (extend _ _ _ _ ht hd hv.1 hv.2 hs).trans (Nat.add_le_add_right hh _)


def base (t : ℕ) := if t=0 then 1066843 else if t=1 then 1003065 else if t=2 then 932137
  else if t=3 then 884814 else 828233
def peak (t d : ℕ) := if t≤1 then d-1 else d
def active (t : ℕ) := if t=0 then 0 else 1
def q (n b : ℕ) :=
  let k := min n b
  min (n*k) (k*k+(n-k)*(n-k))
def rate (w u : ℕ) := unitCost 0 w + 5423*u


/- The six arguments following L are Gram entries multiplied by
   750, in the order xx, zz, mm, xz, xm, zm. The third entry may
   overestimate the true squared norm. -/
def good (L : ℕ) (x z m xz xm zm : ℤ) : Bool :=
  let y := (9*(L:ℤ)-25*xz)*m + 25*xm*zm
  let b := z*m-zm*zm
  decide (0 < m) && decide (0 < b) && decide (0 < y) &&
    decide (625 * (x*m-xm*xm)*b ≤ y*y)


def sharp (L t d n E : ℕ) : Bool :=
  let s := (n : ℤ)+E
  let X := (active t:ℤ)
  let Z := 24*X-19
  let R := 30*X-6*(E:ℤ)+s
  let m := (24+2*s)*750 + 600*(q n (d-1):ℤ) + 750*(q E (peak t d):ℤ)
           - 150*(E:ℤ)*E + 25*s*s-R*R
  good L (18000-900*X*X) (2074500-900*Z*Z) m
    (90000-900*X*Z) ((24+s)*750-30*X*R) ((120+5*s)*750-30*Z*R)

def checkRow (t d W u : ℕ) : Bool :=
  let n := W-u-20
  let E := u+t-4
  let v := bound 0 d W + 5423*u
  let L := v - base t
  decide (u+t < 4) || decide (d=1 ∧ 0<n) ||
    (decide (base t ≤ v) && (decide (800000 ≤ L) || sharp L t d n E))

def verifyRows (t k : ℕ) : Bool :=
  scan 24 fun W => scan (W+1) fun u => checkRow t (k+1) (W+20) u

private theorem rtest_0_0 : verifyRows 0 0 = true := by decide +kernel
private theorem rtest_0_1 : verifyRows 0 1 = true := by decide +kernel
private theorem rtest_0_2 : verifyRows 0 2 = true := by decide +kernel
private theorem rtest_0_3 : verifyRows 0 3 = true := by decide +kernel
private theorem rtest_0_4 : verifyRows 0 4 = true := by decide +kernel
private theorem rtest_0_5 : verifyRows 0 5 = true := by decide +kernel
private theorem rtest_0_6 : verifyRows 0 6 = true := by decide +kernel
private theorem rtest_0_7 : verifyRows 0 7 = true := by decide +kernel
private theorem rtest_0_8 : verifyRows 0 8 = true := by decide +kernel
private theorem rtest_0_9 : verifyRows 0 9 = true := by decide +kernel
private theorem rtest_0_10 : verifyRows 0 10 = true := by decide +kernel
private theorem rtest_0_11 : verifyRows 0 11 = true := by decide +kernel
private theorem rtest_0 (d : ℕ) (hd : d < 12) : verifyRows 0 d = true := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rtest_0_0
  · exact rtest_0_1
  · exact rtest_0_2
  · exact rtest_0_3
  · exact rtest_0_4
  · exact rtest_0_5
  · exact rtest_0_6
  · exact rtest_0_7
  · exact rtest_0_8
  · exact rtest_0_9
  · exact rtest_0_10
  · exact rtest_0_11
private theorem rtest_1_0 : verifyRows 1 0 = true := by decide +kernel
private theorem rtest_1_1 : verifyRows 1 1 = true := by decide +kernel
private theorem rtest_1_2 : verifyRows 1 2 = true := by decide +kernel
private theorem rtest_1_3 : verifyRows 1 3 = true := by decide +kernel
private theorem rtest_1_4 : verifyRows 1 4 = true := by decide +kernel
private theorem rtest_1_5 : verifyRows 1 5 = true := by decide +kernel
private theorem rtest_1_6 : verifyRows 1 6 = true := by decide +kernel
private theorem rtest_1_7 : verifyRows 1 7 = true := by decide +kernel
private theorem rtest_1_8 : verifyRows 1 8 = true := by decide +kernel
private theorem rtest_1_9 : verifyRows 1 9 = true := by decide +kernel
private theorem rtest_1_10 : verifyRows 1 10 = true := by decide +kernel
private theorem rtest_1_11 : verifyRows 1 11 = true := by decide +kernel
private theorem rtest_1 (d : ℕ) (hd : d < 12) : verifyRows 1 d = true := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rtest_1_0
  · exact rtest_1_1
  · exact rtest_1_2
  · exact rtest_1_3
  · exact rtest_1_4
  · exact rtest_1_5
  · exact rtest_1_6
  · exact rtest_1_7
  · exact rtest_1_8
  · exact rtest_1_9
  · exact rtest_1_10
  · exact rtest_1_11
private theorem rtest_2_0 : verifyRows 2 0 = true := by decide +kernel
private theorem rtest_2_1 : verifyRows 2 1 = true := by decide +kernel
private theorem rtest_2_2 : verifyRows 2 2 = true := by decide +kernel
private theorem rtest_2_3 : verifyRows 2 3 = true := by decide +kernel
private theorem rtest_2_4 : verifyRows 2 4 = true := by decide +kernel
private theorem rtest_2_5 : verifyRows 2 5 = true := by decide +kernel
private theorem rtest_2_6 : verifyRows 2 6 = true := by decide +kernel
private theorem rtest_2_7 : verifyRows 2 7 = true := by decide +kernel
private theorem rtest_2_8 : verifyRows 2 8 = true := by decide +kernel
private theorem rtest_2_9 : verifyRows 2 9 = true := by decide +kernel
private theorem rtest_2_10 : verifyRows 2 10 = true := by decide +kernel
private theorem rtest_2_11 : verifyRows 2 11 = true := by decide +kernel
private theorem rtest_2 (d : ℕ) (hd : d < 12) : verifyRows 2 d = true := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rtest_2_0
  · exact rtest_2_1
  · exact rtest_2_2
  · exact rtest_2_3
  · exact rtest_2_4
  · exact rtest_2_5
  · exact rtest_2_6
  · exact rtest_2_7
  · exact rtest_2_8
  · exact rtest_2_9
  · exact rtest_2_10
  · exact rtest_2_11
private theorem rtest_3_0 : verifyRows 3 0 = true := by decide +kernel
private theorem rtest_3_1 : verifyRows 3 1 = true := by decide +kernel
private theorem rtest_3_2 : verifyRows 3 2 = true := by decide +kernel
private theorem rtest_3_3 : verifyRows 3 3 = true := by decide +kernel
private theorem rtest_3_4 : verifyRows 3 4 = true := by decide +kernel
private theorem rtest_3_5 : verifyRows 3 5 = true := by decide +kernel
private theorem rtest_3_6 : verifyRows 3 6 = true := by decide +kernel
private theorem rtest_3_7 : verifyRows 3 7 = true := by decide +kernel
private theorem rtest_3_8 : verifyRows 3 8 = true := by decide +kernel
private theorem rtest_3_9 : verifyRows 3 9 = true := by decide +kernel
private theorem rtest_3_10 : verifyRows 3 10 = true := by decide +kernel
private theorem rtest_3_11 : verifyRows 3 11 = true := by decide +kernel
private theorem rtest_3 (d : ℕ) (hd : d < 12) : verifyRows 3 d = true := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rtest_3_0
  · exact rtest_3_1
  · exact rtest_3_2
  · exact rtest_3_3
  · exact rtest_3_4
  · exact rtest_3_5
  · exact rtest_3_6
  · exact rtest_3_7
  · exact rtest_3_8
  · exact rtest_3_9
  · exact rtest_3_10
  · exact rtest_3_11
private theorem rtest_4_0 : verifyRows 4 0 = true := by decide +kernel
private theorem rtest_4_1 : verifyRows 4 1 = true := by decide +kernel
private theorem rtest_4_2 : verifyRows 4 2 = true := by decide +kernel
private theorem rtest_4_3 : verifyRows 4 3 = true := by decide +kernel
private theorem rtest_4_4 : verifyRows 4 4 = true := by decide +kernel
private theorem rtest_4_5 : verifyRows 4 5 = true := by decide +kernel
private theorem rtest_4_6 : verifyRows 4 6 = true := by decide +kernel
private theorem rtest_4_7 : verifyRows 4 7 = true := by decide +kernel
private theorem rtest_4_8 : verifyRows 4 8 = true := by decide +kernel
private theorem rtest_4_9 : verifyRows 4 9 = true := by decide +kernel
private theorem rtest_4_10 : verifyRows 4 10 = true := by decide +kernel
private theorem rtest_4_11 : verifyRows 4 11 = true := by decide +kernel
private theorem rtest_4 (d : ℕ) (hd : d < 12) : verifyRows 4 d = true := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rtest_4_0
  · exact rtest_4_1
  · exact rtest_4_2
  · exact rtest_4_3
  · exact rtest_4_4
  · exact rtest_4_5
  · exact rtest_4_6
  · exact rtest_4_7
  · exact rtest_4_8
  · exact rtest_4_9
  · exact rtest_4_10
  · exact rtest_4_11


theorem row_test (t d W u : ℕ) (ht : t ≤ 4) (hd : 1 ≤ d) (hd' : d ≤ 12)
    (hu : 20+u ≤ W) (hw : W ≤ 43) : checkRow t d W u = true := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k + 1 := ⟨d-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, W = j + 20 := ⟨W-20,by omega⟩
  have hv : verifyRows t k = true := by
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact rtest_0 _ hd'
    · exact rtest_1 _ hd'
    · exact rtest_2 _ hd'
    · exact rtest_3 _ hd'
    · exact rtest_4 _ hd'
  exact use_scan (use_scan hv (show j < 24 by omega)) (by omega)

theorem row_limit {α : Type} (t d W u n E : ℕ) (A : Finset α) (w v : α → ℕ)
    (ht : t ≤ 4) (hd : 1 ≤ d) (hd' : d ≤ 12)
    (hdA : d = A.card) (hW : W = ∑ i ∈ A, w i) (hu : u = ∑ i ∈ A, v i)
    (hw : ∀ i ∈ A, 1 ≤ w i ∧ w i ≤ 24)
    (hs : W = 20 + u + n) (hE : u+t = 4+E) (h1 : d=1 → n=0) :
    ∃ L, base t + L ≤ (∑ i ∈ A, rate (w i) (v i)) ∧
      (800000 ≤ L ∨ sharp L t d n E = true) := by
  simp only [rate,sum_add_distrib,← mul_sum,← hu]
  by_cases hlarge : 43 < W
  · have hh : ∀ i : Fin 25, 43000*i.val ≤ unitCost 0 i.val := by decide +kernel
    have hlow (i : α) (hi : i ∈ A) : 43000 * w i ≤ unitCost 0 (w i) :=
      hh ⟨w i,Nat.lt_succ_of_le (hw i hi).2⟩
    have hl := sum_le_sum hlow
    rw [← mul_sum,← hW] at hl
    have hu' : base t ≤ 1066843 := by unfold base; split_ifs <;> omega
    exact ⟨800000,by omega,.inl le_rfl⟩
  have hl := lower 0 (by decide) A w (by omega) hw (by rw [← hW]; change W ≤ 43; omega)
  rw [← hW,← hdA] at hl
  have hy := row_test t d W u ht hd hd' (by omega) (by omega)
  simp only [checkRow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    show W-u-20=n by omega, show u+t-4=E by omega] at hy
  rcases hy with (hy|hy)|⟨he,hy⟩
  · omega
  · obtain ⟨a,c⟩ := hy
    exact False.elim (by have := h1 a; omega)
  exact ⟨bound 0 d W + 5423*u - base t,by omega,hy⟩


def colGood (d s L : ℕ) : Bool :=
  let m := 20 + 2*(s:ℤ)+q s (d-1)
  let e := 20 + (s:ℤ)
  let f := 21*e
  let y := (2*(L:ℤ) - 74*420)*m + 74*e*f
  let b := 40025*m-f*f
  decide (0 < m) && decide (0 < b) && decide (0 < y) &&
    decide (5476 * (20*m-e*e)*b ≤ y*y)

def colTest (k s : ℕ) :=
  let v := bound 1 (k+1) (s+20)
  decide (k = 0 ∧ 0 < s) ||
    (decide (111728 ≤ v) && colGood (k+1) s (v-111728))

theorem ctest : scan 12 (fun k => scan 14 (colTest k)) = true := by decide +kernel

theorem col_limit {α : Type} (d s : ℕ) (A : Finset α) (w : α → ℕ)
    (hd : 1 ≤ d) (hd' : d ≤ 12) (hdA : d = A.card) (hS : s+20 = ∑ i ∈ A, w i)
    (hw : ∀ i ∈ A, 1 ≤ w i ∧ w i ≤ 20) (h1 : d=1 → s=0) :
    ∃ L, 111728 + L ≤ (∑ i ∈ A, unitCost 1 (w i)) ∧
      (50000 ≤ L ∨ colGood d s L = true) := by
  by_cases h : s < 14
  · have hl := lower 1 le_rfl A w (by omega) hw (by rw [← hS]; change s+20 ≤ 33; omega)
    rw [← hS,← hdA] at hl
    obtain ⟨k,rfl⟩ : ∃ k, d = k + 1 := ⟨d-1,by omega⟩
    have hh := use_scan (use_scan ctest (show k < 12 by omega)) h
    simp only [colTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
    rcases hh with ⟨he,hp⟩|⟨he,hp⟩
    · have := h1 (by omega)
      omega
    · exact ⟨bound 1 (k+1) (s+20)-111728,by omega,.inr hp⟩
  have ht : ∀ i : Fin 21, 5300 * i.val ≤ unitCost 1 i.val := by decide +kernel
  have hlow (i : α) (hi : i ∈ A) : 5300 * w i ≤ unitCost 1 (w i) :=
    ht ⟨w i,Nat.lt_succ_of_le (hw i hi).2⟩
  have hs := sum_le_sum hlow
  rw [← mul_sum,← hS] at hs
  exact ⟨50000,by omega,.inl le_rfl⟩


def limit (r : ℕ) :=
  ([0,24,19,15,12,10,9,7,6,5,5,4,3,3,2,2,2,1,1,1,1] : List ℕ).getD r 0



def tile (r w u : ℕ) := r * rate w u + unitCost 1 r * (w-u)

theorem price_tile (r w u : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 20)
    (hw : 1 ≤ w) (hw' : w ≤ limit r) (hu : u ≤ 4) (hu' : u ≤ w) :
    tile r w u ≤ 2733795 := by
  have ht : ∀ r : Fin 21, ∀ w : Fin 25, ∀ u : Fin 5,
      1 ≤ r.val → 1 ≤ w.val → w.val ≤ limit r.val → u.val ≤ w.val →
      tile r.val w.val u.val ≤ 2733795 := by decide +kernel
  have h : ∀ r : Fin 21, limit r.val ≤ 24 := by decide +kernel
  have hh : limit r ≤ 24 := h ⟨r,by omega⟩
  exact ht ⟨r,by omega⟩ ⟨w,by omega⟩ ⟨u,by omega⟩ hr hw hw' hu'

end Price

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

end RowPeaks


namespace RowPeaks
open Finset
set_option maxHeartbeats 1300000
abbrev Box := Row × Col

def zone (j : J) : Col := univ.filter (fun k => dir k = dir j)
def line (j : J) : Row := univ.filter fun p => ¬ free p j
def inc (p : P) (j : J) : ℕ := if free p j then 0 else 1
def nr (S : Row) (j : J) := ∑ p ∈ S, inc p j
def sel (C : Col) (j : J) : ℕ := if j ∈ C then 1 else 0
def permissive (S : Box) : Prop := ∀ p ∈ S.1, ∀ j ∈ S.2, free p j
def useful (S : Box) : Prop := S.1.Nonempty ∧ S.2.Nonempty ∧ permissive S

theorem on_line (j : J) (p : P) : p ∈ line j ↔ ¬free p j := by simp [line]
theorem zone_size (j : J) : (zone j).card = 5 := band_size (dir j)
theorem line_size : ∀ j, (line j).card = 5 := by decide +kernel
theorem through : ∀ p : P, ∀ a : D,
    (∑ j, if dir j = a then inc p j else 0) = 1 := by decide +kernel
theorem inc_sum (p : P) (j : J) : (∑ k ∈ zone j, inc p k) = 1 := by
  simpa only [zone,sum_filter] using through p (dir j)
theorem nr_eq (S : Row) (j : J) : nr S j = (line j ∩ S).card := by
  have he : S.filter (fun p => ¬free p j) = line j ∩ S := by
    ext p
    simp [line,and_comm]
  unfold nr
  have hj (p : P) : inc p j = if ¬free p j then 1 else 0 := by
    by_cases h : free p j <;> simp [h,inc]
  simp only [hj]
  rw [← sum_filter,he]
  simp
theorem sel_le (C : Col) (j : J) : sel C j ≤ 1 := by unfold sel; split <;> omega
theorem sum_sel (C : Col) : (∑ j, sel C j) = C.card := by simp [sel]

structure Frame where
  l : J
  a : J
  b : J
  c : J
  d : J
  la : l ≠ a
  lb : l ≠ b
  lc : l ≠ c
  ld : l ≠ d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  all : zone l = {l,a,b,c,d}


  group : Col
  inside : group ⊆ zone l
  drop : l ∉ group

def hit (p : P) (j : J) : ℕ := if free p j then 1 else 0
namespace Frame
variable (F : Frame)
def first := ({F.l} : Col)
def second := F.group
def both := insert F.l F.group
def whole := zone F.l
def rest := (univ : Col) \ F.whole
def full := F.rest
def gate (p : P) := 1 - ∑ j ∈ F.both, inc p j
def kind (p : P) := hit p F.l + F.gate p * F.group.card
def widthD (C : Col) := ∑ j ∈ F.whole, sel C j
def accepts (S : Box) := useful S ∧ F.l ∉ S.2
theorem sum5 {α : Type} [AddCommMonoid α] (f : J → α) :
    (∑ j ∈ F.whole, f j) = f F.l + f F.a + f F.b + f F.c + f F.d := by
  simp [whole,F.all,F.la,F.lb,F.lc,F.ld,F.ab,F.ac,F.ad,F.bc,F.bd,F.cd,add_assoc]

theorem whole_size : F.whole.card = 5 := zone_size _
theorem rest_size : F.rest.card = 25 := by
  rw [rest,card_sdiff_of_subset (subset_univ _),card_univ,F.whole_size]
  rfl
theorem full_size : F.full.card = 25 := F.rest_size

theorem sumSides {α : Type} [AddCommMonoid α] (f : J → α) :
    (∑ j ∈ F.rest, f j) + (∑ j ∈ F.whole, f j) = ∑ j, f j := by
  exact sum_sdiff (subset_univ F.whole)

theorem both_inside : F.both ⊆ F.whole := by
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simp [whole,zone]
  · exact F.inside hi

theorem gate_cases (p : P) : F.gate p = 0 ∨ F.gate p = 1 := by unfold gate; omega

theorem gate_iff (p : P) : F.gate p = 1 ↔ ∀ j ∈ F.both, free p j := by
  constructor
  · intro h j hj
    have hh : inc p j ≤ ∑ j ∈ F.both, inc p j :=
      single_le_sum (f:=inc p) (fun _ _ => Nat.zero_le _) hj
    by_contra ht
    rw [inc,ite_eq_right ht] at hh
    unfold gate at h
    omega
  · intro h
    have hz : (∑ j ∈ F.both, inc p j) = 0 := sum_eq_zero fun j hj => ite_eq_left (h _ hj)
    rw [gate,hz]

theorem gate_l {p : P} (h : F.gate p = 1) : free p F.l :=
  (F.gate_iff p).mp h _ (mem_insert_self ..)

theorem ready_count : (∑ p, F.gate p) + 5*F.group.card = 20 := by
  have hh (p : P) : F.gate p + (∑ j ∈ F.both, inc p j) = 1 :=
    Nat.sub_add_cancel ((sum_le_sum_of_subset_of_nonneg (f:=inc p)
      F.both_inside (fun _ _ _ => Nat.zero_le _)).trans (inc_sum p F.l).le)
  have he : (∑ p : P, (F.gate p + (∑ j ∈ F.both, inc p j))) = 25 := by
    rw [sum_congr rfl fun p _ => hh p]
    simp [P]
  have h5 (j : J) : (∑ p : P, inc p j) = 5 := by
    change nr univ j = 5
    rw [nr_eq,inter_univ,line_size]
  rw [sum_add_distrib,sum_comm] at he
  rw [sum_congr rfl (fun j (_ : j ∈ F.both) => h5 j),sum_const,nsmul_eq_mul] at he
  change (∑ p, F.gate p) + F.both.card * 5 = 25 at he
  rw [both,card_insert_of_notMem F.drop] at he
  omega

theorem kind_le (p : P) : F.kind p ≤ 4 := by
  unfold kind
  rcases F.gate_cases p with hr|hr
  · rw [hr,zero_mul,add_zero]
    unfold hit
    split <;> omega
  · have hh : F.gate p ≤ ∑ i, F.gate i :=
      single_le_sum (f:=F.gate) (fun _ _ => Nat.zero_le _) (mem_univ p)
    rw [hit,ite_eq_left (F.gate_l hr),hr,one_mul]
    have := F.ready_count
    omega

theorem active (p : P) : Price.active (F.kind p) = hit p F.l := by
  by_cases hp : free p F.l
  · have hh : hit p F.l = 1 := ite_eq_left hp
    have hh' : F.kind p ≠ 0 := by unfold kind; rw [hh]; omega
    rw [Price.active,ite_eq_right hh',hh]
  · have hr := (F.gate_cases p).resolve_right (fun h => hp (F.gate_l h))
    simp [kind,hit,hp,Price.active,hr]

theorem width_le (C : Col) (hl : F.l ∉ C) : F.widthD C ≤ 4 := by
  rw [widthD,F.sum5,show sel C F.l = 0 by simp [sel,hl]]
  have ha := sel_le C F.a
  have hb := sel_le C F.b
  have hc := sel_le C F.c
  have hd := sel_le C F.d
  omega

theorem taken (C : Col) (_hl : F.l ∉ C) :
    (∑ j ∈ F.whole, sel C j) = F.widthD C := rfl
theorem taken_le (C : Col) (hl : F.l ∉ C) : F.widthD C ≤ C.card := by
  have hh := F.sumSides (sel C)
  rw [F.taken C hl,sum_sel] at hh
  omega

theorem full_taken (C : Col) (hl : F.l ∉ C) :
    (∑ j ∈ F.full, sel C j) = C.card - F.widthD C := by
  have hh := F.sumSides (sel C)
  rw [F.taken C hl,sum_sel] at hh
  unfold full
  omega

theorem dims {S : Box} (hs : F.accepts S) :
    1 ≤ S.1.card ∧ S.1.card ≤ 20 ∧ 1 ≤ S.2.card ∧ S.2.card ≤ 24 ∧
    S.2.card ≤ Price.limit S.1.card := by
  have h1 := card_pos.mpr hs.1.1
  have h2 := card_pos.mpr hs.1.2.1
  have h3 := Repeated.planeRange Repeated.geometricPlane S.1 S.2 h1 h2
    (fun p hp j hj => ite_eq_left (show Repeated.free p j from hs.1.2.2 p hp j hj))
  have h4 : S.1.card ≤ 25 := by simpa [P] using card_le_univ S.1
  have h5 : S.2.card ≤ 30 := by simpa [J] using card_le_univ S.2
  have tab : ∀ i : Fin 26, ∀ j : Fin 31, 0 < i.val → 0 < j.val →
      i.val ≤ Repeated.upper j.val → 1 ≤ i.val ∧ i.val ≤ 20 ∧ 1 ≤ j.val ∧ j.val ≤ 24 ∧
      j.val ≤ Price.limit i.val := by decide +kernel
  exact tab ⟨S.1.card,by omega⟩ ⟨S.2.card,by omega⟩ h1 h2 h3

def bill (S : Box) := Price.tile S.1.card S.2.card (F.widthD S.2)
theorem geometry {S : Box} (hs : F.accepts S) : F.bill S ≤ 2733795 := by
  obtain ⟨hr,hr',hw,_,hw'⟩ := F.dims hs
  exact Price.price_tile _ _ _ hr hr' hw hw' (F.width_le _ hs.2) (F.taken_le _ hs.2)
end Frame
end RowPeaks


namespace RowPeaks
open Finset
set_option maxHeartbeats 800000
abbrev Tiles := Finset Box

def takeR (Y : Tiles) (p : P) := Y.filter fun S => p ∈ S.1
def takeC (Y : Tiles) (j : J) := Y.filter fun S => j ∈ S.2
def vm (Y : Tiles) (p : P) (j : J) := ∑ S ∈ takeR Y p, sel S.2 j
def mouth (p : P) (l j : J) := if j=l then hit p l else 0

def degree (Y : Tiles) (p : P) := (takeR Y p).card
def widths (Y : Tiles) (p : P) := ∑ S ∈ takeR Y p, S.2.card

theorem row_cap (Y : Tiles) (p : P) (j : J) : vm Y p j ≤ degree Y p := by
  simpa [vm,degree] using sum_le_sum (s:=takeR Y p) fun S _ => sel_le S.2 j

theorem col_count (Y : Tiles) (p : P) (j : J) :
    vm Y p j = ∑ S ∈ takeC Y j, if p ∈ S.1 then 1 else 0 := by
  simp only [vm,takeR,takeC,sel,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : p ∈ S.1 <;> simp [h]

theorem col_cap (Y : Tiles) (p : P) (j : J) : vm Y p j ≤ (takeC Y j).card := by
  rw [col_count]
  have h (S : Box) : (if p ∈ S.1 then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  simpa using sum_le_sum (s:=takeC Y j) fun S _ => h S

theorem col_heights (Y : Tiles) (j : J) :
    (∑ p, vm Y p j) = ∑ S ∈ takeC Y j, S.1.card := by
  simp only [col_count]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp

theorem column_hits : ∀ j : J, (∑ p, hit p j) = 20 := by decide +kernel
theorem row_hits : ∀ p : P, (∑ j, hit p j) = 24 := by decide +kernel

theorem mouth_off (p : P) (l j : J) (h : ¬free p j) : mouth p l j = 0 := by
  by_cases he : j = l
  · subst j
    simp [mouth,hit,h]
  · simp [mouth,he]

namespace Frame
variable (U : Frame)


def wide (p : P) (j : J) := U.gate p * sel U.group j
theorem wide_off (p : P) (j : J) (h : ¬free p j) : U.wide p j = 0 := by
  rcases U.gate_cases p with hh|hh
  · simp [wide,hh]
  · have hs : j ∉ U.group := fun hj => h ((U.gate_iff p).mp hh j (mem_insert_of_mem hj))
    simp [wide,sel,hs]

def vis (Y : Tiles) (p : P) (j : J) :=
  vm Y p j + mouth p U.l j + U.wide p j
def extra (Y : Tiles) (p : P) (j : J) := U.vis Y p j - 1
def openingW (Y : Tiles) (p : P) := ∑ S ∈ takeR Y p, U.widthD S.2
def n (Y : Tiles) (p : P) := ∑ j ∈ U.rest, U.extra Y p j
def E (Y : Tiles) (p : P) := ∑ j ∈ U.whole, U.extra Y p j

structure Cover (Y : Tiles) : Prop where
  size : Y.card ≤ 12
  valid : ∀ S ∈ Y, U.accepts S
  filled : ∀ p j, free p j → 1 ≤ U.vis Y p j

variable {Y : Tiles}
theorem safe (h : U.Cover Y) (p : P) (j : J) (hj : ¬free p j) :
    vm Y p j = 0 := by
  apply sum_eq_zero
  intro S hs
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  have hn : j ∉ S.2 := fun h' => hj ((h.valid S hs).1.2.2 p hp j h')
  simp [sel,hn]

theorem avoid (h : U.Cover Y) (p : P) : vm Y p U.l = 0 := by
  apply sum_eq_zero
  intro S hs
  simp [sel,(h.valid S (mem_filter.mp hs).1).2]

theorem outside (h : U.Cover Y) (p : P) (j : J) (hj : ¬free p j) :
    U.extra Y p j = 0 := by
  simp [extra,vis,U.safe h p j hj,mouth_off _ _ _ hj,U.wide_off p j hj]

theorem split_vis (h : U.Cover Y) (p : P) (j : J) :
    U.vis Y p j = hit p j + U.extra Y p j := by
  by_cases hg : free p j
  · have hh := h.filled p j hg
    rw [hit,ite_eq_left hg,extra]
    omega
  · simp [hit,hg,U.outside h p j hg,vis,U.safe h p j hg,mouth_off _ _ _ hg,U.wide_off p j hg]

theorem cost_free {j : J} (hj : j ∈ U.full) (p : P) :
    U.vis Y p j = vm Y p j := by
  have hn := (mem_sdiff.mp hj).2
  have hl : j ≠ U.l := fun he => hn (by rw [he]; simp [whole,zone])
  have hg : j ∉ U.group := fun hh => hn (U.inside hh)
  simp [vis,mouth,wide,sel,hl,hg]

theorem in_full {j : J} (hj : j ∈ U.rest) : j ∈ U.full := hj

theorem split_vm (h : U.Cover Y) (p : P) {j : J} (hj : j ∈ U.full) :
    vm Y p j = hit p j + U.extra Y p j := by
  rw [← U.cost_free hj]
  exact U.split_vis h p j

theorem row_extra {p : P} {j : J} (hj : j ∈ U.full) :
    U.extra Y p j ≤ degree Y p - 1 := by
  rw [extra,U.cost_free hj]
  exact Nat.sub_le_sub_right (row_cap _ _ _) 1

theorem col_extra {p : P} {j : J} (hj : j ∈ U.full) :
    U.extra Y p j ≤ (takeC Y j).card - 1 := by
  rw [extra,U.cost_free hj]
  exact Nat.sub_le_sub_right (col_cap _ _ _) 1


theorem whole_hits (p : P) : (∑ j ∈ U.whole, hit p j) = 4 := by
  have he (j : J) : hit p j + inc p j = 1 := by
    by_cases h : free p j <;> simp [h,hit,inc]
  have hh : (∑ j ∈ U.whole, (hit p j + inc p j)) = 5 := by
    simp [he,U.whole_size]
  rw [sum_add_distrib, show (∑ j ∈ U.whole, inc p j) = 1 from inc_sum p U.l] at hh
  omega


theorem mouth_total (p : P) :
    (∑ j ∈ U.whole, mouth p U.l j) + (∑ j ∈ U.whole, U.wide p j) =
    U.kind p := by
  have hl : U.l ∈ U.whole := by simp [whole,zone]
  have hw : (∑ j ∈ U.whole, sel U.group j) = U.group.card := by
    unfold sel
    rw [← sum_filter]
    have he : (U.whole.filter fun j => j ∈ U.group) = U.group := by
      ext j
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨U.inside h,h⟩⟩
    rw [he]
    simp
  simp only [wide,← mul_sum,hw,kind]
  simp [mouth,hl]

theorem width_count (h : U.Cover Y) (p : P) :
    (∑ j ∈ U.whole, vm Y p j) = U.openingW Y p := by
  unfold vm openingW
  rw [sum_comm]
  exact sum_congr rfl fun S hs => U.taken S.2 (h.valid S (mem_filter.mp hs).1).2

theorem whole_balance (h : U.Cover Y) (p : P) :
    U.openingW Y p + U.kind p = 4 + U.E Y p := by
  have hh : (∑ j ∈ U.whole, U.vis Y p j) = (∑ j ∈ U.whole, (hit p j + U.extra Y p j)) :=
    sum_congr rfl fun j _ => U.split_vis h p j
  simp only [vis,sum_add_distrib,U.width_count h,U.whole_hits] at hh
  unfold E
  have ht := U.mouth_total p
  omega

theorem outer_balance (h : U.Cover Y) (p : P) :
    widths Y p = 20 + U.openingW Y p + U.n Y p := by
  have hi := U.sumSides (hit p)
  rw [U.whole_hits,row_hits] at hi
  have hw : (∑ j, vm Y p j) = widths Y p := by
    unfold vm widths
    rw [sum_comm]
    simp only [sum_sel]
  have he : (∑ j ∈ U.rest, vm Y p j) =
      (∑ j ∈ U.rest, hit p j) + U.n Y p := by
    rw [n,← sum_add_distrib]
    exact sum_congr rfl fun j hj => U.split_vm h p (U.in_full hj)
  have hh := U.sumSides (vm Y p)
  rw [he,U.width_count h,hw] at hh
  omega

theorem degrees (h : U.Cover Y) (p : P) :
    1 ≤ degree Y p ∧ degree Y p ≤ 12 ∧ (degree Y p = 1 → U.n Y p = 0) := by
  have hh := U.outer_balance h p
  have hd : degree Y p ≤ 12 := (card_le_card (filter_subset _ Y)).trans h.size
  refine ⟨?_,hd,?_⟩
  · by_contra ht
    have hc : takeR Y p = ∅ := card_eq_zero.mp (show degree Y p = 0 by omega)
    simp [widths,hc] at hh
    omega
  · intro ht
    apply sum_eq_zero
    intro j hj
    have hm := U.row_extra (Y:=Y) (p:=p) (U.in_full hj)
    omega

theorem heights (h : U.Cover Y) {j : J} (hj : j ∈ U.full) :
    let s := ∑ p, U.extra Y p j
    let d := (takeC Y j).card
    1 ≤ d ∧ d ≤ 12 ∧ s+20 = ∑ S ∈ takeC Y j, S.1.card ∧ (d=1 → s=0) := by
  intro s d
  have hs : s+20 = ∑ S ∈ takeC Y j, S.1.card := by
    rw [← col_heights]
    simp only [fun p => U.split_vm h p hj,sum_add_distrib,column_hits,s,add_comm]
  have hd : d ≤ 12 := (card_le_card (filter_subset _ Y)).trans h.size
  refine ⟨?_,hd,hs,?_⟩
  · by_contra ht
    have hc : takeC Y j = ∅ := card_eq_zero.mp (show d = 0 by omega)
    simp [hc] at hs
  · intro ht
    apply sum_eq_zero
    intro p _
    have hm := U.col_extra (Y:=Y) (p:=p) hj
    unfold d at ht
    omega


theorem base_total : 24213005 ≤ ∑ p, Price.base (U.kind p) := by
  let k := U.group.card
  let n := ∑ p, U.gate p
  have he (p : P) : Price.base (U.kind p) + hit p U.l * Price.base 0 + U.gate p * Price.base 1 =
      Price.base 0 + hit p U.l * Price.base 1 + U.gate p * Price.base (1+k) := by
    rcases U.gate_cases p with hr|hr
    · by_cases hf : free p U.l <;> simp [kind,hr,hit,hf,add_comm]
    · simp [kind,hr,hit,U.gate_l hr,k]
      omega
  have hh : (∑ p, (Price.base (U.kind p) + hit p U.l * Price.base 0 + U.gate p * Price.base 1)) =
      (∑ p, (Price.base 0 + hit p U.l * Price.base 1 + U.gate p * Price.base (1+k))) :=
    sum_congr rfl fun p _ => he p
  have hc : (univ : Row).card = 25 := rfl
  simp only [sum_add_distrib,← sum_mul,column_hits,sum_const,hc,nsmul_eq_mul,Nat.cast_id] at hh
  have hs : n+5*k = 20 := U.ready_count
  have tab : ∀ i : Fin 5, ∀ t : Fin 21, t.val+5*i.val=20 →
      24213005 + 20*Price.base 0 + t.val*Price.base 1 ≤
        25*Price.base 0 + 20*Price.base 1 + t.val*Price.base (1+i.val) := by decide +kernel
  have hb : 24213005 + 20*Price.base 0 + n*Price.base 1 ≤
      25*Price.base 0 + 20*Price.base 1 + n*Price.base (1+k) :=
    tab ⟨k,by omega⟩ ⟨n,by omega⟩ hs
  unfold n at hb
  omega

theorem no_link (h : U.Cover Y) (p : P) : U.extra Y p U.l = 0 := by
  simp [extra,vis,U.avoid h,mouth,wide,sel,U.drop]
  by_cases hp : free p U.l <;> simp [hit,hp]

theorem peak_gate (h : U.Cover Y) (p : P) (j : J) :
    U.extra Y p j ≤ Price.peak (U.kind p) (degree Y p) := by
  by_cases he : j = U.l
  · subst j
    rw [U.no_link h p]
    exact Nat.zero_le _
  have hm := row_cap Y p j
  rw [extra,vis,mouth,ite_eq_right he,add_zero,wide,Price.peak]
  rcases U.gate_cases p with hr|hr
  · rw [hr,zero_mul,add_zero]
    split <;> omega
  · rw [hr,one_mul]
    by_cases hj : j ∈ U.group
    · have hk : 1 ≤ U.group.card := card_pos.mpr ⟨j,hj⟩
      have hh : hit p U.l = 1 := ite_eq_left (U.gate_l hr)
      rw [kind,hh,hr,one_mul,sel,ite_eq_left hj]
      split <;> omega
    · rw [sel,ite_eq_right hj]
      split <;> omega

end Frame
end RowPeaks


namespace RowPeaks
open Finset
set_option maxHeartbeats 3200000

def silent (F : MapV) (u : V) := ∀ y, dot u (F y) = 0

theorem silent_of (F : MapV) (hf : Good F) {u : V} (hu : F u = 0) : silent F u := by
  intro y
  rw [← hf.1,hu,swap,zero_right]

theorem silent.sub (F : MapV) {u v : V} (hu : silent F u) (hv : silent F v) (a : ℚ) :
    silent F (sub u a v) := by
  intro y
  rw [sub_left,hu,hv]
  ring

theorem silent.centre (F : MapV) (hl : Flat F) {u : V} (hu : silent F u) :
    silent F (centre u) := by
  intro y
  rw [clean _ _ (hl _),hu]

theorem adj (F : MapV) (hf : Good F) (x y : V) : dot x (F y) = dot y (F x) := by
  rw [← hf.1,swap]

theorem split_projection (F : MapV) (hf : Good F) (x z : V) (t : ℚ) :
    4*t*dot x (F z) ≤ dot (sub x (-t) z) (F (sub x (-t) z)) := by
  have hh := nonneg (F (sub x t z))
  rw [hf.2,hf.1,sub_left,adj F hf x,adj F hf z,sub_left,sub_left,adj F hf z x] at hh
  rw [sub_left,adj F hf x (sub x (-t) z),adj F hf z (sub x (-t) z),
    sub_left,sub_left,adj F hf z x]
  linarith only [hh]

theorem contract (F : MapV) (hf : Good F) (y m : V) (hm : silent F m) (k : ℚ) :
    dot y (F y) ≤ dot (sub y k m) (sub y k m) := by
  let x := sub y k m
  have hh := nonneg (sub x 1 (F y))
  rw [sub_left,sub_right x x 1 (F y),sub_right (F y) x 1 (F y),
    swap (F y) x,hf.2 y y,hf.1 y y] at hh
  have hx : dot x (F y) = dot y (F y) := by rw [sub_left,hm]; ring
  rw [hx] at hh
  change _ ≤ dot x x
  linarith only [hh]

def fitsGram (x z m : V) (a b c d e f : ℚ) : Prop :=
  750*dot x x = a ∧ 750*dot z z = b ∧ 750*dot m m ≤ c ∧
  750*dot x z = d ∧ 750*dot x m = e ∧ 750*dot z m = f

theorem quadratic (F : MapV) (hf : Good F) (x z m : V) (hm : silent F m)
    (a b c d e f : ℚ) (hc : 0 < c) (hg : fitsGram x z m a b c d e f) (t : ℚ) :
    3000*c*t*dot x (F z) ≤ (a*c-e*e)+2*t*(d*c-e*f)+t*t*(b*c-f*f) := by
  obtain ⟨ha,hb,hc',hd,he,hf'⟩ := hg
  let y := sub x (-t) z
  let k := (e+t*f)/c
  have hk : k*c = e+t*f := div_mul_cancel₀ _ (ne_of_gt hc)
  have hy : 750*dot y y = a + 2*t*d + t*t*b := by
    rw [sub_left,sub_right,sub_right,swap z x,← ha,← hb,← hd]
    ring
  have hv : 750*dot y m = e+t*f := by
    rw [sub_left,← he,← hf']
    ring
  have h₁ : 4*t*dot x (F z) ≤ dot (sub y k m) (sub y k m) :=
    (split_projection F hf x z t).trans (contract F hf y m hm k)
  rw [sub_left,sub_right y y k m,sub_right m y k m,swap m y] at h₁
  have h₂ : 3000*t*dot x (F z) ≤
      a+2*t*d+t*t*b-2*k*(e+t*f)+k*k*c := by
    rw [← hy,← hv]
    linarith only [h₁,mul_le_mul_of_nonneg_left hc' (mul_self_nonneg k)]
  calc
    _ = (3000*t*dot x (F z))*c := by ring
    _ ≤ (a+2*t*d+t*t*b-2*k*(e+t*f)+k*k*c)*c :=
      mul_le_mul_of_nonneg_right h₂ hc.le
    _ = (a+2*t*d+t*t*b)*c-2*(k*c)*(e+t*f)+(k*c)^2 := by ring
    _ = _ := by rw [hk]; ring


theorem vertex (r a b c L X Y : ℚ)
    (test : ∀ t : ℚ, 3000*c*t*r ≤ X+2*t*a+t*t*b)
    (hc : 0 < c) (hb : 0 < b) (hy : 0 < Y)
    (he : Y = 9*L*c-25*a) (hs : 625*X*b ≤ Y*Y) :
    12500*r ≤ 3*L := by
  let t := Y/(25*b)
  have hp : 0 < 25*b := by linarith only [hb]
  have ht : 0 < t := div_pos hy hp
  have ht' : t * (25*b) = Y := div_mul_cancel₀ _ (ne_of_gt hp)
  have hx : X ≤ t*t*b := by
    apply le_of_mul_le_mul_right _ (show 0 < 625*b by linarith only [hb])
    calc
      _ = 625*X*b := by ring
      _ ≤ Y*Y := hs
      _ = _ := by rw [← ht']; ring
  have hh : 3000*c*r ≤ 2*a + 2*t*b := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [test t,hx]
  apply le_of_mul_le_mul_right _ hc
  linarith only [he,ht',hh]

theorem limit_good (F : MapV) (hf : Good F) (x z m : V) (hm : silent F m)
    (L : ℕ) (a b c d e f : ℤ)
    (hg : fitsGram x z m a b c d e f) (h : Price.good L a b c d e f = true) :
    12500*dot x (F z) ≤ 3*(L:ℚ) := by
  simp only [Price.good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hz⟩,hy⟩,hs⟩ := h
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  refine vertex _ ((d:ℚ)*c-(e:ℚ)*f) ((b:ℚ)*c-(f:ℚ)*f) c L
    ((a:ℚ)*c-(e:ℚ)*e) ((9*(L:ℚ)-25*d)*c+25*(e:ℚ)*f)
    (quadratic F hf x z m hm _ _ _ _ _ _ hc' hg) hc' ?_ ?_ ?_ ?_
  · exact_mod_cast hz
  · exact_mod_cast hy
  · ring
  · exact_mod_cast hs


/- Remove the centered indicator of the prescribed singleton. -/
def strip (a x : V) := sub x (6/5*dot x a) a

theorem strip_silent {F : MapV} {a x : V} (ha : silent F a) (hx : silent F x) :
    silent F (strip a x) := silent.sub _ hx ha _

theorem strip_same {F : MapV} {a : V} (ha : silent F a)
    (x z : V) : dot (strip a x) (F z) = dot x (F z) := by
  rw [strip,sub_left,ha]
  ring

theorem strip_value {F : MapV} (hf : Good F) {a : V}
    (ha : silent F a) (x z : V) :
    dot (strip a x) (F (strip a z)) = dot x (F z) := by
  rw [strip_same ha,adj F hf,strip_same ha,adj F hf]

theorem stripped (a x y : V) (ha : dot a a = 5/6) :
    dot (strip a x) (strip a y) = dot x y - (6/5)*dot x a*dot y a := by
  have hh : dot (strip a x) a = 0 := by
    rw [strip,sub_left,ha]
    ring
  rw [show strip a y = sub y (6/5*dot y a) a from rfl,sub_right,hh,strip,sub_left,swap a y]
  ring

structure Opening (F : MapV) (x z m a : V) (t d n E : ℕ) : Prop where
  killed : silent F m
  killA : silent F a
  aa : dot a a = 5/6
  xx : dot x x = 24
  zz : dot z z = 2766
  xz : dot x z = 120
  xm : dot x m = 24 + ((n : ℚ)+E)
  zm : dot z m = 120 + 5*((n : ℚ)+E)
  xa : dot x a = (Price.active t:ℚ)
  za : dot z a = 24*(Price.active t:ℚ)-19
  ma : dot m a = (Price.active t:ℚ)-(E:ℚ)/5+((n:ℚ)+E)/30
  mm : dot m m ≤ 24 + 2*((n : ℚ)+E) + 4/5*(Price.q n (d-1) : ℚ) +
    (Price.q E (Price.peak t d):ℚ) - (E:ℚ)^2/5 + ((n:ℚ)+E)^2/30

theorem row_payment {F : MapV} (hf : Good F) {x z m a : V}
    {L t d n E : ℕ} (u : Opening F x z m a t d n E)
    (test : 800000 ≤ L ∨ Price.sharp L t d n E = true) :
    12500 * dot x (F z) ≤ 3*(L:ℚ) := by
  rcases test with h|h
  · have hh := reflection F hf x z
    rw [fee,u.xz,u.xx,u.zz] at hh
    have hl : (800000:ℚ) ≤ L := by exact_mod_cast h
    nlinarith only [hh,hl,sq_nonneg (dot x (F z)-192)]
  · unfold Price.sharp at h
    rw [← strip_value hf u.killA]
    refine limit_good F hf _ _ _ (strip_silent u.killA u.killed) _ _ _ _ _ _ _ ?_ h
    unfold fitsGram
    push_cast
    simp only [stripped a _ _ u.aa,u.xx,u.zz,u.xz,u.xm,u.zm,u.xa,u.za,u.ma]
    refine ⟨by ring,by ring,?_,by ring,by ring,by ring⟩
    linarith only [u.mm]

end RowPeaks

namespace RowPeaks
open Finset
set_option maxHeartbeats 1300000

theorem two_square_bound (m k n v : ℕ) (h₁ : m ≤ k) (h₂ : k ≤ n)
    (h₃ : v ≤ n*m) (h₄ : v ≤ m*m + (n-m)*(n-m)) :
    v ≤ k*k + (n-k)*(n-k) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h₂
  rw [Nat.add_sub_cancel_left]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left] at h₄
  rcases Nat.le_total m r with h|h
  · have hh := Nat.mul_le_mul_left r h
    linarith only [h₃,hh,Nat.zero_le (m*d),Nat.zero_le (d*d)]
  · have hh := Nat.mul_le_mul_left d h
    linarith only [h₄,hh]

theorem square_bound {α : Type} (s : Finset α) (f : α → ℕ) (b : ℕ)
    (hb : ∀ i ∈ s, f i ≤ b) :
    (∑ i ∈ s, f i * f i) ≤ Price.q (∑ i ∈ s, f i) b := by
  classical
  by_cases hn : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨i,hi,hmax⟩ := exists_max_image s f hn
  let n := ∑ j ∈ s, f j
  have hn : f i ≤ n := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hi
  have hi' : f i ≤ min n b := le_min hn (hb i hi)
  have hc : (∑ j ∈ s, f j * f j) ≤ n * f i := by
    unfold n
    rw [sum_mul]
    exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hmax _ hj)
  have he : (∑ j ∈ s.erase i, f j) = n - f i := by
    have hh := add_sum_erase s f hi
    unfold n
    omega
  have hm : (∑ j ∈ s.erase i, f j * f j) ≤ (n-f i)*(n-f i) := by
    rw [← he,sum_mul]
    apply sum_le_sum
    intro j hj
    exact Nat.mul_le_mul_left _ (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hj)
  refine le_min (hc.trans (Nat.mul_le_mul_left n hi'))
    (two_square_bound (f i) _ n _ hi' (min_le_left _ _) hc ?_)
  rw [← add_sum_erase s (fun j => f j * f j) hi]
  exact Nat.add_le_add_left hm _

theorem square_cast {α : Type} (s : Finset α) (f : α → ℕ) (b : ℕ)
    (hb : ∀ i ∈ s, f i ≤ b) :
    (∑ i ∈ s, (f i : ℚ)*(f i:ℚ)) ≤ (Price.q (∑ i ∈ s, f i) b : ℚ) := by
  exact_mod_cast square_bound s f b hb


def iz (p : P) (j : J) : ℤ := if free p j then 5 else -19
def z (p : P) : V := fun j => (iz p j : ℚ)
def visible (p : P) : V := fun j => if free p j then 1 else 0

theorem iz_level : ∀ p : P, ∀ a : D, (∑ j, if dir j = a then iz p j else 0) = 1 :=
  by decide +kernel

theorem iz_norm : ∀ p : P, (∑ j, iz p j * iz p j) = 2766 := by decide +kernel

theorem iz_gram : ∀ j k : J, (∑ p, if free p j then iz p k else 0) =
    (if j = k then 120 else 0) - (if dir k = dir j then 24 else 0) + 4 := by
  decide +kernel

theorem z_level (p : P) : level (z p) := by
  refine ⟨1,?_⟩
  intro a
  simpa [part,z] using congrArg (fun n : ℤ => (n : ℚ)) (iz_level p a)

theorem z_norm (p : P) : dot (z p) (z p) = 2766 := by
  simpa [dot,z] using congrArg (fun n : ℤ => (n : ℚ)) (iz_norm p)

theorem gram (j k : J) : (∑ p, visible p j * z p k) =
    (if j = k then 120 else 0) - (if dir k = dir j then 24 else 0) + 4 := by
  simpa [visible,z,ite_mul] using congrArg (fun n : ℤ => (n : ℚ)) (iz_gram j k)

theorem covariance (j : J) (y : V) :
    (∑ p, visible p j * dot y (z p)) =
      120 * y j - 24 * part y (dir j) + 4 * total y := by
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
      have he (k : J) : (if dir k = dir j then y k * 24 else 0) =
          (if dir k = dir j then y k else 0) * 24 := by simp [ite_mul]
      simp only [gram,mul_add,mul_sub,mul_ite,mul_zero,he,
        sum_add_distrib,sum_sub_distrib,← sum_mul]
      simp [part,total]
      ring

theorem column_pay (F : MapV) (hf : Good F) (hu : Flat F) (j : J) :
    (∑ p, visible p j * F (z p) j) =
    120 * F (basis j) j := by
  have he (p : P) := read F hf (z p) j
  simp only [he]
  rw [covariance,part_of_level _ (hu _)]
  ring


theorem revenue (F : MapV) (hf : Good F) (hu : Flat F) (ht : 11 ≤ tr F) :
    1320 ≤ ∑ p, dot (visible p) (F (z p)) := by
  simp only [dot]
  rw [sum_comm]
  simp only [column_pay F hf hu,← mul_sum]
  unfold tr at ht
  linarith only [ht]


def indicator (C : Col) : V := fun j => if j ∈ C then 1 else 0
theorem indicator_dot (C : Col) (y : V) :
    dot (indicator C) y = ∑ j ∈ C, y j := by simp [dot,indicator,ite_mul]
theorem indicator_total (C : Col) : total (indicator C) = C.card := by
  simp [total,indicator]
theorem indicator_nat (C : Col) (j : J) : (sel C j : ℚ) = indicator C j := by
  by_cases h : j ∈ C <;> simp [sel,h,indicator]

theorem visible_nat (p : P) (j : J) : (hit p j : ℚ) = visible p j := by
  by_cases h : free p j <;> simp [h,visible,hit]
theorem visible_sum (p : P) : total (visible p) = 24 := by
  unfold total
  simp only [← visible_nat,← Nat.cast_sum,row_hits]
  norm_num

theorem visible_self (p : P) : dot (visible p) (visible p) = 24 := by
  have he (j : J) : visible p j * visible p j = visible p j := by
    by_cases h : free p j <;> simp [visible,h]
  simp only [dot,he]
  exact visible_sum p

theorem visible_level (p : P) : level (visible p) := by
  refine ⟨4,?_⟩
  intro d
  have hg : ∀ p : P, ∀ d : D, (∑ j, if dir j = d then hit p j else 0) = 4 :=
    by decide +kernel
  have hh := congrArg (fun n : ℕ => (n : ℚ)) (hg p d)
  simpa [part,visible,hit] using hh

theorem z_visible (p : P) (j : J) : z p j = 24*visible p j-19 := by
  by_cases hh : free p j <;> norm_num [z,visible,iz,hh]

theorem visible_z (p : P) : dot (visible p) (z p) = 120 := by
  have he (j : J) : visible p j * z p j = 5 * visible p j := by
    by_cases h : free p j <;> norm_num [visible,z,iz,h]
  simp only [dot,he,← mul_sum]
  change 5 * total (visible p) = 120
  rw [visible_sum]
  norm_num

namespace Frame
variable (U : Frame)


def alpha := centre (indicator U.first)

theorem alpha_dot (x : V) (hx : level x) : dot x U.alpha = x U.l := by
  rw [alpha,swap,clean _ _ hx,indicator_dot]
  simp [first]

theorem first_shift : offset (indicator U.first) (dir U.l) = 1/6 := by
  have hp : part (indicator U.first) (dir U.l) = 1 := by
    rw [← band_dot,indicator_dot,first,sum_singleton]
    norm_num [band]
  have ht : total (indicator U.first) = 1 := by
    rw [indicator_total]
    norm_num [first]
  rw [offset,hp,ht]
  norm_num

theorem alpha_sq : dot U.alpha U.alpha = 5/6 := by
  rw [U.alpha_dot U.alpha (centre_level (indicator U.first))]
  simp only [alpha,centre,U.first_shift]
  norm_num [indicator,first]


def e (Y : Tiles) (p : P) : V := fun j => U.extra Y p j
def residual (Y : Tiles) (p : P) : V := sub (visible p) (-1) (centre (U.e Y p))



theorem alpha_visible (p : P) : dot (visible p) U.alpha = (Price.active (U.kind p):ℚ) := by
  rw [U.alpha_dot _ (visible_level _),U.active,visible_nat]

theorem alpha_z (p : P) : dot (z p) U.alpha = 24*(Price.active (U.kind p):ℚ)-19 := by
  rw [U.alpha_dot _ (z_level _),z_visible,U.active,visible_nat]

theorem err_total (Y : Tiles) (p : P) :
    total (U.e Y p) = (U.n Y p:ℚ) + U.E Y p := by
  unfold total e n E
  rw [← Nat.cast_add,U.sumSides,Nat.cast_sum]
theorem err_part (Y : Tiles) (p : P) :
    part (U.e Y p) (dir U.l) = U.E Y p := by
  unfold part e E whole zone
  rw [← sum_filter,Nat.cast_sum]


variable {Y : Tiles}


theorem err_alpha (h : U.Cover Y) (p : P) :
    dot (U.residual Y p) U.alpha =
    (Price.active (U.kind p):ℚ)-(U.E Y p:ℚ)/5+((U.n Y p:ℚ)+U.E Y p)/30 := by
  rw [residual,sub_left,U.alpha_visible,U.alpha_dot _ (centre_level _)]
  simp only [centre,offset,U.err_part,U.err_total]
  unfold e
  rw [U.no_link h p,Nat.cast_zero]
  ring
theorem err_visible (h : U.Cover Y) (p : P) :
    dot (visible p) (centre (U.e Y p)) = (U.n Y p:ℚ) + U.E Y p := by
  rw [swap,clean _ _ (visible_level _),← U.err_total]
  apply sum_congr rfl
  intro j _
  by_cases hj : free p j
  · simp [visible,hj]
  · simp [e,U.outside h p j hj]

theorem err_z (h : U.Cover Y) (p : P) :
    dot (z p) (centre (U.e Y p)) = 5*((U.n Y p:ℚ) + U.E Y p) := by
  rw [swap,clean _ _ (z_level _),← U.err_total,total,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : free p j
  · simp [z,iz,hj,mul_comm]
  · simp [e,U.outside h p j hj]


/- A refined bound for a centered vector. Keep the full variance
   correction for the distinguished direction, and a uniform bound
   for all the other directions. -/
theorem off_q (_h : U.Cover Y) (p : P) :
    (∑ j ∈ U.rest, U.e Y p j * U.e Y p j) ≤ (Price.q (U.n Y p) (degree Y p-1):ℚ) :=
  square_cast U.rest (U.extra Y p) _ (fun _ hj => U.row_extra (U.in_full hj))


theorem inside_q (h : U.Cover Y) (p : P) :
    (∑ j ∈ U.whole, U.e Y p j * U.e Y p j) ≤
      (Price.q (U.E Y p) (Price.peak (U.kind p) (degree Y p)):ℚ) :=
  square_cast U.whole (U.extra Y p) _ (fun j _ => U.peak_gate h p j)

theorem off_variance (x : V) (hx : ∀ j, 0 ≤ x j) :
    (∑ j ∈ U.rest, x j*x j) + (part x (dir U.l))^2 ≤ ∑ a, (part x a)^2 := by
  let y : V := fun j => x j * x j
  let b := dir U.l
  have hs (a : D) : part y a ≤ (part x a)^2 := by
    unfold part
    rw [← sum_filter,← sum_filter]
    simpa only [y,pow_two] using sum_squares (univ.filter fun j => dir j = a) x hx
  have hh := sum_le_sum (s:=univ.erase b) fun a _ => hs a
  have hb : (∑ a ∈ univ.erase b, part y a) = ∑ j ∈ U.rest, x j*x j := by
    have hu := add_sum_erase univ (part y) (mem_univ b)
    rw [part_sum] at hu
    have hv : part y b = ∑ j ∈ U.whole, y j := by
      unfold part
      rw [← sum_filter]
      rfl
    rw [hv] at hu
    change _ = ∑ j ∈ U.rest, y j
    unfold total at hu
    linarith only [hu,U.sumSides y]
  rw [hb] at hh
  rw [← add_sum_erase univ (fun a => (part x a)^2) (mem_univ b)]
  change _ + (part x b)^2 ≤ _
  linarith only [hh]


theorem e_sharp (h : U.Cover Y) (p : P) :
    dot (centre (U.e Y p)) (centre (U.e Y p)) ≤
      4/5*(Price.q (U.n Y p) (degree Y p-1):ℚ) +
      (Price.q (U.E Y p) (Price.peak (U.kind p) (degree Y p)):ℚ) -
      (U.E Y p:ℚ)^2/5 + ((U.n Y p:ℚ)+U.E Y p)^2/30 := by
  have hh := U.off_variance (U.e Y p) (fun _ => Nat.cast_nonneg _)
  rw [U.err_part] at hh
  rw [centre_norm,U.err_total,dot,← U.sumSides]
  linarith only [hh,U.off_q h p,U.inside_q h p]


/- Project out the prescribed tiles and all five parallel contrasts.
   Only the indicators, and their centered forms, are required. -/
structure Plan (Y : Tiles) (F : MapV) : Prop where
  good : Good F
  flat : Flat F
  left : silent F (indicator U.first)
  right : silent F (indicator U.second)
  rows : ∀ S ∈ Y, silent F (indicator S.2)

theorem choose (h : U.Cover Y) : ∃ F, U.Plan Y F ∧ 11 ≤ tr F := by
  let L := indicator U.first :: indicator U.second :: Y.toList.map (fun S => indicator S.2)
  have hc : L.length ≤ 14 := by
    simp only [L,List.length_cons,List.length_map,length_toList]
    have := h.size
    omega
  obtain ⟨F,hf,hl,hk,ht⟩ := choose_flat L hc
  refine ⟨F,⟨hf,hl,silent_of _ hf (hk _ ?_),silent_of _ hf (hk _ ?_),?_⟩,ht⟩
  · exact .head _
  · exact .tail _ (.head _)
  · intro S hs
    exact silent_of _ hf (hk _ (.tail _ (.tail _
      (List.mem_map.mpr ⟨S,mem_toList.mpr hs,rfl⟩))))


theorem mouth_silent {F : MapV} (hh : silent F (indicator U.first)) (p : P) (y : V) :
    (∑ j, (mouth p U.l j:ℚ) * F y j) = 0 := by
  by_cases hm : free p U.l
  · have he (j : J) : (mouth p U.l j:ℚ) = indicator U.first j := by
      by_cases hj : j=U.l <;> simp [mouth,hit,first,indicator,hj,hm]
    simp only [he]
    exact hh y
  · simp [mouth,hit,hm]

theorem wide_silent {F : MapV} (hh : silent F (indicator U.second)) (p : P) (y : V) :
    (∑ j, (U.wide p j:ℚ) * F y j) = 0 := by
  rcases U.gate_cases p with hm|hm
  · simp [wide,hm]
  · simp only [wide,hm,one_mul,indicator_nat]
    exact hh y

theorem erased (h : U.Cover Y) {F : MapV} (hk : U.Plan Y F) (p : P) :
    silent F (U.residual Y p) := by
  intro y
  have hh : (∑ j, (vm Y p j:ℚ)*F y j) = 0 := by
    simp only [vm,Nat.cast_sum,indicator_nat,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro S hs
    exact hk.rows S (mem_filter.mp hs).1 y
  have hv : (∑ j, (U.vis Y p j:ℚ)*F y j) = 0 := by
    simp only [vis,Nat.cast_add,add_mul,sum_add_distrib,hh,
      U.mouth_silent hk.left p y,
      U.wide_silent hk.right p y,add_zero]
  have he (j : J) : (U.vis Y p j:ℚ) = visible p j + U.e Y p j := by
    rw [U.split_vis h,Nat.cast_add,visible_nat]
    rfl
  simp only [he,add_mul,sum_add_distrib] at hv
  rw [residual,sub_left,clean _ _ (hk.flat _)]
  change dot (visible p) (F y) + dot (U.e Y p) (F y) = 0 at hv
  linarith only [hv]

theorem res_norm (h : U.Cover Y) (p : P) :
    dot (U.residual Y p) (U.residual Y p) =
      24 + 2*((U.n Y p:ℚ)+U.E Y p) + dot (centre (U.e Y p)) (centre (U.e Y p)) := by
  rw [residual,sub_left,sub_right,sub_right,visible_self,
    swap (centre _) (visible _),U.err_visible h p]
  ring


theorem sharp (h : U.Cover Y) {F : MapV} (hk : U.Plan Y F) (p : P) :
    Opening F (visible p) (z p) (U.residual Y p) U.alpha
      (U.kind p) (degree Y p) (U.n Y p) (U.E Y p) := by
  refine ⟨U.erased h hk p,silent.centre _ hk.flat hk.left,U.alpha_sq,
    visible_self _,z_norm _,visible_z _,?_,?_,U.alpha_visible p,U.alpha_z p,U.err_alpha h p,?_⟩
  · rw [residual,sub_right,visible_self,U.err_visible h p]
    ring
  · rw [residual,sub_right,swap (z p) (visible p),visible_z,U.err_z h p]
    ring
  · rw [U.res_norm h p]
    linarith only [U.e_sharp h p]


def priceAt (Y : Tiles) (p : P) :=
  ∑ S ∈ takeR Y p, Price.rate S.2.card (U.widthD S.2)
def assigned (S : Box) := S.1.card * Price.rate S.2.card (U.widthD S.2)
def Priced (Y : Tiles) := ∀ p : P, ∃ L : ℕ,
    Price.base (U.kind p) + L ≤ U.priceAt Y p ∧
    (800000 ≤ L ∨ Price.sharp L (U.kind p) (degree Y p) (U.n Y p) (U.E Y p) = true)

theorem one_row (h : U.Cover Y) (hp : U.Priced Y) {F : MapV} (hk : U.Plan Y F) (p : P) :
    12500*dot (visible p) (F (z p)) + 3*(Price.base (U.kind p):ℚ) ≤
      3*(U.priceAt Y p:ℚ) := by
  obtain ⟨L,hl,hb⟩ := hp p
  have hh := row_payment hk.good (U.sharp h hk p) hb
  have hc : (Price.base (U.kind p):ℚ) + L ≤ U.priceAt Y p := by exact_mod_cast hl
  linarith only [hh,hc]

theorem regroup (Y : Tiles) : (∑ p, U.priceAt Y p) = ∑ S ∈ Y, U.assigned S := by
  simp only [priceAt,takeR,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter]
  have hi : univ.filter (fun p => p ∈ S.1) = S.1 := by ext; simp
  rw [hi]

  simp [assigned]

theorem row_floor (h : U.Cover Y) (hp : U.Priced Y) :
    5500000 + 24213005 ≤ ∑ S ∈ Y, U.assigned S := by
  obtain ⟨F,hk,ht⟩ := U.choose h
  have hr := revenue F hk.good hk.flat ht
  have hh := sum_le_sum (s:=univ) fun p _ => U.one_row h hp hk p
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    U.regroup] at hh
  have he : (24213005:ℚ) ≤ ((∑ p, Price.base (U.kind p)):ℕ) := by exact_mod_cast U.base_total
  have hx : (5500000:ℚ)+24213005 ≤ ((∑ S ∈ Y, U.assigned S):ℕ) := by
    linarith only [hr,hh,he]
  exact_mod_cast hx


theorem pricing (h : U.Cover Y) : U.Priced Y := by
  intro p
  obtain ⟨hd,hd',hu⟩ := U.degrees h p
  refine Price.row_limit (U.kind p) (degree Y p) (widths Y p) (U.openingW Y p)
    (U.n Y p) (U.E Y p) (takeR Y p) (fun S => S.2.card)
    (fun S => U.widthD S.2) (U.kind_le p) hd hd' rfl rfl rfl ?_
    (U.outer_balance h p) (U.whole_balance h p) hu
  intro S hs
  have hh := U.dims (h.valid S (mem_filter.mp hs).1)
  exact ⟨hh.2.2.1,hh.2.2.2.1⟩

end Frame
end RowPeaks



namespace ColPeaks
open Finset
open RowPeaks (P J Row Col Box free Frame dir D)

set_option maxHeartbeats 1300000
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
def iz (j : J) (p : P) : ℤ := if free p j then 21 else -79
def z (j : J) : V := fun p => (iz j p : ℚ)
def visible (j : J) : V := fun p => if free p j then 1 else 0
def ones : V := fun _ => 1

theorem iz_norm : ∀ j : J, (∑ p, iz j p * iz j p) = 40025 := by decide +kernel

theorem iz_gram : ∀ p q : P, (∑ j, if free p j then iz j q else 0) =
    (if p = q then 500 else 0) + 4 := by decide +kernel

theorem z_norm (j : J) : dot (z j) (z j) = 40025 := by
  simpa [dot,z] using congrArg (fun n : ℤ => (n : ℚ)) (iz_norm j)

theorem gram (p q : P) : (∑ j, visible j p * z j q) =
    (if p = q then 500 else 0) + 4 := by
  simpa [visible,z,ite_mul] using congrArg (fun n : ℤ => (n : ℚ)) (iz_gram p q)

theorem covariance (p : P) (y : V) :
    (∑ j, visible j p * dot y (z j)) = 500 * y p + 4 * total y := by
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
    (∑ j, visible j p * F (z j) p) = 500 * F (basis p) p + 4 * F ones p := by
  have he (j : J) := read F hf (z j) p
  have ht : total (F (basis p)) = F ones p := by
    rw [read F hf ones]
    simp [total,dot,ones]
  simp only [he]
  rw [covariance,ht]



/- Bilinear form of an orthogonal projector -/
def K (F : MapV) (x y : V) := dot x (F y)
def comb (a : ℚ) (x : V) (b : ℚ) (y : V) : V := fun i => a*x i + b*y i

theorem k_swap (F : MapV) (hf : Good F) (x y : V) : K F x y = K F y x := by
  rw [K,K,← hf.1,swap]

theorem k_nonneg (F : MapV) (hf : Good F) (x : V) : 0 ≤ K F x x := by
  rw [K,← hf.1,← hf.2]
  exact nonneg _

theorem k_le (F : MapV) (hf : Good F) (x : V) : K F x x ≤ dot x x := by
  have hh := nonneg (sub x 1 (F x))
  rw [sub_left,sub_right,sub_right,hf.2,swap (F x) x] at hh
  unfold K
  linarith only [hh]

theorem dot_comb (a : ℚ) (x : V) (b : ℚ) (y z : V) :
    dot (comb a x b y) z = a*dot x z + b*dot y z := by
  simp only [dot,comb,add_mul,mul_assoc,sum_add_distrib,mul_sum]
theorem dot_comb' (z : V) (a : ℚ) (x : V) (b : ℚ) (y : V) :
    dot z (comb a x b y) = a*dot z x + b*dot z y := by
  rw [swap,dot_comb,swap x,swap y]

theorem k_comb (F : MapV) (a : ℚ) (x : V) (b : ℚ) (y z : V) :
    K F (comb a x b y) z = a*K F x z + b*K F y z := dot_comb _ _ _ _ _

theorem k_comb' (F : MapV) (hf : Good F) (z : V)
    (a : ℚ) (x : V) (b : ℚ) (y : V) :
    K F z (comb a x b y) = a*K F z x + b*K F z y := by
  rw [k_swap F hf,k_comb,k_swap F hf x,k_swap F hf y]


def loss (j : J) : V := fun p => if free p j then 0 else 1

theorem loss_sq (j : J) : dot (loss j) (loss j) = 5 ∧ dot (loss j) ones = 5 := by
  have hh : ∀ j : J, (∑ p : P, if free p j then (0 : ℕ) else 1) = 5 :=
    by decide +kernel
  have hc := congrArg (fun n : ℕ => (n : ℚ)) (hh j)
  have he (p : P) : loss j p * loss j p = loss j p := by
    by_cases h : free p j <;> simp [h,loss]
  simp only [dot,he,ones,mul_one,and_self]
  simpa [loss] using hc


def Equalized (U : Frame) (F : MapV) :=
  ∀ y, ∀ j ∈ U.whole, K F (loss j) y = K F ones y / 5

theorem loss_sum (U : Frame) (y : V) :
    (∑ j ∈ U.whole, dot (loss j) y) = dot ones y := by
  unfold dot
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul]
  have hh : (∑ j ∈ U.whole, loss j p) = 1 := by
    have hc := congrArg (fun n : ℕ => (n : ℚ)) (RowPeaks.inc_sum p U.l)
    simpa [Frame.whole,loss,RowPeaks.inc] using hc
  rw [hh]
  rfl

def contrasts (U : Frame) : List V :=
  [sub (loss U.a) 1 (loss U.l),sub (loss U.b) 1 (loss U.l),
   sub (loss U.c) 1 (loss U.l),sub (loss U.d) 1 (loss U.l)]

theorem flatten (U : Frame) (F : MapV) (hf : Good F) (hk : ∀ v ∈ contrasts U, F v = 0) :
    Equalized U F := by
  intro y j hj
  have hh (i : J) (hi : sub (loss i) 1 (loss U.l) ∈ contrasts U) :
      dot (loss i) (F y) = dot (loss U.l) (F y) := by
    have he : dot (sub (loss i) 1 (loss U.l)) (F y) = 0 := by
      rw [← hf.1,hk _ hi,swap,zero_right]
    rw [sub_left,one_mul] at he
    exact sub_eq_zero.mp he
  have ha := hh U.a (by simp [contrasts])
  have hb := hh U.b (by simp [contrasts])
  have hc := hh U.c (by simp [contrasts])
  have hd := hh U.d (by simp [contrasts])
  have hs := loss_sum U (F y)
  rw [U.sum5] at hs
  unfold K
  simp only [Frame.whole,U.all,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl <;> linarith only [hs,ha,hb,hc,hd]

theorem loss_payment (U : Frame) (F : MapV) (hf : Good F) (he : Equalized U F)
    (j : J) (hj : j ∈ U.whole) :
    dot (visible j) (F (z j)) = 4/5 * K F ones ones := by
  have hx : visible j = comb 1 ones (-1) (loss j) := by
    funext p
    by_cases h : free p j <;> norm_num [visible,comb,ones,loss,h]
  have hz : z j = comb 21 ones (-100) (loss j) := by
    funext p
    by_cases h : free p j <;> norm_num [z,iz,comb,ones,loss,h]
  change K F (visible j) (z j) = _
  rw [hx,hz,k_comb,k_comb' F hf,k_comb' F hf,
    he (loss j) j hj,k_swap F hf ones (loss j),he ones j hj]
  ring

theorem revenue (U : Frame) (F : MapV) (hf : Good F) (he : Equalized U F)
    (ht : 9 ≤ tr F) : 4500 ≤ ∑ j ∈ U.full, dot (visible j) (F (z j)) := by
  have h : (∑ j, dot (visible j) (F (z j))) = 500 * tr F + 4*K F ones ones := by
    simp only [K,dot]
    rw [sum_comm]
    simp only [row_pay F hf,sum_add_distrib,← mul_sum,ones,one_mul,tr]
  have hh := U.sumSides (fun j => dot (visible j) (F (z j)))
  rw [sum_congr rfl (loss_payment U F hf he),sum_const,U.whole_size,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  unfold Frame.full
  linarith only [ht,h,hh]

def silent (F : MapV) (u : V) := ∀ y, dot u (F y) = 0

theorem silent_of (F : MapV) (hf : Good F) {u : V} (hu : F u = 0) : silent F u := by
  intro y
  rw [← hf.1,hu,swap,zero_right]

theorem silent.sub (F : MapV) {u v : V} (hu : silent F u) (hv : silent F v) (a : ℚ) :
    silent F (sub u a v) := by
  intro y
  rw [sub_left,hu,hv]
  ring

theorem adj (F : MapV) (hf : Good F) (x y : V) : dot x (F y) = dot y (F x) := by
  rw [← hf.1,swap]

theorem split_projection (F : MapV) (hf : Good F) (x z : V) (t : ℚ) :
    4*t*dot x (F z) ≤ dot (sub x (-t) z) (F (sub x (-t) z)) := by
  have hh := nonneg (F (sub x t z))
  rw [hf.2,hf.1,sub_left,adj F hf x,adj F hf z,sub_left,sub_left,adj F hf z x] at hh
  rw [sub_left,adj F hf x (sub x (-t) z),adj F hf z (sub x (-t) z),
    sub_left,sub_left,adj F hf z x]
  linarith only [hh]

theorem contract (F : MapV) (hf : Good F) (y m : V) (hm : silent F m) (k : ℚ) :
    dot y (F y) ≤ dot (sub y k m) (sub y k m) := by
  let x := sub y k m
  have hh := nonneg (sub x 1 (F y))
  rw [sub_left,sub_right x x 1 (F y),sub_right (F y) x 1 (F y),
    swap (F y) x,hf.2 y y,hf.1 y y] at hh
  have hx : dot x (F y) = dot y (F y) := by rw [sub_left,hm]; ring
  rw [hx] at hh
  change _ ≤ dot x x
  linarith only [hh]

def fitsGram (x z m : V) (a b c d e f : ℚ) : Prop :=
  dot x x = a ∧ dot z z = b ∧ dot m m ≤ c ∧
  dot x z = d ∧ dot x m = e ∧ dot z m = f

theorem quadratic (F : MapV) (hf : Good F) (x z m : V) (hm : silent F m)
    (a b c d e f : ℚ) (hc : 0 < c) (hg : fitsGram x z m a b c d e f) (t : ℚ) :
    4*c*t*dot x (F z) ≤ (a*c-e*e)+2*t*(d*c-e*f)+t*t*(b*c-f*f) := by
  obtain ⟨ha,hb,hc',hd,he,hf'⟩ := hg
  let y := sub x (-t) z
  let k := (e+t*f)/c
  have hk : k*c = e+t*f := div_mul_cancel₀ _ (ne_of_gt hc)
  have hy : dot y y = a + 2*t*d + t*t*b := by
    rw [sub_left,sub_right,sub_right,swap z x,← ha,← hb,← hd]
    ring
  have hv : dot y m = e+t*f := by
    rw [sub_left,← he,← hf']
    ring
  have h₁ : 4*t*dot x (F z) ≤ dot (sub y k m) (sub y k m) :=
    (split_projection F hf x z t).trans (contract F hf y m hm k)
  rw [sub_left,sub_right y y k m,sub_right m y k m,swap m y] at h₁
  have h₂ : 4*t*dot x (F z) ≤
      a+2*t*d+t*t*b-2*k*(e+t*f)+k*k*c := by
    rw [← hy,← hv]
    linarith only [h₁,mul_le_mul_of_nonneg_left hc' (mul_self_nonneg k)]
  calc
    _ = (4*t*dot x (F z))*c := by ring
    _ ≤ (a+2*t*d+t*t*b-2*k*(e+t*f)+k*k*c)*c :=
      mul_le_mul_of_nonneg_right h₂ hc.le
    _ = (a+2*t*d+t*t*b)*c-2*(k*c)*(e+t*f)+(k*c)^2 := by ring
    _ = _ := by rw [hk]; ring


theorem vertex (r a b c L X Y : ℚ)
    (test : ∀ t : ℚ, 4*c*t*r ≤ X+2*t*a+t*t*b)
    (hc : 0 < c) (hb : 0 < b) (hy : 0 < Y)
    (he : Y = 2*L*c-74*a) (hs : 5476*X*b ≤ Y*Y) :
    74*r ≤ L := by
  let t := Y/(74*b)
  have hp : 0 < 74*b := by linarith only [hb]
  have ht : 0 < t := div_pos hy hp
  have ht' : t * (74*b) = Y := div_mul_cancel₀ _ (ne_of_gt hp)
  have hx : X ≤ t*t*b := by
    apply le_of_mul_le_mul_right _ (show 0 < 5476*b by linarith only [hb])
    calc
      _ = 5476*X*b := by ring
      _ ≤ Y*Y := hs
      _ = _ := by rw [← ht']; ring
  have hh : 4*c*r ≤ 2*a + 2*t*b := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [test t,hx]
  apply le_of_mul_le_mul_right _ hc
  linarith only [he,ht',hh]



theorem col_good (F : MapV) (hf : Good F) (x z m : V) (hm : silent F m)
    (d s L : ℕ) (hg : fitsGram x z m 20 40025 (20+2*(s:ℚ)+Price.q s (d-1))
      420 (20+(s:ℚ)) (21*(20+(s:ℚ))))
    (h : Price.colGood d s L = true) :
    74*dot x (F z) ≤ L := by
  simp only [Price.colGood,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hz⟩,hy⟩,hs⟩ := h
  let c : ℚ := 20 + 2*(s:ℚ)+Price.q s (d-1)
  let e : ℚ := 20 + (s:ℚ)
  let f : ℚ := 21*e
  have hc' : 0 < c := by unfold c; exact_mod_cast hc
  refine vertex _ (420*c-e*f) (40025*c-f*f) c L
    (20*c-e*e) ((2*(L:ℚ)-74*420)*c+74*e*f)
    (quadratic F hf x z m hm _ _ _ _ _ _ hc' hg) hc' ?_ ?_ ?_ ?_
  · unfold f e c; exact_mod_cast hz
  · unfold f e c; exact_mod_cast hy
  · ring
  · unfold f e c; exact_mod_cast hs


/- A full column must belong to at least one of the twelve tiles.
   The integer prices need only the number of such tiles, the sum of
   their heights and a bound on the largest multiplicity. -/
open RowPeaks (Tiles takeC vm hit sel)

def mask (S : Box) : V := fun p => if p ∈ S.1 then 1 else 0
def err (U : Frame) (Y : Tiles) (j : J) : V := fun p => U.extra Y p j
def value (Y : Tiles) (j : J) := ∑ S ∈ takeC Y j, Price.unitCost 1 S.1.card
def excess (U : Frame) (Y : Tiles) (j : J) := ∑ p, U.extra Y p j

def Priced (U : Frame) (Y : Tiles) := ∀ j ∈ U.full,
  ∃ L : ℕ, 111728 + L ≤ value Y j ∧
    (50000 ≤ L ∨ Price.colGood (takeC Y j).card (excess U Y j) L = true)

theorem err_norm {U : Frame} {Y : Tiles} {j : J} (hj : j ∈ U.full) :
    dot (err U Y j) (err U Y j) ≤ (Price.q (excess U Y j) ((takeC Y j).card - 1):ℚ) :=
  RowPeaks.square_cast univ (fun p => U.extra Y p j) _ (fun _ _ => U.col_extra hj)

theorem vis_norm (j : J) : dot (visible j) (visible j) = 20 := by
  have he (p : P) : visible j p * visible j p = (hit p j : ℚ) := by
    by_cases h : free p j <;> simp [h,visible,hit]
  simp only [dot,he,← Nat.cast_sum,RowPeaks.column_hits]
  norm_num

theorem vis_z (j : J) : dot (visible j) (z j) = 420 := by
  have he (p : P) : visible j p * z j p = 21*(hit p j : ℚ) := by
    by_cases h : free p j <;> simp [h,visible,hit,z,iz]
  simp only [dot,he,← mul_sum,← Nat.cast_sum,RowPeaks.column_hits]
  norm_num

theorem err_x {U : Frame} {Y : Tiles} (h : U.Cover Y) (j : J) :
    dot (err U Y j) (visible j) = (excess U Y j:ℚ) := by
  unfold dot err excess
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  by_cases hp : free p j
  · simp [visible,hp]
  · simp [U.outside h p j hp]

theorem err_z {U : Frame} {Y : Tiles} (h : U.Cover Y) (j : J) :
    dot (err U Y j) (z j) = 21*(excess U Y j:ℚ) := by
  unfold dot err excess
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hp : free p j
  · simp [z,iz,hp,mul_comm]
  · simp [U.outside h p j hp]

theorem killed {U : Frame} {Y : Tiles} (h : U.Cover Y) {j : J} (hj : j ∈ U.full)
    (F : MapV) (hf : Good F) (hk : ∀ S ∈ Y, F (mask S) = 0) :
    silent F (sub (visible j) (-1) (err U Y j)) := by
  intro y
  have hm (p : P) : (vm Y p j:ℚ) = ∑ S ∈ takeC Y j, mask S p := by
    rw [RowPeaks.col_count,Nat.cast_sum]
    apply sum_congr rfl
    intro S _
    by_cases h : p ∈ S.1 <;> simp [h,mask]
  have hz : (∑ p, (vm Y p j:ℚ)*F y p) = 0 := by
    simp only [hm,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro S hs
    change dot (mask S) (F y) = 0
    rw [← hf.1,hk S (mem_filter.mp hs).1,swap,zero_right]
  have hv (p : P) : (vm Y p j:ℚ) = visible j p + err U Y j p := by
    rw [U.split_vm h p hj]
    by_cases hp : free p j <;> simp [hit,visible,hp,err]
  simp only [hv,add_mul,sum_add_distrib] at hz
  change dot (visible j) (F y) + dot (err U Y j) (F y) = 0 at hz
  rw [sub_left]
  linarith only [hz]


theorem one_column {U : Frame} {Y : Tiles} (h : U.Cover Y) (hp : Priced U Y)
    (F : MapV) (hf : Good F) (hk : ∀ S ∈ Y, F (mask S) = 0) {j : J} (hj : j ∈ U.full) :
    74*dot (visible j) (F (z j)) + 111728 ≤ (value Y j : ℚ) := by
  obtain ⟨L,hl,hb⟩ := hp j hj
  have hm : 111728+(L:ℚ) ≤ value Y j := by exact_mod_cast hl
  have hg : 74*dot (visible j) (F (z j)) ≤ L := by
    rcases hb with hb|hb
    · have hh := reflection F hf (visible j) (z j)
      rw [fee,vis_z,vis_norm,z_norm] at hh
      have hh' : (50000:ℚ) ≤ L := by exact_mod_cast hb
      nlinarith only [hh,hh',sq_nonneg (dot (visible j) (F (z j))-660)]
    refine col_good F hf _ _ _ (killed h hj F hf hk) _ _ _ ?_ hb
    unfold fitsGram
    rw [sub_left,sub_right,sub_right,sub_right,swap (visible j) (err U Y j),
      swap (z j) (visible j),swap (z j) (err U Y j),vis_norm,z_norm,vis_z,err_x h,err_z h]
    refine ⟨rfl,rfl,?_,rfl,by ring,by ring⟩
    linarith only [err_norm (Y:=Y) hj]
  linarith only [hg,hm]

theorem regroup {U : Frame} {Y : Tiles} (h : U.Cover Y) :
    (∑ j ∈ U.full, value Y j) =
    ∑ S ∈ Y, Price.unitCost 1 S.1.card * (S.2.card - U.widthD S.2) := by
  simp only [value,takeC,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hs
  rw [← U.full_taken S.2 (h.valid S hs).2,mul_sum]
  simp [sel,mul_ite]

theorem column_floor {U : Frame} {Y : Tiles} (h : U.Cover Y) (hp : Priced U Y) :
    74*4500 + 111728*25 ≤
    ∑ S ∈ Y, Price.unitCost 1 S.1.card * (S.2.card - U.widthD S.2) := by
  obtain ⟨F,hf,hk,ht⟩ := projected (contrasts U ++ Y.toList.map mask)
  have hc : ∀ S ∈ Y, F (mask S) = 0 := by
    intro S hs
    exact hk _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨S,mem_toList.mpr hs,rfl⟩)))
  have he := flatten U F hf (fun v hv => hk _ (List.mem_append.mpr (.inl hv)))
  have hn : (Y.card:ℚ) ≤ 12 := by exact_mod_cast h.size
  rw [List.length_append,show (contrasts U).length = 4 from rfl,List.length_map,length_toList,Nat.cast_add] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have hr := revenue U F hf he (by linarith only [ht,hn])
  have hh := sum_le_sum (s:=U.full) fun j hj => one_column h hp F hf hc hj
  rw [sum_add_distrib,← mul_sum,sum_const,U.full_size,nsmul_eq_mul,← Nat.cast_sum] at hh
  rw [← regroup h]
  have hx : (74:ℚ)*4500 + 111728*25 ≤ ((∑ j ∈ U.full, value Y j):ℕ) := by
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hr,hh]
  exact_mod_cast hx


theorem pricing {U : Frame} {Y : Tiles} (h : U.Cover Y) : Priced U Y := by
  intro j hj
  obtain ⟨hd,hd',hs,hu⟩ := U.heights h hj
  exact Price.col_limit (takeC Y j).card (excess U Y j) (takeC Y j)
    (fun S => S.1.card) hd hd' rfl hs
    (fun S hs => by
      have hh := U.dims (h.valid S (mem_filter.mp hs).1)
      exact ⟨hh.1,hh.2.1⟩) hu

end ColPeaks


namespace RowPeaks
open Finset
set_option maxHeartbeats 1300000

theorem pair_side (A : Col) (j : J) (hj : j ∈ A) (hn : A.card = 2) :
    ∃ a : J, j ≠ a ∧ A = {j,a} := by
  have hh : (A.erase j).card = 1 := by rw [card_erase_of_mem hj,hn]
  obtain ⟨a,ha⟩ := card_eq_one.mp hh
  have hn : j ∉ A.erase j := notMem_erase _ _
  rw [ha,mem_singleton] at hn
  exact ⟨a,hn,by rw [← ha,insert_erase hj]⟩


theorem three_side (C : Col) (hn : C.card = 3) :
    ∃ b c d : J, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ C = {b,c,d} := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < C.card by omega)
  have he : (C.erase b).card = 2 := by rw [card_erase_of_mem hb,hn]
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (C.erase b).card by omega)
  obtain ⟨d,hcd,hd⟩ := pair_side (C.erase b) c hc he
  have hh : b ∉ C.erase b := notMem_erase _ _
  rw [hd,mem_insert,mem_singleton,not_or] at hh
  exact ⟨b,c,d,hh.1,hh.2,hcd,by rw [← hd,insert_erase hb]⟩


theorem framed (j : J) (A : Col) (hj : j ∈ A)
    (ha : ∀ i ∈ A, i.val / 5 = j.val / 5) : ∃ U : Frame, U.l = j ∧ A = U.both := by
  have he : j ∈ zone j := by simp [zone]
  let T := (zone j).erase j
  have hm : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem he,zone_size]
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < T.card by omega)
  have hc : (T.erase a).card = 3 := by rw [card_erase_of_mem ha',hm]
  obtain ⟨b,c,d,hbc,hbd,hcd,hd⟩ := three_side (T.erase a) hc
  have hn : a ∉ T.erase a := notMem_erase _ _
  simp only [hd,mem_insert,mem_singleton,not_or] at hn
  obtain ⟨hab,hac,had⟩ := hn
  have ht : T = {a,b,c,d} := by rw [← hd,insert_erase ha']
  have hu : j ∉ T := notMem_erase _ _
  simp only [ht,mem_insert,mem_singleton,not_or] at hu
  obtain ⟨hja,hjb,hjc,hjd⟩ := hu
  have hall : zone j = {j,a,b,c,d} := by rw [← ht]; exact (insert_erase he).symm
  have hs : A.erase j ⊆ zone j := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,Fin.ext (ha i (mem_erase.mp hi).2)⟩
  exact ⟨⟨j,a,b,c,d,hja,hjb,hjc,hjd,hab,hac,had,hbc,hbd,hcd,hall,
    A.erase j,hs,notMem_erase _ _⟩,rfl,(insert_erase hj).symm⟩

def axis (C : Col) : Row := univ.filter fun p => ∀ j ∈ C, free p j

def candidates (L : List Col) : Tiles :=
  (L.toFinset.image (fun X => (axis X,X))).filter (fun S => S.1.Nonempty ∧ S.2.Nonempty)

theorem candidate_count (L : List Col) :
    (candidates L).card ≤ L.length := by
  unfold candidates
  exact (card_le_card (filter_subset _ _)).trans (card_image_le.trans (List.toFinset_card_le L))

theorem candidate_visit {L : List Col} (p : P) (j : J) (C : Col) (hC : C ∈ L)
    (hj : j ∈ C) (hp : ∀ i ∈ C, free p i) :
    1 ≤ vm (candidates L) p j := by
  have ha : p ∈ axis C := mem_filter.mpr ⟨mem_univ _,hp⟩
  have ht : (axis C,C) ∈ takeR (candidates L) p := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,⟨p,ha⟩,⟨j,hj⟩⟩,ha⟩
    exact mem_image.mpr ⟨C,List.mem_toFinset.mpr hC,rfl⟩
  exact (show 1 ≤ sel C j by simp [sel,hj]).trans
    (single_le_sum (f:=fun S : Box => sel S.2 j) (fun _ _ => Nat.zero_le _) ht)

theorem candidate_valid (U : Frame) {L : List Col} (hl : ∀ C ∈ L, U.l ∉ C)
    (S : Box) (hs : S ∈ candidates L) : U.accepts S := by
  obtain ⟨hm,hx,hy⟩ := mem_filter.mp hs
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hm
  refine ⟨⟨hx,hy,?_⟩,hl C (List.mem_toFinset.mp hC)⟩
  intro p hp
  exact (mem_filter.mp hp).2


theorem uncover (U : Frame) (L : List Col) (hn : L.length ≤ 12)
    (hl : ∀ C ∈ L, U.l ∉ C) (hnc : ¬U.Cover (candidates L)) :
    ∃ p j, free p j ∧ ¬(j ∈ U.both ∧ ∀ i ∈ U.both, free p i) ∧
      ¬(j ∈ ({U.l} : Col) ∧ ∀ i ∈ ({U.l} : Col), free p i) ∧
      ∀ C ∈ L, j ∈ C → ¬∀ i ∈ C, free p i := by
  by_contra ht
  apply hnc
  refine ⟨(candidate_count L).trans hn, candidate_valid U hl,?_⟩
  intro p j hf
  by_contra hh
  unfold Frame.vis at hh
  have hn : j ≠ U.l := by
    intro he
    subst j
    rw [mouth,ite_eq_left rfl,hit,ite_eq_left hf] at hh
    omega
  refine ht ⟨p,j,hf,?_,?_,?_⟩
  · intro hm
    have hg : j ∈ U.group := (mem_insert.mp hm.1).resolve_left hn
    have hr := (U.gate_iff p).mpr hm.2
    rw [Frame.wide,hr,one_mul,sel,ite_eq_left hg] at hh
    omega
  · intro hm
    exact hn (mem_singleton.mp hm.1)
  · intro C hC hj hp
    have hx := candidate_visit p j C hC hj hp
    omega

theorem covered_impossible (U : Frame) (Y : Tiles) (h : U.Cover Y)
    (hr : U.Priced Y) (hc : ColPeaks.Priced U Y)
    (ht : ∀ S ∈ Y, U.bill S ≤ 2733795) : False := by
  have hh := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul] at hh
  have hu : (∑ S ∈ Y, U.bill S) ≤ 12*2733795 :=
    hh.trans (Nat.mul_le_mul_right _ h.size)
  have he : (∑ S ∈ Y, U.bill S) =
      (∑ S ∈ Y, U.assigned S) +
      (∑ S ∈ Y, Price.unitCost 1 S.1.card * (S.2.card - U.widthD S.2)) := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    rfl
  rw [he] at hu
  have h₃ := U.row_floor h hr
  have h₄ := ColPeaks.column_floor h hc
  omega

theorem impossible (U : Frame) (Y : Tiles) : ¬ U.Cover Y := by
  intro h
  exact covered_impossible U Y h (U.pricing h) (ColPeaks.pricing h)
    (fun S hs => U.geometry (h.valid S hs))

theorem singleton (j : J) (A B : Col) (hj : j ∈ A) (hk : j ∈ B)
    (ha : ∀ i ∈ A, i.val / 5 = j.val / 5) (hB : B.card = 1)
    (L : List Col) (hn : L.length ≤ 12) (hl : ∀ C ∈ L, j ∉ C) :
    ∃ p k, free p k ∧ ¬(k ∈ A ∧ ∀ i ∈ A, free p i) ∧
      ¬(k ∈ B ∧ ∀ i ∈ B, free p i) ∧ ∀ C ∈ L, k ∈ C → ¬∀ i ∈ C, free p i := by
  obtain ⟨b,rfl⟩ := card_eq_one.mp hB
  have he := mem_singleton.mp hk
  subst b
  obtain ⟨U,hu,h₁⟩ := framed j A hj ha
  subst j
  subst A
  exact uncover U L hn hl (impossible U _)

theorem solution :
  let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let z := fun (p : Fin 25) (k : Fin 30) => (M.getD p.val 0).testBit k.val = false; let fits := fun (p : Fin 25) (A : Finset (Fin 30)) => ∀ a ∈ A, z p a; ∀ (j : Fin 30) (A B : Finset (Fin 30)), j.val < 25 → j ∈ A → j ∈ B → 2 ≤ A.card → (∀ a ∈ A, a.val / 5 = j.val / 5) → (∀ b ∈ B, b.val / 5 = j.val / 5) → (∀ p, z p j → fits p A ∨ fits p B) → A ∩ B = {j} → A.card + B.card ≤ 6 → B.card = 1 → ∀ Y : List (Finset (Fin 30)), Y.length = 12 → (∀ C ∈ Y, j ∉ C) → ∃ p k, z p k ∧ ¬ (k ∈ A ∧ fits p A) ∧ ¬ (k ∈ B ∧ fits p B) ∧ ∀ C ∈ Y, k ∈ C → ¬ fits p C := by
  intro M z fits j A B _ hj hk _ ha _ _ _ _ hB L hn hl
  exact singleton j A B hj hk ha hB L hn.le hl

end RowPeaks

theorem OG.S4f98dbd6566a843e1ce6baf3085368a3 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let z := fun (p : Fin 25) (k : Fin 30) => (M.getD p.val 0).testBit k.val = false; let fits := fun (p : Fin 25) (A : Finset (Fin 30)) => ∀ a ∈ A, z p a; ∀ (j : Fin 30) (A B : Finset (Fin 30)), j.val < 25 → j ∈ A → j ∈ B → 2 ≤ A.card → (∀ a ∈ A, a.val / 5 = j.val / 5) → (∀ b ∈ B, b.val / 5 = j.val / 5) → (∀ p, z p j → fits p A ∨ fits p B) → A ∩ B = {j} → A.card + B.card ≤ 6 → B.card = 1 → ∀ Y : List (Finset (Fin 30)), Y.length = 12 → (∀ C ∈ Y, j ∉ C) → ∃ p k, z p k ∧ ¬ (k ∈ A ∧ fits p A) ∧ ¬ (k ∈ B ∧ fits p B) ∧ ∀ C ∈ Y, k ∈ C → ¬ fits p C := by
  exact RowPeaks.solution
