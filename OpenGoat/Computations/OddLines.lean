import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

def D : Col := univ.filter (free 23)
def K (T : Col) := (univ.filter fun p => ∀ j ∈ T, free p j).erase 10
def price (T : Col) := 100000 / (K T).card
theorem K_positive {X : Col} (h : X ⊆ D) : 0 < (K X).card :=
  card_pos.mpr ⟨23,mem_erase.mpr ⟨by decide,
    mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp (h hj)).2⟩⟩⟩


def baseFee (n : ℕ) := (1313407113546515968856347810488691459632747115701244033548920604799982916387960343639899096859508330038261853497210733109 >>> (16*n)) % 65536

private theorem sizes : ∀ i : Fin 26, ∀ j : Fin 31, let k := i.val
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
  refine sizes ⟨R.card,Nat.lt_succ_of_le rm⟩ ⟨T.card,Nat.lt_succ_of_le tm⟩ hr ht ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

end Repeated
