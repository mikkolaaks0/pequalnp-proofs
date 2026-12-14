import OpenGoat.Computations.OddLines

/-!
Extremal nonincidence in a plane of order five.

For each possible number n of chosen lines, upper n is exactly the
largest number of points one may take without meeting a chosen line
in the displayed incidence plane. The upper bound applies to any
binary incidence table with the four properties of OddLines.Plane.
For equality we exhibit just one pair of sets per n.
-/
namespace Repeated
open Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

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


theorem arbitraryPlane (A : OddLines.Plane) (R : Row) (T : Col)
    (miss : ∀ p ∈ R, ∀ j ∈ T, A.a p j = 0) : R.card ≤ upper T.card := by
  by_cases hr : 0 < R.card
  · by_cases ht : 0 < T.card
    · exact planeRange A R T hr ht miss
    · rw [show T.card = 0 by omega]
      change R.card ≤ 25
      simpa [P] using card_le_univ R
  · omega

def pointsFor (n : ℕ) : Row :=
  let m := ([33554431,32472030,15428510,15297180,6908060,6907932,164071,163943,131175,8396899,8291,39,99,7,7,35,3,3,3,3,1,1,1,1,1,0,0,0,0,0,0] : List ℕ).getD n 0
  univ.filter (fun p : P => m.testBit p.val)
def linesFor (n : ℕ) : Col :=
  let m := ([0,1,33,2081,67617,67176481,687866136,688390424,696779032,294130068,831000980,965493016,965218716,1032610576,1032610584,969691548,1036940160,1036940176,1036940184,1036940188,1039104960,1039104976,1039104984,1039104988,1039104990,33554431,67108863,134217727,268435455,536870911,1073741823] : List ℕ).getD n 0
  univ.filter (fun j : J => m.testBit j.val)

theorem witnesses : ∀ n : Fin 31,
    (linesFor n.val).card = n.val ∧
    (pointsFor n.val).card = upper n.val ∧
    ∀ p ∈ pointsFor n.val, ∀ j ∈ linesFor n.val, incidence p j = 0 := by decide +kernel

/-- This characterises all achievable pairs of cardinalities. -/
theorem profile (n : Fin 31) (k : ℕ) :
    (∃ (R : Row) (T : Col), T.card = n.val ∧ R.card = k ∧
       ∀ p ∈ R, ∀ j ∈ T, incidence p j = 0) ↔ k ≤ upper n.val := by
  constructor
  · rintro ⟨R,T,rfl',rfl,h⟩
    rw [← rfl']
    exact arbitraryPlane geometricPlane R T h
  · intro hk
    obtain ⟨a,b,c⟩ := witnesses n
    obtain ⟨R,sub,hR⟩ := Finset.exists_subset_card_eq (s := pointsFor n.val)
      (n := k) (by omega)
    exact ⟨R,linesFor n.val,a,hR,fun p hp => c p (sub hp)⟩

private theorem bigPairs : ∀ i : Fin 26, ∀ j : Fin 31, let k := i.val
    let n := j.val
    k ≤ upper n → 48 ≤ k*n →
    (k = 6 ∧ n = 9) ∨
    (k = 10 ∧ n = 5) ∨
    (k = 5 ∧ n = 10) ∨
    (k = 7 ∧ n = 7) ∨
    (k = 8 ∧ n = 6) ∨
    (k = 6 ∧ n = 8) ∨
    (k = 4 ∧ n = 12) := by decide +kernel

/-- All shapes with area at least 48. In particular there is a gap
    between area 50 and area 54. -/
theorem large (A : OddLines.Plane) (R : Row) (T : Col)
    (miss : ∀ p ∈ R, ∀ j ∈ T, A.a p j = 0)
    (h : 48 ≤ R.card * T.card) :
    let k := R.card
    let n := T.card
    (k = 6 ∧ n = 9) ∨
    (k = 10 ∧ n = 5) ∨
    (k = 5 ∧ n = 10) ∨
    (k = 7 ∧ n = 7) ∨
    (k = 8 ∧ n = 6) ∨
    (k = 6 ∧ n = 8) ∨
    (k = 4 ∧ n = 12) := by
  have a : R.card ≤ 25 := by simpa [P] using card_le_univ R
  have b : T.card ≤ 30 := by simpa [J] using card_le_univ T
  exact bigPairs ⟨R.card,Nat.lt_succ_of_le a⟩ ⟨T.card,Nat.lt_succ_of_le b⟩
    (arbitraryPlane A R T miss) h

theorem area (A : OddLines.Plane) (R : Row) (T : Col)
    (miss : ∀ p ∈ R, ∀ j ∈ T, A.a p j = 0) :
    R.card * T.card ≤ 50 ∨ (R.card = 6 ∧ T.card = 9) := by
  by_cases h : 48 ≤ R.card * T.card
  · rcases large A R T miss h with a|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact Or.inr a
    all_goals left; simp [a,b]
  · left; omega

end Repeated
