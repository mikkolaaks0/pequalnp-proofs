import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace QuotaTransport
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false


abbrev I := Fin 25
abbrev J := Fin 30



/-- A cover with multiplicity at least three at each point and line.
    All positions are kept in the same order. -/
def sufficient {U V K : Type} [Fintype K] [DecidableEq U] [DecidableEq V] (ok : U → V → Prop)
    (a : K → Finset U) (b : K → Finset V) : Prop :=
  (∀ k, ∀ i ∈ a k, ∀ j ∈ b k, ok i j) ∧
  (∀ i j, ok i j → ∃ k, i ∈ a k ∧ j ∈ b k) ∧
  (∀ i, 3 ≤ (univ.filter fun k => i ∈ a k).card) ∧
  (∀ j, 3 ≤ (univ.filter fun k => j ∈ b k).card)

theorem pullback {U V K : Type} [Fintype K] [DecidableEq U] [DecidableEq V]
    {ok : U → V → Prop} (p : U → U) (q : V → V)
    (same : ∀ i j, ok (p i) (q j) ↔ ok i j)
    (a a' : K → Finset U) (b b' : K → Finset V)
    (ha : ∀ k i, i ∈ a k ↔ p i ∈ a' k)
    (hb : ∀ k j, j ∈ b k ↔ q j ∈ b' k)
    (h : sufficient ok a' b') : sufficient ok a b := by
  obtain ⟨clear,cover,points,lines⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro k i hi j hj
    exact (same i j).mp (clear k _ ((ha k i).mp hi) _ ((hb k j).mp hj))
  · intro i j h
    obtain ⟨k,hi,hj⟩ := cover _ _ ((same i j).mpr h)
    exact ⟨k,(ha k i).mpr hi,(hb k j).mpr hj⟩
  · intro i
    have e : (univ.filter fun k => i ∈ a k) = (univ.filter fun k => p i ∈ a' k) := by
      ext k
      simp only [mem_filter, ha]
    rw [e]
    exact points _
  · intro j
    have e : (univ.filter fun k => j ∈ b k) = (univ.filter fun k => q j ∈ b' k) := by
      ext k
      simp only [mem_filter, hb]
    rw [e]
    exact lines _

def p (i : I) : I := ⟨5 * (i.val / 5) + (6 - i.val % 5) % 5, by omega⟩
def q (j : J) : J := ([1,0,4,3,2,21,20,24,23,22,16,15,19,18,17,
  11,10,14,13,12,6,5,9,8,7,25,26,27,28,29] : List J).getD j.val 0

theorem reflection :
    (∀ i, p (p i) = i) ∧ (∀ j, q (q j) = j) ∧
    (∀ i j, z (p i) (q j) ↔ z i j) ∧
    p 2 = 4 ∧ q 18 = 13 := by decide

def A : Finset I := {0,1,5,6,13,23}
def B : Finset I := {3,8,13,18}
def AC : Finset J := {2,4,7,8,12,19,23,24,28}
def BC : Finset J := {0,1,2,4,9,10,16,22,29}

theorem fixes_opening :
    A.image p = A ∧ B.image p = B ∧ AC.image q = AC ∧ BC.image q = BC := by decide

end QuotaTransport
