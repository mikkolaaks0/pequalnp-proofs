import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

namespace SharedColumn
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false


abbrev I := Fin 25
abbrev J := Fin 30
abbrev P := Fin 12

def A : Finset I := {0,1,5,6,13,23}
def B : Finset I := {4,5,7,10}
def a : Finset J := {2,4,7,8,12,19,23,24,28}
def b : Finset J := {1,3,5,7,12,15,16,18,20,28,29}

def shared (j : J) : Prop := j = 7 ∨ j = 12 ∨ j = 28
def need (i : I) (k : J) : Prop :=
  z i k ∧ ¬ (i ∈ A ∧ k ∈ a) ∧ ¬ (i ∈ B ∧ k ∈ b)

/-- A clear row outside both opening blocks that is not clear on k.
    Only entries with j different from k will be used. -/
def witness (j k : J) : I :=
  let v : List I :=
    if j = 7 then
      [20,11,12,3,9,12,19,0,3,11,16,17,9,3,22,11,9,16,3,18,9,18,19,3,12,3,9,11,16,20]
    else if j = 12 then
      [15,16,12,3,14,12,19,8,3,17,14,8,0,3,15,8,12,16,3,21,17,14,19,3,8,3,8,12,15,21]
    else
      [20,11,2,3,9,12,20,2,3,11,14,8,2,3,22,8,9,2,3,21,9,14,2,3,8,2,8,11,0,20]
  v.getD k.val 0

theorem common : ∀ j : J, j ∈ a ∧ j ∈ b ↔ (j = 7 ∨ j = 12 ∨ j = 28) := by
  decide

set_option maxHeartbeats 800000 in
theorem separate (j : J) (hj : shared j) :
    ∀ k : J, k ≠ j → need (witness j k) j ∧ ¬ z (witness j k) k := by
  unfold need
  rcases hj with rfl | rfl | rfl <;> decide

def compatible (hit : P → I → J → Prop) : Prop :=
  ∀ r i k h l, hit r i k → hit r h l → z i l

/-- Assume the eleven-rectangle exclusion for the residual outside j.
    Then two *further* positions must meet j. This yields four
    occurrences together with the two fixed opening blocks. -/
theorem two_more (j : J) (hj : shared j)
    (exclude : ∀ (u : Finset P) (hit : P → I → J → Prop), u.card = 11 →
      compatible hit → ¬ ∀ i k, need i k → k ≠ j → ∃ r ∈ u, hit r i k)
    (hit : P → I → J → Prop) (ok : compatible hit)
    (cover : ∀ i k, need i k → ∃ r, hit r i k) :
    ∃ r s : P, r ≠ s ∧ (∃ i, hit r i j) ∧ (∃ h, hit s h j) := by
  have hn : (0 : J) ≠ j := by rcases hj with rfl | rfl | rfl <;> decide
  obtain ⟨r, hr⟩ := cover _ _ (separate j hj 0 hn).1
  by_contra few
  have only : ∀ h, need h j → hit r h j := by
    intro h hh
    obtain ⟨s,hs⟩ := cover h j hh
    by_cases eq : r = s
    · rwa [eq]
    · exact (few ⟨r,s,eq,⟨_,hr⟩,⟨h,hs⟩⟩).elim
  apply exclude (univ.erase r) hit (by simp) ok
  intro i k hi hk
  obtain ⟨s, hs⟩ := cover i k hi
  refine ⟨s, mem_erase.mpr ⟨?_, mem_univ _⟩, hs⟩
  intro eq
  subst s
  obtain ⟨needed, bad⟩ := separate j hj k hk
  exact bad (ok r _ _ _ _ (only _ needed) hs)

end SharedColumn
