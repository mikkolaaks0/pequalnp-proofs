import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace MissingRow
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false


abbrev I := Fin 25
abbrev J := Fin 30



def A : Finset I := {0,1,5,6,13,23}
def B : Finset I := {3,10}
def C : Finset I := {9,10,16,22}
def cols (s : Finset I) := univ.filter (fun j => ∀ i ∈ s, z i j)
def supply (s : Finset I) (i : I) (j : J) : Prop := i ∈ s ∧ j ∈ cols s

theorem fixed :
    cols A = {2,4,7,8,12,19,23,24,28} ∧
    cols B = {1,2,4,5,6,7,9,10,12,14,15,16,17,20,21,24,26,28,29} ∧
    cols C = {3,5,6,7,9,13,18,23,25} := by decide

theorem tenth : ∀ j, z 10 j → j ∈ cols B ∨ j ∈ cols C := by decide

/-- Deleting all of row 10 has no effect after these two fixed blocks. -/
theorem residual (i : I) (j : J) :
    (i ≠ 10 ∧ z i j) ∧ ¬(supply A i j ∨ supply B i j ∨ supply C i j) ↔
    z i j ∧ ¬(supply A i j ∨ supply B i j ∨ supply C i j) := by
  refine ⟨fun h => ⟨h.1.2,h.2⟩,?_⟩
  rintro ⟨clear,left⟩
  refine ⟨⟨?_,clear⟩,left⟩
  rintro rfl
  rcases tenth j clear with b|c
  · exact left (.inr (.inl ⟨by decide,b⟩))
  · exact left (.inr (.inr ⟨by decide,c⟩))

/-- Each cell covered by the truncated products is covered by
    the corresponding full product as well. -/
theorem drop_intersection {K : Type} (t : Finset K)
    (e : Finset (I × J)) (r : K → Finset (I × J))
    (h : e ⊆ t.biUnion (fun k => e ∩ r k)) :
    ∀ x ∈ e, ∃ k ∈ t, x ∈ r k := by
  intro x hx
  obtain ⟨k,hk,hxk⟩ := mem_biUnion.mp (h hx)
  exact ⟨k,hk,(mem_inter.mp hxk).2⟩

end MissingRow
