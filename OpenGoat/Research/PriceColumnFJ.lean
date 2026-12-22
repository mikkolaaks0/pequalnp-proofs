import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace DoubleColumn
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false

def A : Finset (Fin 25) := {0,1,5,6,13,23}
def outside (B : Finset (Fin 25)) (j : Fin 30) :=
  univ.filter (fun i => z i j ∧ i ∉ A ∧ i ∉ B)
def cols (S : Finset (Fin 25)) :=
  univ.filter (fun k => ∀ i ∈ S, z i k)

theorem forced (B : Finset (Fin 25)) (j : Fin 30)
    (pair : (B,j) ∈ ([({3,5,10,15},12),({3,5,10,19},12)] :
      List (Finset (Fin 25) × Fin 30)))
    (no15 : (15 : Fin 25) ∉ B) : B = {3,5,10,19} ∧ j = 12 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with h | h
  · rw [h.1] at no15
    exact (no15 (by decide)).elim
  · exact h

theorem extract :
    outside {3,5,10,19} 12 = {4,7,8,12,14,15,16,17,21,22,24} := by
  ext i
  revert i
  decide

theorem common : cols (outside {3,5,10,19} 12) = {12,22} := by
  rw [extract]
  ext i
  revert i
  decide

end DoubleColumn
