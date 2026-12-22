import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace SharedGeometryThird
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

def B33840 : Finset (Fin 25) := {4,5,10,15}

theorem shared_33840 : cols A ∩ cols B33840 = {2,12} := by
  ext j
  revert j
  decide

theorem rows_33840_2 :
    outside B33840 2 = {3,8,9,11,14,16,18,19,20,21,24} := by
  ext i
  revert i
  decide

theorem common_33840_2 :
    cols (outside B33840 2) = {2,14} := by
  rw [rows_33840_2]
  ext k
  revert k
  decide

theorem rows_33840_12 :
    outside B33840 12 = {3,7,8,12,14,16,17,19,21,22,24} := by
  ext i
  revert i
  decide

theorem common_33840_12 :
    cols (outside B33840 12) = {0,12} := by
  rw [rows_33840_12]
  ext k
  revert k
  decide

end SharedGeometryThird
