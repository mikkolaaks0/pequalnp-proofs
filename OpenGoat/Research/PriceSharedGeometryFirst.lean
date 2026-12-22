import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace SharedGeometryFirst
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

def B263328 : Finset (Fin 25) := {5,7,10,18}

theorem shared_263328 : cols A ∩ cols B263328 = {4,7,24} := by
  ext j
  revert j
  decide

theorem rows_263328_4 :
    outside B263328 4 = {2,3,8,11,12,15,16,17,20,21,22} := by
  ext i
  revert i
  decide

theorem common_263328_4 :
    cols (outside B263328 4) = {4} := by
  rw [rows_263328_4]
  ext k
  revert k
  decide

theorem rows_263328_7 :
    outside B263328 7 = {3,4,9,11,12,16,17,19,20,22,24} := by
  ext i
  revert i
  decide

theorem common_263328_7 :
    cols (outside B263328 7) = {7} := by
  rw [rows_263328_7]
  ext k
  revert k
  decide

theorem rows_263328_24 :
    outside B263328 24 = {2,3,9,11,14,15,17,19,21,22,24} := by
  ext i
  revert i
  decide

theorem common_263328_24 :
    cols (outside B263328 24) = {24} := by
  rw [rows_263328_24]
  ext k
  revert k
  decide

def B295968 : Finset (Fin 25) := {5,10,15,18}

theorem shared_295968 : cols A ∩ cols B295968 = {2,4,24} := by
  ext j
  revert j
  decide

theorem rows_295968_2 :
    outside B295968 2 = {3,4,8,9,11,14,16,19,20,21,24} := by
  ext i
  revert i
  decide

theorem common_295968_2 :
    cols (outside B295968 2) = {2} := by
  rw [rows_295968_2]
  ext k
  revert k
  decide

theorem rows_295968_4 :
    outside B295968 4 = {2,3,7,8,11,12,16,17,20,21,22} := by
  ext i
  revert i
  decide

theorem common_295968_4 :
    cols (outside B295968 4) = {4} := by
  rw [rows_295968_4]
  ext k
  revert k
  decide

theorem rows_295968_24 :
    outside B295968 24 = {2,3,7,9,11,14,17,19,21,22,24} := by
  ext i
  revert i
  decide

theorem common_295968_24 :
    cols (outside B295968 24) = {0,24} := by
  rw [rows_295968_24]
  ext k
  revert k
  decide

def B557096 : Finset (Fin 25) := {3,5,15,19}

theorem shared_557096 : cols A ∩ cols B557096 = {2,12,19,24} := by
  ext j
  revert j
  decide

theorem rows_557096_2 :
    outside B557096 2 = {4,8,9,10,11,14,16,18,20,21,24} := by
  ext i
  revert i
  decide

theorem common_557096_2 :
    cols (outside B557096 2) = {2} := by
  rw [rows_557096_2]
  ext k
  revert k
  decide

theorem rows_557096_12 :
    outside B557096 12 = {4,7,8,10,12,14,16,17,21,22,24} := by
  ext i
  revert i
  decide

theorem common_557096_12 :
    cols (outside B557096 12) = {12} := by
  rw [rows_557096_12]
  ext k
  revert k
  decide

theorem rows_557096_19 :
    outside B557096 19 = {2,8,9,11,12,14,16,17,20,22,24} := by
  ext i
  revert i
  decide

theorem common_557096_19 :
    cols (outside B557096 19) = {19} := by
  rw [rows_557096_19]
  ext k
  revert k
  decide

theorem rows_557096_24 :
    outside B557096 24 = {2,7,9,10,11,14,17,18,21,22,24} := by
  ext i
  revert i
  decide

theorem common_557096_24 :
    cols (outside B557096 24) = {24} := by
  rw [rows_557096_24]
  ext k
  revert k
  decide

end SharedGeometryFirst
