import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace SharedGeometrySecond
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

def B525352 : Finset (Fin 25) := {3,5,10,19}

theorem shared_525352 : cols A ∩ cols B525352 = {2,7,12,24} := by
  ext j
  revert j
  decide

theorem rows_525352_2 :
    outside B525352 2 = {4,8,9,11,14,15,16,18,20,21,24} := by
  ext i
  revert i
  decide

theorem common_525352_2 :
    cols (outside B525352 2) = {2,22} := by
  rw [rows_525352_2]
  ext k
  revert k
  decide

theorem rows_525352_7 :
    outside B525352 7 = {4,7,9,11,12,16,17,18,20,22,24} := by
  ext i
  revert i
  decide

theorem common_525352_7 :
    cols (outside B525352 7) = {7,22} := by
  rw [rows_525352_7]
  ext k
  revert k
  decide

theorem rows_525352_12 :
    outside B525352 12 = {4,7,8,12,14,15,16,17,21,22,24} := by
  ext i
  revert i
  decide

theorem common_525352_12 :
    cols (outside B525352 12) = {12,22} := by
  rw [rows_525352_12]
  ext k
  revert k
  decide

theorem rows_525352_24 :
    outside B525352 24 = {2,7,9,11,14,15,17,18,21,22,24} := by
  ext i
  revert i
  decide

theorem common_525352_24 :
    cols (outside B525352 24) = {24} := by
  rw [rows_525352_24]
  ext k
  revert k
  decide

def B589864 : Finset (Fin 25) := {3,5,16,19}

theorem shared_589864 : cols A ∩ cols B589864 = {2,7,12,19} := by
  ext j
  revert j
  decide

theorem rows_589864_2 :
    outside B589864 2 = {4,8,9,10,11,14,15,18,20,21,24} := by
  ext i
  revert i
  decide

theorem common_589864_2 :
    cols (outside B589864 2) = {2} := by
  rw [rows_589864_2]
  ext k
  revert k
  decide

theorem rows_589864_7 :
    outside B589864 7 = {4,7,9,10,11,12,17,18,20,22,24} := by
  ext i
  revert i
  decide

theorem common_589864_7 :
    cols (outside B589864 7) = {7} := by
  rw [rows_589864_7]
  ext k
  revert k
  decide

theorem rows_589864_12 :
    outside B589864 12 = {4,7,8,10,12,14,15,17,21,22,24} := by
  ext i
  revert i
  decide

theorem common_589864_12 :
    cols (outside B589864 12) = {12} := by
  rw [rows_589864_12]
  ext k
  revert k
  decide

theorem rows_589864_19 :
    outside B589864 19 = {2,8,9,11,12,14,15,17,20,22,24} := by
  ext i
  revert i
  decide

theorem common_589864_19 :
    cols (outside B589864 19) = {19} := by
  rw [rows_589864_19]
  ext k
  revert k
  decide

def B1200 : Finset (Fin 25) := {4,5,7,10}

theorem shared_1200 : cols A ∩ cols B1200 = {7,12,28} := by
  ext j
  revert j
  decide

theorem rows_1200_7 :
    outside B1200 7 = {3,9,11,12,16,17,18,19,20,22,24} := by
  ext i
  revert i
  decide

theorem common_1200_7 :
    cols (outside B1200 7) = {7} := by
  rw [rows_1200_7]
  ext k
  revert k
  decide

theorem rows_1200_12 :
    outside B1200 12 = {3,8,12,14,15,16,17,19,21,22,24} := by
  ext i
  revert i
  decide

theorem common_1200_12 :
    cols (outside B1200 12) = {12} := by
  rw [rows_1200_12]
  ext k
  revert k
  decide

theorem rows_1200_28 :
    outside B1200 28 = {2,3,8,9,11,12,14,20,21,22,24} := by
  ext i
  revert i
  decide

theorem common_1200_28 :
    cols (outside B1200 28) = {28} := by
  rw [rows_1200_28]
  ext k
  revert k
  decide

end SharedGeometrySecond
