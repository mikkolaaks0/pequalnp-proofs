import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace RowThreeDomain
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false


abbrev I := Fin 25
abbrev J := Fin 30
abbrev U := Finset I

def D : Finset J := {0,6,12,24,29}
def C (X : U) : Finset J := univ.filter (fun j => ∀ i ∈ X, z i j)
def allowed (T : Finset J) : U := univ.filter (fun i => ∀ j ∈ T, z i j)

theorem all_five : allowed D = {3,6,14,17} := by
  ext i
  revert i
  decide

theorem omit_0 : allowed (D.erase 0) = {0,3,5,6,10,14,15,17} := by
  ext i
  revert i
  decide

theorem omit_6 : allowed (D.erase 6) = {1,3,6,7,13,14,17,19} := by
  ext i
  revert i
  decide

theorem omit_12 : allowed (D.erase 12) = {2,3,6,9,11,14,17,18} := by
  ext i
  revert i
  decide

theorem omit_24 : allowed (D.erase 24) = {3,4,6,8,12,14,16,17} := by
  ext i
  revert i
  decide

theorem omit_29 : allowed (D.erase 29) = {3,6,14,17,21,22,23,24} := by
  ext i
  revert i
  decide

/-- Enumerate subsets after removing the mandatory point. The subsets
    contained in the common core would leave all five columns clear. -/
def choices (j : J) : Finset U :=
  ((allowed (D.erase j)).erase 3).powerset \ ((allowed D).erase 3).powerset

theorem reduction (X : U) (inX : 3 ∈ X) (h : (C X ∩ D).card = 4) :
    ∃ j ∈ D, ∃ Y ∈ choices j, X = insert 3 Y := by
  have hcard : (D \ (C X ∩ D)).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_right, h]
    decide
  obtain ⟨j,hj⟩ := card_eq_one.mp hcard
  have jm : j ∈ D \ (C X ∩ D) := by rw [hj]; simp
  obtain ⟨jD, jmiss⟩ := mem_sdiff.mp jm
  refine ⟨j, jD, X.erase 3, ?_, (insert_erase inX).symm⟩
  apply mem_sdiff.mpr
  constructor
  · apply mem_powerset.mpr
    intro i hi
    obtain ⟨ne, mem⟩ := mem_erase.mp hi
    refine mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro k hk
    obtain ⟨different, kD⟩ := mem_erase.mp hk
    have ck : k ∈ C X := by
      by_contra absent
      have problem : k ∈ D \ (C X ∩ D) :=
        mem_sdiff.mpr ⟨kD, fun kv => absent (mem_inter.mp kv).1⟩
      rw [hj] at problem
      exact different (mem_singleton.mp problem)
    exact (mem_filter.mp ck).2 i mem
  · intro sub
    apply jmiss
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,jD⟩
    intro i hi
    have hit : i ∈ allowed D := by
      by_cases eq : i = 3
      · rw [eq, all_five]; simp
      · exact (mem_erase.mp ((mem_powerset.mp sub) (mem_erase.mpr ⟨eq,hi⟩))).2
    exact (mem_filter.mp hit).2 j jD

theorem each_count (j : J) (hj : j ∈ D) : (choices j).card = 120 := by
  have small : ((allowed D).erase 3).powerset ⊆ ((allowed (D.erase j)).erase 3).powerset := by
    intro t ht
    apply mem_powerset.mpr
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp (mem_powerset.mp ht hi)
    exact mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _,fun k hk =>
      (mem_filter.mp mem).2 k (mem_erase.mp hk).2⟩⟩
  unfold choices
  rw [card_sdiff_of_subset small, card_powerset, card_powerset, all_five]
  simp only [D,mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · rw [omit_0]; decide
  · rw [omit_6]; decide
  · rw [omit_12]; decide
  · rw [omit_24]; decide
  · rw [omit_29]; decide

end RowThreeDomain
