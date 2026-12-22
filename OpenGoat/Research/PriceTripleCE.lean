import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace MarkedFour
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false


abbrev I := Fin 25
abbrev J := Fin 30


def hit (i : I) (j : J) : ℕ := if z i j then 0 else 1
def n (s : Finset I) (j : J) : ℕ := ∑ i ∈ s, hit i j

set_option maxHeartbeats 1500000 in
theorem degree : ∀ i, ∑ j, hit i j = 6 := by decide

set_option maxHeartbeats 4800000 in
theorem pair_count : ∀ i k, (∑ j, hit i j * hit k j) = if i = k then 6 else 1 := by
  decide

theorem moments (s : Finset I) (hs : s.card = 4) :
    (∑ j, n s j) = 24 ∧ (∑ j, n s j * n s j) = 36 := by
  constructor
  · unfold n
    rw [sum_comm]
    simp [degree, hs]
  · have row : ∀ i ∈ s, (∑ t ∈ s, ∑ j, hit i j * hit t j) = 9 := by
      intro i hi
      simp_rw [pair_count]
      rw [← add_sum_erase _ _ hi]
      have he : (s.erase i).card = 3 := by rw [card_erase_of_mem hi, hs]
      have ho : (∑ t ∈ s.erase i, if i = t then 6 else 1) = 3 := by
        calc
          _ = ∑ _t ∈ s.erase i, (1 : ℕ) := by
            refine sum_congr rfl ?_
            intro t ht
            simp [(mem_erase.mp ht).1.symm]
          _ = 3 := by simp [he]
      rw [ho]
      simp
    calc
      _ = ∑ j, ∑ i ∈ s, ∑ k ∈ s, hit i j * hit k j := by
        simp_rw [n, sum_mul, mul_sum]
      _ = ∑ i ∈ s, ∑ k ∈ s, ∑ j, hit i j * hit k j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ _i ∈ s, (9 : ℕ) := sum_congr rfl row
      _ = 36 := by simp [hs]

/-- A closed block with four rows and nine columns has four
    collinear points. A smaller multiplicity on every line
    would force the second moment to be at most 33. -/
theorem collinear (s : Finset I) (t : Finset J)
    (hs : s.card = 4) (ht : t.card = 9)
    (maximal : ∀ j, (∀ i ∈ s, z i j) → j ∈ t) :
    ∃ j, ∀ i ∈ s, ¬ z i j := by
  by_contra impossible
  have small : ∀ j, n s j ≤ 3 := by
    intro j
    have hex : ∃ i ∈ s, z i j := by
      by_contra no
      exact impossible ⟨j, fun i hi e => no ⟨i,hi,e⟩⟩
    obtain ⟨i, hi, h⟩ := hex
    unfold n
    rw [← add_sum_erase _ _ hi]
    have b : (∑ k ∈ s.erase i, hit k j) ≤ ∑ _k ∈ s.erase i, (1 : ℕ) := by
      refine sum_le_sum ?_
      intro k _
      unfold hit
      split <;> decide
    have ez : hit i j = 0 := by unfold hit; split <;> rfl
    rw [ez, zero_add]
    simpa [card_erase_of_mem hi, hs] using b
  have point : ∀ j, n s j * n s j + 3 ≤ 4 * n s j + (if j ∈ t then 3 else 0) := by
    intro j
    have le := small j
    have base : n s j = 0 → j ∈ t := by
      intro empty
      apply maximal
      intro i hi
      have h := single_le_sum (f := fun k => hit k j) (fun _ _ => Nat.zero_le _) hi
      change hit i j ≤ n s j at h
      by_contra bad
      simp [hit, bad, empty] at h
    rcases (show n s j = 0 ∨ n s j = 1 ∨ n s j = 2 ∨ n s j = 3 by omega) with z0|z1|z2|z3
    · simp [base z0,z0]
    · rw [z1]
      omega
    · rw [z2]
      omega
    · rw [z3]
      omega
  have big := sum_le_sum (s := (univ : Finset J)) (fun j _ => point j)
  obtain ⟨total,squares⟩ := moments s hs
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, total, squares] at big
  have marked : (∑ j : J, if j ∈ t then 3 else 0 : ℕ) = 27 := by
    rw [← sum_filter]
    simp [ht]
  rw [marked] at big
  simp [J] at big

def points (j : J) : Finset I := univ.filter (fun i => ¬ z i j)
def allowed : List (Finset I) :=
  [{0,1,2,4},
   {2,5,13,16},
   {2,5,13,24},
   {2,5,16,24},
   {2,7,12,22},
   {2,8,15,21},
   {2,9,11,18},
   {2,10,19,23},
   {2,13,16,24}]

theorem line_size : ∀ j, (points j).card = 5 := by decide

/- Only line and omitted point are enumerated, after the moment argument. -/
set_option maxHeartbeats 2400000 in
theorem missing_one : ∀ j k, (2 : I) ∈ (points j).erase k →
    k ∈ points j → (∀ i ∈ (points j).erase k, z i 18) →
    (points j).erase k ∈ allowed := by decide

theorem classify (s : Finset I) (t : Finset J)
    (hs : s.card = 4) (ht : t.card = 9)
    (clear : ∀ i ∈ s, ∀ j ∈ t, z i j)
    (maximal : ∀ j, (∀ i ∈ s, z i j) → j ∈ t)
    (row : (2 : I) ∈ s) (col : (18 : J) ∈ t) :
    s ∈ allowed := by
  obtain ⟨j,hj⟩ := collinear s t hs ht maximal
  have inside : s ⊆ points j := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hj i hi⟩
  have hex : ∃ k ∈ points j, k ∉ s := by
    by_contra no
    have sub : points j ⊆ s := fun i hi => by
      by_contra ni
      exact no ⟨i,hi,ni⟩
    have := card_le_card sub
    rw [line_size,hs] at this
    omega
  obtain ⟨k,hk,out⟩ := hex
  have h : s = (points j).erase k := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      have ne : i ≠ k := fun e => out (e ▸ hi)
      exact mem_erase.mpr ⟨ne,inside hi⟩
    · rw [card_erase_of_mem hk,line_size,hs]
  have no18 : ∀ i ∈ s, z i 18 := fun i hi => clear i hi _ col
  rw [h] at row no18 ⊢
  exact missing_one j k row hk no18

def columns (s : Finset I) : Finset J := univ.filter (fun j => ∀ i ∈ s, z i j)

theorem column_list : allowed.map columns =
  [{3,8,13,18,23,26,27,28,29},
   {4,5,11,15,16,18,19,23,29},
   {1,8,10,15,16,18,19,24,28},
   {3,6,14,15,16,18,19,20,27},
   {0,1,3,4,9,11,18,20,28},
   {4,5,6,8,9,10,18,21,27},
   {0,6,10,11,13,14,18,24,29},
   {1,5,14,18,20,21,23,24,26},
   {0,9,13,15,16,18,19,21,26}] := by decide

theorem unique_rows : allowed.Nodup ∧ allowed.length = 9 := by decide


def compatible (t : Finset J) : Finset I := univ.filter (fun i => ∀ j ∈ t, z i j)

theorem sizes_and_marks :
    allowed.map (fun s => (s.card, decide ((2 : I) ∈ s))) = List.replicate 9 (4,true) ∧
    (allowed.map columns).map (fun t => (t.card, decide ((18 : J) ∈ t))) =
      List.replicate 9 (9,true) := by
  rw [column_list]
  decide

theorem converse : (allowed.map columns).map compatible = allowed := by
  rw [column_list]
  decide

end MarkedFour
