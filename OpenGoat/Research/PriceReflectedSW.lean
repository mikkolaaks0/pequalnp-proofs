import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace Reflected
open Finset

abbrev R := Fin 25
abbrev C := Fin 30
abbrev S := Finset R
abbrev M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
abbrev z := fun (i : R) (j : C) => (M.getD i.val 0).testBit j.val = false
abbrev c := fun s : S => univ.filter fun j => ∀ i ∈ s, z i j
abbrev ok := fun s : S => s.Nonempty ∧ 18 ∉ s ∧ (univ.filter fun i => ∀ j ∈ c s, z i j) = s
abbrev B : List S := [{0,1,5,6,13,23},{3,13,18},{8,18,23}]
abbrev E := univ.filter fun x : R × C => z x.1 x.2 ∧ ∀ b ∈ B, ¬(x.1 ∈ b ∧ x.2 ∈ c b)
abbrev f := fun (v : R → C → ℕ) (s : S) => ∑ i ∈ s, ∑ j ∈ c s, v i j
def w := fun (i : R) (j : C) =>
  let reflect := fun n : ℕ => n = 1 ∨ n = 4
  let x := if reflect (i.val%5) then [1,0,4,3,2,21,20,24,23,22,16,15,19,18,17,11,10,14,13,12,6,5,9,8,7,25,26,27,28,29].getD j.val 0 else j.val
  let y := if reflect (i.val/5) then [0,1,2,3,4,21,22,23,24,20,17,18,19,15,16,13,14,10,11,12,9,5,6,7,8,26,25,29,28,27].getD x 0 else x
  let r := [0,0,1,2,1,0,0,1,2,1,3,3,4,5,4,6,6,7,8,7,3,3,4,5,4].getD i.val 0
  let T : List (List ℕ) :=
    [[0,6,0,0,0,0,7,0,0,6,0,14,0,12,8,0,7,7,13,0,0,3,5,0,0,0,10,12,0,12],
    [7,6,0,0,7,5,4,0,6,6,7,5,0,5,5,4,8,0,4,4,6,6,0,7,8,0,7,3,4,5],
    [0,0,0,0,0,12,5,0,0,0,0,0,11,0,5,0,0,5,0,11,5,12,0,0,0,0,0,5,14,0],
    [0,7,10,0,8,0,7,8,0,5,5,0,8,3,9,6,6,7,6,0,7,1,0,8,9,4,3,0,5,5],
    [8,7,0,0,10,0,3,9,9,7,5,7,4,0,4,8,0,2,5,6,4,5,7,10,0,6,5,0,5,5],
    [0,0,0,0,0,14,0,0,0,0,0,0,0,13,0,0,0,0,13,0,0,14,0,0,0,10,0,0,0,0],
    [0,10,5,2,10,3,6,0,3,7,8,3,4,4,0,4,0,8,3,4,7,3,6,0,3,7,7,5,0,5],
    [6,8,0,0,11,1,6,8,8,0,6,0,7,4,6,4,6,6,0,7,0,1,6,8,8,3,3,6,0,6],
    []]
  (T.getD r []).getD y 0
private def amounts : List ℕ :=
  [122,122,129,85,129,122,122,129,85,129,137,137,141,64,141,127,127,135,0,135,137,137,141,64,141]

private abbrev avoids (b : S) (i : R) (j : C) := i ∈ b → ¬(∀ p ∈ b, z p j)

set_option maxHeartbeats 720000 in
private theorem separate : ∀ i j, w i j ≠ 0 → z i j ∧
    avoids {0,1,5,6,13,23} i j ∧ avoids {3,13,18} i j ∧ avoids {8,18,23} i j := by
  decide

private theorem support : ∀ i j, w i j ≠ 0 →
    z i j ∧ ∀ b ∈ B, i ∈ b → ¬(∀ p ∈ b, z p j) := by
  intro i j h
  obtain ⟨hit,ha,hb,hc⟩ := separate i j h
  refine ⟨hit, ?_⟩
  intro b mem
  simp only [B,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

set_option maxHeartbeats 480000 in
theorem byRow : ∀ i : R, (∑ j : C, w i j) = amounts.getD i.val 0 := by
  decide

theorem total : (∑ x ∈ E, w x.1 x.2) = 2938 := by
  have zero : ∀ x ∈ (univ : Finset (R × C)), x ∉ E → w x.1 x.2 = 0 := by
    intro x _ no
    by_contra nz
    obtain ⟨hit,avoid⟩ := support x.1 x.2 nz
    exact no (mem_filter.mpr ⟨mem_univ _,hit,fun b hb h =>
      avoid b hb h.1 (mem_filter.mp h.2).2⟩)
  rw [sum_subset (subset_univ E) zero, ← univ_product_univ, sum_product]
  change (∑ i : R, ∑ j : C, w i j) = 2938
  simp_rw [byRow]
  decide

theorem positiveCols (s : S) (h : ok s) : (c s).Nonempty := by
  by_contra hn
  apply h.2.1
  rw [← h.2.2]
  exact mem_filter.mpr ⟨mem_univ _, fun j hj => False.elim (hn ⟨j,hj⟩)⟩

theorem priceOfCover (u : Fin 11 → S)
    (cover : ∀ x ∈ E, ∃ t, x.1 ∈ u t ∧ x.2 ∈ c (u t))
    (v : R → C → ℕ) :
    (∑ x ∈ E, v x.1 x.2) ≤ ∑ t, f v (u t) := by
  let g (t : Fin 11) (x : R × C) := if x ∈ u t ×ˢ c (u t) then v x.1 x.2 else 0
  calc
    _ ≤ ∑ x ∈ E, ∑ t, g t x := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨i,hi⟩ := cover x hx
      have z := single_le_sum (f := fun t => g t x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hi' : x ∈ u i ×ˢ c (u i) := mem_product.mpr hi
      simpa only [g,hi',ite_true] using z
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro t _
      unfold g f
      rw [← sum_filter, ← sum_product (u t) (c (u t)) (fun x => v x.1 x.2)]
      exact sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)

/-- The only numerical premise still needed is a witness for each
heavy first rectangle. No height or other row pins are used. -/
theorem exclusion
    (prices : ∀ s, ok s → 268 ≤ f w s →
      ∃ (v : R → C → ℕ) (k : ℕ),
      f v s + 10*k < ∑ x ∈ E, v x.1 x.2 ∧ ∀ t, ok t → f v t ≤ k)
    (u : Fin 11 → S) (valid : ∀ t, ok (u t))
    (cover : ∀ x ∈ E, ∃ t, x.1 ∈ u t ∧ x.2 ∈ c (u t)) : False := by
  have large : ∃ t, 268 ≤ f w (u t) := by
    by_contra no
    have low : (∑ t, f w (u t)) ≤ ∑ _t : Fin 11, 267 := by
      refine sum_le_sum ?_
      intro t _
      have h : ¬268 ≤ f w (u t) := fun h => no ⟨t,h⟩
      omega
    have hi := priceOfCover u cover w
    rw [total] at hi
    simp at low
    omega
  obtain ⟨t,ht⟩ := large
  obtain ⟨v,k,cost,cap⟩ := prices (u t) (valid t) ht
  have lo : (∑ j ∈ univ.erase t, f v (u j)) ≤ 10*k := by
    calc
      _ ≤ ∑ _j ∈ univ.erase t, k := sum_le_sum (fun j _ => cap (u j) (valid j))
      _ = _ := by simp
  have hi := priceOfCover u cover v
  rw [← add_sum_erase _ _ (mem_univ t)] at hi
  omega

end Reflected
