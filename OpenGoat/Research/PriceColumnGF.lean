import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

namespace Second557096
open Finset

private theorem prefix_lt (n : ℕ) : (∑ i ∈ range n, 2^i : ℕ) < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.pow_succ]
    omega

private theorem winner (s t : Finset ℕ) (n : ℕ)
    (hs : n ∈ s) (ht : t ⊆ range n) :
    (∑ i ∈ t, 2^i : ℕ) < ∑ i ∈ s, 2^i := by
  exact lt_of_le_of_lt (sum_le_sum_of_subset ht)
    (lt_of_lt_of_le (prefix_lt n)
      (single_le_sum (f := fun i => (2 : ℕ)^i) (fun _ _ => Nat.zero_le _) hs))

theorem unique (s t : Finset ℕ)
    (h : (∑ i ∈ s, 2^i : ℕ) = ∑ i ∈ t, 2^i) : s = t := by
  have bal : (∑ i ∈ s \ t, 2^i : ℕ) = ∑ i ∈ t \ s, 2^i := by
    have a := sum_sdiff (f := fun i : ℕ => (2 : ℕ)^i) (inter_subset_left : s ∩ t ⊆ s)
    have b := sum_sdiff (f := fun i : ℕ => (2 : ℕ)^i) (inter_subset_right : s ∩ t ⊆ t)
    have e : s \ (s ∩ t) = s \ t := by ext; simp
    have f : t \ (s ∩ t) = t \ s := by ext; simp
    rw [e] at a
    rw [f] at b
    omega
  by_contra ne
  let d := (s \ t) ∪ (t \ s)
  have dn : d.Nonempty := by
    by_contra emp
    apply ne
    ext x
    constructor
    · exact fun hx => Classical.byContradiction fun ht => emp ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨hx,ht⟩)⟩
    · exact fun hx => Classical.byContradiction fun hs => emp ⟨x, mem_union_right _ (mem_sdiff.mpr ⟨hx,hs⟩)⟩
  let n := d.max' dn
  have top : ∀ i ∈ d, i ≤ n := fun i hi => le_max' _ _ hi
  have hd : n ∈ d := max'_mem _ _
  rcases mem_union.mp hd with hl | hr
  · have sub : t \ s ⊆ range n := by
      intro i hi
      apply mem_range.mpr
      refine lt_of_le_of_ne (top i (mem_union_right _ hi)) ?_
      intro eq
      subst i
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hl).1
    exact (winner _ _ _ hl sub).ne bal.symm
  · have sub : s \ t ⊆ range n := by
      intro i hi
      apply mem_range.mpr
      refine lt_of_le_of_ne (top i (mem_union_left _ hi)) ?_
      intro eq
      subst i
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hr).1
    exact (winner _ _ _ hr sub).ne bal

theorem finite_unique {k : ℕ} (s t : Finset (Fin k))
    (h : (∑ i ∈ s, 2^i.val : ℕ) = ∑ i ∈ t, 2^i.val) : s = t := by
  have eq : s.image Fin.val = t.image Fin.val := by
    apply unique
    rw [sum_image (fun _ _ _ _ h => Fin.ext h), sum_image (fun _ _ _ _ h => Fin.ext h)]
    exact h
  exact image_injective Fin.val_injective eq

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false


def A : Finset (Fin 25) := {0,1,5,6,13,23}
def B : Finset (Fin 25) := {3,5,15,19}
def cols (s : Finset (Fin 25)) :=
  univ.filter (fun j => ∀ i ∈ s, z i j)

theorem second (s : Finset (Fin 25))
    (h : (∑ i ∈ s, 2^i.val : ℕ) = 557096) : s = B := by
  apply finite_unique
  rw [h]
  decide

set_option maxHeartbeats 800000 in
theorem alternatives : ∀ j : Fin 30,
    (j ∈ cols A ∧ j ∈ cols B) ↔ (j = 2 ∨ j = 12 ∨ j = 19 ∨ j = 24) := by
  decide

end Second557096
