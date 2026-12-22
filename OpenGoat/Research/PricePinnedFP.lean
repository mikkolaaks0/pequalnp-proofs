import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace PinnedPrice
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

abbrev z (i : Fin 25) (j : Fin 30) : Prop := (rows.getD i.val 0).testBit j.val = false


abbrev I := Fin 25
abbrev J := Fin 30



def cols (s : Finset I) := univ.filter (fun j => ∀ i ∈ s, z i j)
def block (s : Finset I) := s ×ˢ cols s
def valid (s : Finset I) :=
  (5 : I) ∉ s ∧ s.Nonempty ∧ ∀ i, (∀ j ∈ cols s, z i j) → i ∈ s

/-- Avoiding row 5 forces a nonempty column side. Thus the closed
    rectangle enumeration does not lose either empty-side case. -/
theorem rectangular (s : Finset I) (h : valid s) :
    s.Nonempty ∧ (cols s).Nonempty ∧
    (∀ i ∈ s, ∀ j ∈ cols s, z i j) ∧
    (∀ i, (∀ j ∈ cols s, z i j) → i ∈ s) ∧
    (∀ j, (∀ i ∈ s, z i j) → j ∈ cols s) := by
  refine ⟨h.2.1, ?_, ?_, h.2.2, ?_⟩
  · by_contra empty
    exact h.1 (h.2.2 5 (fun j hj => False.elim (empty ⟨j,hj⟩)))
  · intro i hi j hj
    exact (mem_filter.mp hj).2 i hi
  · exact fun _ hj => mem_filter.mpr ⟨mem_univ _,hj⟩

theorem pins (s : Finset I) :
    ((0 : I) ∈ s ∧ (2,18) ∈ block s) ↔
      (0 : I) ∈ s ∧ (2 : I) ∈ s ∧ (18 : J) ∈ cols s := by
  simp [block]

theorem finite_prices (E : Finset (I × J)) (w : I × J → ℕ)
    (bound : ∀ i, w i ≤ 200000)
    (expensive : 10000000 < ∑ i ∈ E, w i)
    (cap : ∀ u, valid u → ∑ i ∈ block u, w i ≤ 1000000) :
    ∃ v : I × J → Fin 200001, 10000000 < ∑ i ∈ E, (v i).val ∧
      ∀ u, valid u → ∑ i ∈ block u, (v i).val ≤ 1000000 :=
  ⟨fun i => ⟨w i, Nat.lt_succ_of_le (bound i)⟩, expensive, cap⟩

/-- The witness has a direct consequence for covers by a list of ten,
including repeated choices. No degree assumptions enter this step. -/
theorem no_ten (E : Finset (I × J)) (v : I × J → Fin 200001)
    (value : 10000000 < ∑ x ∈ E, (v x).val)
    (cap : ∀ s, valid s → ∑ x ∈ block s, (v x).val ≤ 1000000)
    (u : Fin 10 → Finset I) (legal : ∀ t, valid (u t))
    (cover : ∀ x ∈ E, ∃ t, x ∈ block (u t)) : False := by
  let g (t : Fin 10) (x : I × J) := if x ∈ block (u t) then (v x).val else 0
  have t : (∑ x ∈ E, (v x).val) ≤ 10000000 := by
    calc
      _ ≤ ∑ x ∈ E, ∑ j, g j x := by
        refine sum_le_sum ?_
        intro x hx
        obtain ⟨i,hi⟩ := cover x hx
        have h := single_le_sum (f := fun j => g j x) (fun _ _ => Nat.zero_le _) (mem_univ i)
        simpa only [g,hi,ite_true] using h
      _ ≤ ∑ _j : Fin 10, 1000000 := by
        rw [sum_comm]
        refine sum_le_sum ?_
        intro j _
        apply le_trans _ (cap (u j) (legal j))
        unfold g
        rw [← sum_filter]
        exact sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)
      _ = _ := by simp
  exact Nat.not_lt_of_ge t value

end PinnedPrice
