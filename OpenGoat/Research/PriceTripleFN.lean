import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace MarkedPosition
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
def B : Finset I := {3,5,10,19}
def X : Finset I := {5,9,15,16,21}
def cols (s : Finset I) := univ.filter (fun j => ∀ i ∈ s, z i j)

theorem colA : cols A = {2,4,7,8,12,19,23,24,28} := by
  ext j
  revert j
  decide

theorem colB : cols B = {1,2,5,7,10,12,14,16,20,24,29} := by
  ext j
  revert j
  decide

theorem colX : cols X = {2,3,5,6,11,15,18,22,25,27} := by
  ext j
  revert j
  decide

/-- The third fixed row set, together with the two relevant
    closure implications, determines the whole third rectangle. -/
theorem forced (r : Finset I × Finset J)
    (hr : r.1 = X) (clear : ∀ i ∈ r.1, ∀ j ∈ r.2, z i j)
    (closed : ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2) :
    r.2 = {2,3,5,6,11,15,18,22,25,27} := by
  rw [← colX, ← hr]
  ext j
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, fun i hi => clear i hi j h⟩,
    fun h => closed j (mem_filter.mp h).2⟩

/-- Subtract supplies for the two named openings and any specified position.
    The same argument applies to cells, rows and columns. -/
theorem residual {D T : Type} (a b : T) (r : Fin 12 → T) (k : Fin 12)
    (supply : T → D → ℕ) (need : D → ℕ)
    (cover : ∀ i, need i ≤ supply a i + supply b i + ∑ j, supply (r j) i) :
    let u := (univ : Finset (Fin 12)).erase k
    u.card = 11 ∧ ∀ i,
      need i - (supply a i + supply b i + supply (r k) i) ≤ ∑ j ∈ u, supply (r j) i := by
  refine ⟨by simp, ?_⟩
  intro i
  have h := cover i
  rw [← add_sum_erase _ _ (mem_univ k)] at h
  omega

end MarkedPosition
