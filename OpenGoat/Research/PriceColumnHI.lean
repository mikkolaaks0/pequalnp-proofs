import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

import Mathlib.Data.List.OfFn

namespace ThreeOpenings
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

def A : U := {0,1,5,6,13,23}
def B : U := {5,13,17,19}
def T : U := {2,5}
def C (S : U) := univ.filter (fun k => ∀ i ∈ S, z i k)
abbrev Rect := U × Finset J

def box (S : U) : Rect := (S,C S)
def hit (r : Rect) (i : I) (j : J) := i ∈ r.1 ∧ j ∈ r.2

theorem first : C A = {2,4,7,8,12,19,23,24,28} := by
  ext j
  revert j
  decide

theorem third : C T = {1,3,4,5,6,8,10,11,14,15,16,18,19,20,23,24,27,28,29} := by
  ext j
  revert j
  decide

/-- Only the three fixed blocks and the original cover are needed. -/
theorem restrict_cover (R : Fin 12 → U) (pin : R 0 = T)
    (cover : ∀ i j, z i j →
        ∃ r ∈ box A :: box B :: List.ofFn (fun k => box (R k)), hit r i j) :
    ∃ V : Fin 11 → U, ∀ i j, z i j → ¬ hit (box A) i j →
      ¬ hit (box B) i j → ¬ hit (box T) i j → ∃ k, hit (box (V k)) i j := by
  refine ⟨fun k => R k.succ, ?_⟩
  intro i j hz ha hb ht
  obtain ⟨r, hr, yes⟩ := cover i j hz
  rw [List.ofFn_succ] at hr
  simp only [List.mem_cons, List.mem_ofFn] at hr
  rcases hr with rfl | rfl | rfl | ⟨k,hk⟩
  · exact (ha yes).elim
  · exact (hb yes).elim
  · rw [pin] at yes
    exact (ht yes).elim
  · exact ⟨k, hk.symm ▸ yes⟩

end ThreeOpenings
