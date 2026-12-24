import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace PullOutBlock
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
def B : U := {3,20}
def C (S : U) := univ.filter (fun k => ∀ i ∈ S, z i k)
def hit (S : U) (i : I) (k : J) : Prop := i ∈ S ∧ k ∈ C S

def residual (X : U) (i : I) (k : J) : Prop :=
  z i k ∧ ¬ hit A i k ∧ ¬ hit B i k ∧ ¬ hit X i k

theorem first_columns :
    C {3,14,17} = {0,1,5,6,12,14,15,16,17,19,22,24,26,29} := by
  ext j
  revert j
  decide

theorem second_columns :
    C {3,6,17} = {0,4,6,7,10,12,15,16,17,19,21,24,27,29} := by
  ext j
  revert j
  decide

/-- Only one occurrence is removed. Repeated entries are allowed. -/
theorem remove_one (X : U)
    (cert : ∀ V : List U, V.length = 11 →
      ¬ ∀ i k, residual X i k → ∃ S ∈ V, hit S i k)
    (R : List U) (len : R.length = 12) (mem : X ∈ R) :
    ¬ ∀ i k, z i k → ∃ S ∈ A :: B :: R, hit S i k := by
  intro cover
  obtain ⟨L, T, rfl⟩ := List.append_of_mem mem
  apply cert (L ++ T)
  · simp only [List.length_append, List.length_cons] at len ⊢
    omega
  intro i k h
  obtain ⟨hz,ha,hb,hx⟩ := h
  obtain ⟨S,hS,hitS⟩ := cover i k hz
  simp only [List.mem_cons, List.mem_append] at hS
  rcases hS with rfl | rfl | left | rfl | right
  · exact (ha hitS).elim
  · exact (hb hitS).elim
  · exact ⟨S,List.mem_append_left _ left,hitS⟩
  · exact (hx hitS).elim
  · exact ⟨S,List.mem_append_right _ right,hitS⟩

end PullOutBlock
