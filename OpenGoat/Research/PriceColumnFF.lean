import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace ThreeLists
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
def B : U := {3,5,10,19}
def X : U := univ.filter (fun i => z i 7 ∧ z i 22)
def C (S : U) := univ.filter (fun k => ∀ i ∈ S, z i k)
def hit (S : U) (i : I) (k : J) : Prop := i ∈ S ∧ k ∈ C S

set_option maxHeartbeats 800000 in
theorem third : C X = {7,22} := by
  ext j
  revert j
  decide

def residual (i : I) (k : J) : Prop :=
  z i k ∧ ¬ hit A i k ∧ ¬ hit B i k ∧ ¬ hit X i k

/-- Only the coverage clause of fit and the total length survive. -/
theorem exclude_three_lists
    (cert : ∀ V : List U, V.length = 11 →
      ¬ ∀ i k, residual i k → ∃ S ∈ V, hit S i k)
    (Q R T : List U) (t : T.length = 2)
    (len : Q.length + R.length = 9 ∨
      (Q.length = 2 ∧ R.length = 7) ∨ (Q.length = 3 ∧ R.length = 6)) :
    ¬ ∀ i k, z i k → ∃ S ∈ A :: B :: X :: (T ++ R ++ Q), hit S i k := by
  intro cover
  have eleven : (T ++ R ++ Q).length = 11 := by
    rw [List.length_append, List.length_append]
    omega
  apply cert _ eleven
  intro i k h
  obtain ⟨hz,ha,hb,hx⟩ := h
  obtain ⟨S,hS,hitS⟩ := cover i k hz
  simp only [List.mem_cons] at hS
  rcases hS with rfl | rfl | rfl | ht
  · exact (ha hitS).elim
  · exact (hb hitS).elim
  · exact (hx hitS).elim
  · exact ⟨S,ht,hitS⟩

end ThreeLists
