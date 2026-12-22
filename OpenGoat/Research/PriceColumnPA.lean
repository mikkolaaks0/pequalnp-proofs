import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace ThreeFixed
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
def B : U := {2,7,22}
def X : U := {2,12,17}
def C (S : U) := univ.filter (fun k => ∀ i ∈ S, z i k)
def hit (S : U) (i : I) (k : J) : Prop := i ∈ S ∧ k ∈ C S

theorem colA : C A = {2,4,7,8,12,19,23,24,28} := by
  ext j
  revert j
  decide

theorem colB : C B = {0,1,3,4,5,9,11,13,16,18,20,24,27,28} := by
  ext j
  revert j
  decide

theorem colX : C X = {0,1,3,4,6,8,10,14,15,19,21,23,26,29} := by
  ext j
  revert j
  decide

theorem closedX : univ.filter (fun i => ∀ k ∈ C X, z i k) = X := by
  rw [colX]
  ext i
  revert i
  decide

def miss (V : List U) (i : I) (j : J) : Prop :=
  z i j ∧ ∀ r ∈ A :: B :: X :: V, ¬hit r i j

def obstruction : Prop :=
  ∀ V : List U, V.length ≤ 11 → ∃ i j, miss V i j

theorem seven_more (h : obstruction) (r s t u v w y : U) (R : List U)
    (len : R.length ≤ 4) :
    ∃ i j, miss (r :: s :: t :: u :: v :: w :: y :: R) i j :=
  h _ (by simp; omega)

/-- If all leftover cells were mutually compatible, their rows
would give a single extra block, contrary to the obstruction. -/
theorem incompatible (h : obstruction) (V : List U) (len : V.length ≤ 10) :
    ∃ i j k l, miss V i j ∧ miss V k l ∧ ¬z i l := by
  classical
  by_contra no
  let S : U := univ.filter (fun k => ∃ l, miss V k l)
  obtain ⟨i,j,hc,missAll⟩ := h (S :: V) (by simp; omega)
  have old : miss V i j := by
    refine ⟨hc,?_⟩
    intro r hr
    apply missAll
    simp only [List.mem_cons] at hr ⊢
    rcases hr with a | b | x | v
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr (.inl x))
    · exact .inr (.inr (.inr (.inr v)))
  apply missAll S (by simp)
  refine ⟨mem_filter.mpr ⟨mem_univ _,j,old⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro k hk
  obtain ⟨l,other⟩ := (mem_filter.mp hk).2
  by_contra nz
  exact no ⟨k,l,i,j,other,old,nz⟩

end ThreeFixed
