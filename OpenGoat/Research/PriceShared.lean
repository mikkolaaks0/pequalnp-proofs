import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace RepeatedColumn
open Finset

abbrev I := Fin 25
abbrev J := Fin 30
abbrev R := Fin 12
abbrev Box := Finset I × Finset J

variable (Z : I → J → Prop)

def clear (t : Box) : Prop := ∀ i ∈ t.1, ∀ k ∈ t.2, Z i k
def hit (t : Box) (i : I) (k : J) : Prop := i ∈ t.1 ∧ k ∈ t.2
def outside (A B : Box) (j : J) (i : I) : Prop :=
  Z i j ∧ i ∉ A.1 ∧ i ∉ B.1
def common (A B : Box) (j k : J) : Prop :=
  ∀ i, outside Z A B j i → Z i k
def removed (A B : Box) (j : J) (i : I) (l : J) : Prop :=
  common Z A B j l ∧ ∀ k, common Z A B j k → Z i k

/-- Only one column other than j can be common to the outside rows.
The maximal block on the common columns absorbs every new cell of t,
even if t itself uses just j. -/
theorem absorb {A B t : Box} {j : J}
    (ja : j ∈ A.2) (jb : j ∈ B.2)
    (thin : ∀ l k, common Z A B j l → common Z A B j k →
      l ≠ j → k ≠ j → l = k)
    (jt : j ∈ t.2) (good : clear Z t)
    (forced : ∀ i, outside Z A B j i → i ∈ t.1)
    {i : I} {l : J} (na : ¬hit A i l) (nb : ¬hit B i l)
    (p : hit t i l) : removed Z A B j i l := by
  have hl : common Z A B j l := fun x hx => good x (forced x hx) l p.2
  refine ⟨hl, ?_⟩
  intro k hk
  by_cases same : l = j
  · subst l
    exact hk i ⟨good i p.1 j jt, fun ha => na ⟨ha, ja⟩, fun hb => nb ⟨hb, jb⟩⟩
  by_cases equal : k = j
  · subst k
    exact good i p.1 j jt
  rw [← thin l k hl hk same equal]
  exact good i p.1 l p.2

/-- If the residual has no eleven-block cover, every cover using A, B and
twelve more blocks must use the shared column in at least two more slots.
No assumption of distinct blocks is necessary. -/
theorem twice_more (A B : Box) (j : J) (rest : R → Box)
    (ja : j ∈ A.2) (jb : j ∈ B.2)
    (exists_row : ∃ i, outside Z A B j i)
    (thin : ∀ l k, common Z A B j l → common Z A B j k →
      l ≠ j → k ≠ j → l = k)
    (good : ∀ u, clear Z (rest u))
    (cover : ∀ i l, Z i l → ¬hit A i l → ¬hit B i l → ∃ u, hit (rest u) i l)
    (no_eleven : ∀ S : Finset R, S.card = 11 →
      ¬ (∀ i l, Z i l → ¬hit A i l → ¬hit B i l → ¬removed Z A B j i l →
        ∃ v ∈ S, hit (rest v) i l)) :
    ∃ u v, u ≠ v ∧ j ∈ (rest u).2 ∧ j ∈ (rest v).2 := by
  have required : ∀ i, outside Z A B j i → ∃ u, hit (rest u) i j :=
    fun i hi => cover i j hi.1 (fun h => hi.2.1 h.1) (fun h => hi.2.2 h.1)
  obtain ⟨i0,hi⟩ := exists_row
  obtain ⟨u,hu⟩ := required i0 hi
  by_contra few
  have forced : ∀ i, outside Z A B j i → i ∈ (rest u).1 := by
    intro i h
    obtain ⟨v,hv⟩ := required i h
    have e : u = v := Classical.byContradiction fun ne => few ⟨u,v,ne,hu.2,hv.2⟩
    rw [e]
    exact hv.1
  apply no_eleven (univ.erase u)
  · rw [card_erase_of_mem (mem_univ u)]
    decide
  intro i l z na nb h
  obtain ⟨v,hv⟩ := cover i l z na nb
  refine ⟨v, mem_erase.mpr ⟨?_, mem_univ v⟩, hv⟩
  intro e
  subst v
  exact h (absorb Z ja jb thin hu.2 (good u) forced na nb hv)

end RepeatedColumn
