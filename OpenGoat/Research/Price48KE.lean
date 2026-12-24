import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace CellGain
open Finset
abbrev I := Fin 25
abbrev J := Fin 30
abbrev X := I × J
abbrev S := Finset I

def choices : Finset S :=
  powersetCard 2 ({2,4,10,11,15,22,24} : S)

theorem count : choices.card = 21 := by
  unfold choices
  rw [card_powersetCard]
  decide

theorem domain (s : S) (one : 1 ∈ s)
    (sub : s ⊆ {1,2,4,10,11,15,22,24}) (sz : s.card = 3) :
    ∃ t ∈ choices, s = insert 1 t := by
  refine ⟨s.erase 1, mem_powersetCard.mpr ⟨?_, ?_⟩, (insert_erase one).symm⟩
  · intro i hi
    obtain ⟨ne, mem⟩ := mem_erase.mp hi
    simpa only [mem_insert, ne, false_or] using sub mem
  · rw [card_erase_of_mem one, sz]

variable (c : S → Finset J)

def block (r : S) := (r.erase 1) ×ˢ c r

theorem sizes (D : Finset X) (s t : S) (hD : D.card = 501)
    (one : 1 ∈ s) (sz : s.card = 3) (off : 1 ∉ t) (inside : block c s ⊆ D)
    (gain : ((D \ block c s) ∩ block c t).card = 48) :
    ((D \ block c s) \ block c t).card + 2 * (c s).card + 48 = 501 ∧
    (block c t \ (D \ block c s)).card + 48 = t.card * (c t).card := by
  have a : (block c s).card = 2 * (c s).card := by
    unfold block
    rw [card_product,card_erase_of_mem one,sz]
  have b : (block c t).card = t.card * (c t).card := by
    unfold block
    rw [erase_eq_of_notMem off,card_product]
  have k := card_sdiff_add_card_inter (D \ block c s) (block c t)
  rw [gain,card_sdiff_of_subset inside] at k
  have les := card_le_card inside
  constructor
  · omega
  · have l := card_sdiff_add_card_inter (block c t) (D \ block c s)
    rw [inter_comm, gain, b] at l
    exact l

/-- The selected height-width pairs determine the outside size entirely. -/
theorem outside (d : Finset X) (t : S) (off : 1 ∉ t)
    (gain : (d ∩ block c t).card = 48) :
    (t.card = 4 → (c t).card = 12 → block c t ⊆ d) ∧
    (t.card = 5 → (c t).card = 10 → (block c t \ d).card = 2) ∧
    (t.card = 6 → (c t).card = 8 → block c t ⊆ d) ∧
    (t.card = 6 → (c t).card = 9 → (block c t \ d).card = 6) := by
  have k := card_sdiff_add_card_inter (block c t) d
  have b : (block c t).card = t.card * (c t).card := by
    unfold block
    rw [erase_eq_of_notMem off,card_product]
  rw [inter_comm,gain,b] at k
  have contain : (block c t \ d).card = 0 → block c t ⊆ d :=
    fun h => sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
  refine ⟨?_,?_,?_,?_⟩ <;> intro i j <;> rw [i,j] at k
  · exact contain (by omega)
  · omega
  · exact contain (by omega)
  · omega

/-- One cell price per pair excludes every ten-block cover, even with repetitions. -/
theorem gap (e : Finset X) (p : X → ℕ) (ok : S → Prop)
    (val : 10000000 < ∑ x ∈ e, p x)
    (limit : ∀ w, ok w → (∑ x ∈ e ∩ block c w, p x) ≤ 1000000) :
    (∀ w, ok w → 10 * (∑ x ∈ e ∩ block c w, p x) < ∑ x ∈ e, p x) ∧
    ∀ r : Fin 10 → S, (∀ i, ok (r i)) → ∃ x ∈ e, ∀ i, x ∉ block c (r i) := by
  refine ⟨fun w hw => lt_of_le_of_lt (Nat.mul_le_mul_left 10 (limit w hw)) val, ?_⟩
  intro r good
  by_contra no
  have h : (∑ x ∈ e, p x) ≤ ∑ i, ∑ x ∈ e, if x ∈ block c (r i) then p x else 0 := by
    rw [sum_comm]
    refine sum_le_sum (fun x hx => ?_)
    have yes : ∃ i, x ∈ block c (r i) := by
      by_contra bad
      exact no ⟨x,hx,fun i hi => bad ⟨i,hi⟩⟩
    obtain ⟨i,hi⟩ := yes
    have le := single_le_sum (f := fun k => if x ∈ block c (r k) then p x else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa [hi] using le
  have each : ∀ i ∈ (univ : Finset (Fin 10)),
      (∑ x ∈ e, if x ∈ block c (r i) then p x else 0) ≤ 1000000 := by
    intro i _
    rw [← sum_filter]
    have eq : e.filter (fun x => x ∈ block c (r i)) = e ∩ block c (r i) := by
      ext x
      simp
    rw [eq]
    exact limit _ (good i)
  have last := le_trans h (sum_le_sum each)
  simp at last
  omega

end CellGain
