import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- OpenGoat eb0b34185c1f. Isolate the enumeration and the logical
   implication of the scalar price test from the numerical checks. -/
namespace Gain48U
open Finset

def choices : Finset (Finset (Fin 25)) :=
  powersetCard 4 ({4,10,11,15,22,24} : Finset (Fin 25))

theorem count : choices.card = 15 := by
  unfold choices
  rw [card_powersetCard]
  decide

theorem domain (s : Finset (Fin 25)) (one : 1 ∈ s)
    (sub : s ⊆ {1,2,4,10,11,15,22,24}) (sz : s.card = 5)
    (two : 2 ∉ s) : ∃ t ∈ choices, s = insert 1 t := by
  refine ⟨s.erase 1, mem_powersetCard.mpr ⟨?_, ?_⟩, (insert_erase one).symm⟩
  · intro i hi
    obtain ⟨ne, mem⟩ := mem_erase.mp hi
    have ne' : i ≠ 2 := fun eq => two (eq ▸ mem)
    simpa only [mem_insert, ne, ne', false_or] using sub mem
  · rw [card_erase_of_mem one, sz]

variable {I J X W : Type} [Fintype I] [Fintype J] [DecidableEq X]

theorem one_vector (e : Finset X) (U : W → Finset X)
    (R : W → Finset I) (C : W → Finset J)
    (a : I → ℕ) (b : J → ℕ) (eligible : W → Prop)
    (p : X → ℕ) (f : I → ℕ) (g : J → ℕ)
    (demand : 10000000 < (∑ x ∈ e, p x) +
      (∑ i, a i * f i) + (∑ j, b j * g j))
    (cap : ∀ w, eligible w → (∑ x ∈ e ∩ U w, p x) +
      (∑ i ∈ R w, f i) + (∑ j ∈ C w, g j) ≤ 1000000) :
    ∃ (l : ℕ) (P : Bool → X → ℕ) (F : Bool → I → ℕ)
      (G : Bool → J → ℕ) (Z : Bool → ℕ),
      let H := fun o : Bool => (∑ x ∈ e, P o x) +
        (∑ i, a i * F o i) + (∑ j, b j * G o j) + (if o then l else 11-l) * Z o
      let L := fun (o : Bool) (w : W) => (∑ x ∈ e ∩ U w, P o x) +
        (∑ i ∈ R w, F o i) + (∑ j ∈ C w, G o j)
      ∀ w, eligible w → (∀ o, 10 * L o w < H o) ∧ ∃ o, 10 * (L o w + Z o) < H o := by
  refine ⟨1, fun _ => p, fun _ => f, fun _ => g, fun _ => 0, ?_⟩
  intro H L w hw
  have good := lt_of_le_of_lt (Nat.mul_le_mul_left 10 (cap w hw)) demand
  constructor
  · intro o
    simpa only [H, L, mul_zero, add_zero] using good
  · refine ⟨false, ?_⟩
    simpa only [H, L, mul_zero, add_zero] using good

end Gain48U
