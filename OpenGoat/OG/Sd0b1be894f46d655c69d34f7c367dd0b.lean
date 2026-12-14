import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Int.Order.Basic

theorem OG.Sd0b1be894f46d655c69d34f7c367dd0b : ∀ (m n B : ℕ) (adjH : Fin m → Fin m → Prop) (adjG : Fin n → Fin n → Prop) (φ : Fin m → Fin n) (f : Fin n → Fin n), Function.Injective φ → Function.Injective f → (∀ u v : Fin m, adjH u v → adjG (φ u) (φ v)) → (∀ u v : Fin n, adjG u v → |(f u : ℤ) - (f v : ℤ)| ≤ (B : ℤ)) → ∃ (fH gH : Fin m → Fin m), (∀ x : Fin m, gH (fH x) = x) ∧ (∀ y : Fin m, fH (gH y) = y) ∧ (∀ u v : Fin m, adjH u v → |(fH u : ℤ) - (fH v : ℤ)| ≤ (B : ℤ)) := by
  intro m n B H G φ f hφ hf adj bw
  let p : Fin m → ℕ := fun i => (f (φ i)).val
  have hp : Function.Injective p := fun _ _ e => hφ (hf (Fin.ext e))
  let left (u : Fin m) := Finset.univ.filter fun i => p i < p u
  have size (u) : (left u).card < m := by
    have hu : u ∉ left u := by simp [left]
    have lt : left u ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun h => hu (h (Finset.mem_univ _))⟩
    simpa using Finset.card_lt_card lt
  let rank : Fin m → Fin m := fun u => ⟨(left u).card, size u⟩
  have strict (u v) (h : p u < p v) : rank u < rank v := by
    change (left u).card < (left v).card
    apply Finset.card_lt_card
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hi).2 h⟩
    · intro rev
      have mem : u ∈ left u := rev (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [left] at mem
  have inject : Function.Injective rank := by
    intro u v eq
    rcases lt_trichotomy (p u) (p v) with h|h|h
    · exact absurd eq (strict _ _ h).ne
    · exact hp h
    · exact absurd eq.symm (strict _ _ h).ne
  have gap (u v) : (rank v).val ≤ (rank u).val + (p v - p u) := by
    let s := (left v) \ (left u)
    have sub : s.image p ⊆ Finset.Ico (p u) (p v) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨le,notlt⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt fun h =>
        notlt (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩), (Finset.mem_filter.mp le).2⟩
    have small := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hp, Nat.card_Ico] at small
    have cover : left v ⊆ left u ∪ s := by
      intro i hi
      by_cases h : i ∈ left u
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hi,h⟩))
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left small _))
  let e := Equiv.ofBijective rank ⟨inject, Finite.surjective_of_injective inject⟩
  refine ⟨rank, e.symm, e.symm_apply_apply, e.apply_symm_apply, ?_⟩
  intro u v hu
  have orig : |(p u : ℤ) - (p v : ℤ)| ≤ B := bw _ _ (adj u v hu)
  obtain ⟨hl,hr⟩ := abs_le.mp orig
  have h₁ := gap u v
  have h₂ := gap v u
  rw [abs_le]
  omega
