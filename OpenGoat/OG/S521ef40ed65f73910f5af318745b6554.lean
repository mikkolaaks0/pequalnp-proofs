import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.S521ef40ed65f73910f5af318745b6554 : ∀ (P : Fin 4 → Finset (Fin 14)) (B : Fin 14 → Finset (Fin 4)), (∀ i b, b ∈ P i ↔ i ∈ B b) → Function.Injective P → (∀ i, (P i).card = 2) → (∀ i a b, P i = {a,b} → ∀ j ∈ B a, j ≠ i → ∀ k ∈ B b, k ≠ i → j = k) → ∀ i, ∃ a ∈ P i, B a = {i} := by
  intro P B incidence inj size forced i
  obtain ⟨a,b,ne,h⟩ := Finset.card_eq_two.mp (size i)
  have ia : i ∈ B a := (incidence i a).mp (by simp [h])
  have ib : i ∈ B b := (incidence i b).mp (by simp [h])
  by_cases only : B a = {i}
  · exact ⟨a,(incidence i a).mpr ia,only⟩
  have other : ∃ j ∈ B a, j ≠ i := by
    by_contra hn
    apply only
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => by by_contra neq; exact hn ⟨j,hj,neq⟩,fun e => e.symm ▸ ia⟩
  obtain ⟨j,hj,ji⟩ := other
  refine ⟨b,(incidence i b).mpr ib,?_⟩
  ext k
  rw [Finset.mem_singleton]
  refine ⟨?_,fun e => e.symm ▸ ib⟩
  intro hk
  by_contra ki
  have jk := forced i a b h j hj ji k hk ki
  subst k
  have sub : P i ⊆ P j := by
    rw [h]
    exact Finset.insert_subset_iff.mpr ⟨(incidence j a).mpr hj,
      Finset.singleton_subset_iff.mpr ((incidence j b).mpr hk)⟩
  exact ji (inj (Finset.eq_of_subset_of_card_le sub (by rw [size,size])).symm)
