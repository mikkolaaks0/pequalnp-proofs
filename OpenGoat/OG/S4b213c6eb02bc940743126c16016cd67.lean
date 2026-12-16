import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Count incidences by indexed slot, so equal column sets still contribute separately.

theorem OG.S4b213c6eb02bc940743126c16016cd67 : let U : Finset (Fin 30) := Finset.univ.filter (fun j ↦ j ≠ 2 ∧ j ≠ 7); ∀ (C : Fin 10 → Finset (Fin 30)), let V := fun j : Fin 30 ↦ Finset.univ.filter (fun k : Fin 10 ↦ j ∈ C k); (∀ k, (C k).card ≤ 9) → (∑ j ∈ U, (V j).card) ≤ 90 := by
  intro U C V h
  calc
    (∑ j ∈ U, (V j).card) =
        ∑ j ∈ U, ∑ k : Fin 10, if j ∈ C k then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          simp [V]
    _ = ∑ k : Fin 10, ∑ j ∈ U, if j ∈ C k then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ _k : Fin 10, (9 : ℕ) := by
          apply Finset.sum_le_sum
          intro k _
          have sub : U ∩ C k ⊆ C k := Finset.inter_subset_right
          simpa using (Finset.card_le_card sub).trans (h k)
    _ = 90 := by simp
