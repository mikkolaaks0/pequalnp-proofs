import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem OG.S4b6fed817ed6d62cb0c2eff6aba84f77 : let U : Finset (Fin 30) := Finset.univ.filter (fun j ↦ j ≠ 2 ∧ j ≠ 7); ∀ (C : Fin 10 → Finset (Fin 30)), ∀ (R : Fin 10 → Finset (Fin 25)), let V := fun j : Fin 30 ↦ Finset.univ.filter (fun k : Fin 10 ↦ j ∈ C k); (∀ k, (R k).card ≤ 6) → (∀ k, (C k).card ≤ 9) → ∀ D : Fin 30 → Finset (Fin 25), (∀ j ∈ U, D j ⊆ (V j).biUnion R) → (∑ j ∈ U, ((D j).card + 5) / 6) ≤ 90 := by
  intro U C R V hr hc D cov
  calc
    (∑ j ∈ U, ((D j).card + 5) / 6) ≤ ∑ j ∈ U, (V j).card := by
      apply Finset.sum_le_sum
      intro j hj
      have h : (D j).card ≤ (V j).card * 6 := by
        calc
          (D j).card ≤ ((V j).biUnion R).card := Finset.card_le_card (cov j hj)
          _ ≤ ∑ k ∈ V j, (R k).card := Finset.card_biUnion_le
          _ ≤ ∑ _k ∈ V j, (6 : ℕ) := Finset.sum_le_sum (fun k _ => hr k)
          _ = (V j).card * 6 := by simp
      omega
    _ =
        ∑ j ∈ U, ∑ k : Fin 10, if j ∈ C k then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          simp [V]
    _ = ∑ k : Fin 10, ∑ j ∈ U, if j ∈ C k then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ _k : Fin 10, (9 : ℕ) := by
          apply Finset.sum_le_sum
          intro k _
          have sub : U ∩ C k ⊆ C k := Finset.inter_subset_right
          simpa using (Finset.card_le_card sub).trans (hc k)
    _ = 90 := by simp
