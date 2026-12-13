import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

theorem OG.Sd5bc96cf6d70de6813fd491901da960c : ∀ (D : Finset (Fin 25 × Fin 30)) (R : Fin 5 → Finset (Fin 25)) (C : Fin 5 → Finset (Fin 30)) (T : Finset (Fin 30)), (∀ x ∈ D, ∃ i, x.1 ∈ R i ∧ x.2 ∈ C i) → (D.filter (fun x => x.2 ∈ T)).card ≤ ∑ i : Fin 5, (R i).card * (C i ∩ T).card := by
  intro D R C T cover
  let B := fun i : Fin 5 => (R i).product (C i ∩ T)
  have subset : D.filter (fun x => x.2 ∈ T) ⊆ Finset.univ.biUnion B := by
    intro x h
    obtain ⟨hx,ht⟩ := Finset.mem_filter.mp h
    obtain ⟨i,hr,hc⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr
      ⟨hr,Finset.mem_inter.mpr ⟨hc,ht⟩⟩⟩
  apply (Finset.card_le_card subset).trans
  have cap := Finset.card_biUnion_le (s := Finset.univ) (t := B)
  apply cap.trans
  apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (Finset.card_product _ _)
