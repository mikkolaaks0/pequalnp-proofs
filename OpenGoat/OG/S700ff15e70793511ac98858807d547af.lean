import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.S700ff15e70793511ac98858807d547af : ∀ (Z U : Finset (Fin 25 × Fin 30)) (B : Fin 5 → Finset (Fin 25 × Fin 30)), Z.card = 600 → U ⊆ Z → (∀ x ∈ Z, x ∈ U ∨ ∃ i, x ∈ B i) → (∀ i, (B i).card ≤ 54) → 330 + (∑ i : Fin 5, (B i ∩ U).card) ≤ U.card := by
  intro Z U B size sub cover bound
  let T := fun i => B i \ U
  have residual : Z \ U ⊆ Finset.univ.biUnion T := by
    intro x h
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨i,hi⟩ := (cover x hx).resolve_left hn
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hi,hn⟩⟩
  have lo := (Finset.card_le_card residual).trans (Finset.card_biUnion_le (s := Finset.univ) (t := T))
  rw [Finset.card_sdiff_of_subset sub,size] at lo
  have each (i) : (T i).card + (B i ∩ U).card ≤ 54 := by
    unfold T
    rw [Finset.card_sdiff_add_card_inter]
    exact bound i
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  rw [Finset.sum_add_distrib,Finset.sum_const_nat (m := 54) (fun _ _ => rfl),
    Finset.card_univ,Fintype.card_fin] at hi
  omega
