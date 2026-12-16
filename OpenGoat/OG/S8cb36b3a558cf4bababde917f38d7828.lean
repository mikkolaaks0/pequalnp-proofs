import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Tauto

theorem OG.S8cb36b3a558cf4bababde917f38d7828 : ∀ A B C : Finset (Fin 25), A.card = 20 → B.card = 20 → C.card = 20 → (A ∩ B).card ≤ 16 → (A ∩ C).card ≤ 16 → (B ∩ C).card ≤ 16 → (A ∩ B ∩ C).card ≤ 13 := by
  intro A B C hA hB hC hAB hAC hBC
  have bound : (A ∪ B ∪ C).card ≤ 25 := by
    simpa using Finset.card_le_univ (A ∪ B ∪ C)
  have e := Finset.card_union_add_card_inter A B
  have f := Finset.card_union_add_card_inter (A ∪ B) C
  have g := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have j : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [← Finset.union_inter_distrib_right, j] at g
  omega
