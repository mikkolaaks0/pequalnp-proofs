import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

theorem OG.S9be4f5f7a8d7f18827a06846490569cd : ∀ (n : ℕ) (T : Finset (Fin n × Bool)) (x : Fin n → Bool), let A := Finset.univ.image (fun i => (i, x i)); T ⊆ A → T.card + 1 ≤ n → ∀ d : ℕ, d ≤ 1 → ∃ y : Fin n → Bool, T ⊆ Finset.univ.image (fun j => (j, y j)) ∧ (Finset.univ.filter (fun j => y j = true)).card % 2 = d := by
  intro n T x A hT hsize d hd
  have small : (T.image Prod.fst).card < (Finset.univ : Finset (Fin n)).card := by
    have le : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  let y (b : Bool) (j : Fin n) : Bool := if j = i then b else x j
  have covers (b : Bool) : T ⊆ Finset.univ.image (fun j => (j, y b j)) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hT hp)
    have ne : j ≠ i := by
      intro he
      apply hi
      exact Finset.mem_image.mpr ⟨(j, x j), hp, he⟩
    exact Finset.mem_image.mpr ⟨j, hj, by simp [y, ne]⟩
  let F (b : Bool) := Finset.univ.filter (fun j => y b j = true)
  have heq : F true = insert i (F false) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [F, y]
    · simp [F, y, h]
  have hm : i ∉ F false := by simp [F, y]
  have hc : (F true).card = (F false).card + 1 := by
    rw [heq, Finset.card_insert_of_notMem hm]
  by_cases h : (F false).card % 2 = d
  · exact ⟨y false, covers false, h⟩
  · refine ⟨y true, covers true, ?_⟩
    change (F true).card % 2 = d
    omega
