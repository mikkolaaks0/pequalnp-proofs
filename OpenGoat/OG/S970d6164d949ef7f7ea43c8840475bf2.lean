import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

theorem OG.S970d6164d949ef7f7ea43c8840475bf2 : ∀ (n : ℕ) (p : Fin n → Fin n), (∀ i, p (p i) = i) → ∀ B : Finset (Fin n), 2 * B.card + 1 ≤ n → ∃ a, a ∉ B ∧ p a ∉ B := by
  intro n p hp B h
  have hc : (B ∪ B.image p).card < (Finset.univ : Finset (Fin n)).card := by
    have hu := Finset.card_union_le B (B.image p)
    have hi : (B.image p).card ≤ B.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨a, fun hB => ha (Finset.mem_union.mpr (.inl hB)), ?_⟩
  intro hB
  exact ha (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨p a, hB, hp a⟩)))
