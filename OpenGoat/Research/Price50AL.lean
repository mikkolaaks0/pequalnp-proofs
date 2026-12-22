import Mathlib.Data.Finset.Card

namespace SmallPointSets
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- Every selected point can account for at most one line of G. -/
theorem count_hits (H : I → Finset J) (s : Finset I) (G : Finset J)
    (pair : ∀ a ∈ s, (G ∩ H a).card ≤ 1)
    (cover : ∀ j ∈ G, ∃ a ∈ s, j ∈ H a) : G.card ≤ s.card := by
  induction s using Finset.induction_on generalizing G with
  | empty =>
    have e : G = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨a, ha, _⟩ := cover j hj
      exact notMem_empty a ha
    simp [e]
  | @insert a s ha ih =>
    have ha1 := pair a (mem_insert_self _ _)
    have hrest : (G \ H a).card ≤ s.card := by
      apply ih
      · intro b hb
        refine le_trans (card_le_card ?_) (pair b (mem_insert_of_mem hb))
        intro j hj
        obtain ⟨h, hb'⟩ := mem_inter.mp hj
        exact mem_inter.mpr ⟨(mem_sdiff.mp h).1, hb'⟩
      · intro j hj
        obtain ⟨hg, hn⟩ := mem_sdiff.mp hj
        obtain ⟨b, hb, hjb⟩ := cover j hg
        rcases mem_insert.mp hb with rfl | hs
        · exact (hn hjb).elim
        · exact ⟨b, hs, hjb⟩
    rw [card_insert_of_notMem ha]
    have split : G ⊆ (G \ H a) ∪ (G ∩ H a) := by
      intro j hj
      by_cases h : j ∈ H a
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hj,h⟩))
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hj,h⟩))
    exact le_trans (card_le_card split) (le_trans (card_union_le _ _) (Nat.add_le_add hrest ha1))

/-- If each point lies on k lines and each pair shares at most one
    line, every set of fewer than k points is closed under the
    common clear column relation. For the affine plane here k = 6. -/
theorem closed (H : I → Finset J) (k : ℕ) (degree : ∀ a, (H a).card = k)
    (pair : ∀ a b, a ≠ b → (H a ∩ H b).card ≤ 1)
    (s : Finset I) (small : s.card < k) (i : I) :
    (∀ j, (∀ a ∈ s, j ∉ H a) → j ∉ H i) ↔ i ∈ s := by
  constructor
  · intro h
    by_contra hn
    have hc : (H i).card ≤ s.card := by
      apply count_hits H
      · intro b hb
        exact pair i b (by intro e; exact hn (e.symm ▸ hb))
      · intro j hj
        by_contra missing
        exact h j (fun a ha hja => missing ⟨a,ha,hja⟩) hj
    rw [degree] at hc
    exact (Nat.not_le_of_lt small) hc
  · exact fun hi _ h => h i hi

end SmallPointSets
