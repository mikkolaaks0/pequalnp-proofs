import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

theorem OG.Sbb6841d750f91601af1b90e40f1dca62 : ∀ {V I : Type} [DecidableEq V] (a b : I → V), let U := fun E : Finset I => E.image a ∪ E.image b; ∀ (s : Finset I → V → Bool), let R := fun E : Finset I => E.filter (fun i => s E (a i) = false ∧ s E (b i) = false); ∀ E, R E ⊂ E → ∃ v ∈ U E, s E v = true ∧ v ∉ U (R E) := by
  intro V I dec a b U s R E h
  have lost : ∃ i ∈ E, i ∉ R E := by
    apply Classical.byContradiction
    intro neg
    have contra : E ⊆ R E := by
      intro i hi
      exact Classical.byContradiction fun drop => neg ⟨i,hi,drop⟩
    exact h.2 contra
  obtain ⟨i,hi,drop⟩ := lost
  have off : ∀ v ∈ U (R E), s E v = false := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hj).2.1
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hj).2.2
  by_cases ha : s E (a i) = true
  · exact ⟨a i, Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem a hi)), ha,
      fun h => Bool.false_ne_true ((off _ h).symm.trans ha)⟩
  have hb : s E (b i) = true := by
    by_contra hn
    exact drop (Finset.mem_filter.mpr ⟨hi, Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hn⟩)
  exact ⟨b i, Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem b hi)), hb,
    fun h => Bool.false_ne_true ((off _ h).symm.trans hb)⟩
