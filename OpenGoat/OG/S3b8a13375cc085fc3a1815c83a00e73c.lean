import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

theorem OG.S3b8a13375cc085fc3a1815c83a00e73c : ∀ {V I : Type} [DecidableEq V] (a b : I → V), let U := fun E : Finset I => E.image a ∪ E.image b; ∀ (s : Finset I → V → Bool), let R := fun E : Finset I => E.filter (fun i => s E (a i) = false ∧ s E (b i) = false); ∀ E, U (R E) ⊆ (U E).filter (fun v => s E v = false) := by
  intro V I dec a b U s R E v hv
  rcases Finset.mem_union.mp hv with h | h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,ha,_⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem a he)), ha⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,_,hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem b he)), hb⟩
