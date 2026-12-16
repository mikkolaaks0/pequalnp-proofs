import Mathlib.Data.Bool.Basic

theorem OG.S3645b3e530ccd5d074c9a75098777728 : ∀ (I : Type) (D : I → Prop) (E : I → I → Prop) (f : I → I), (∀ i j, E i j → j = f i) → ((∀ i, D i → ∃ j, E i j ∧ ¬ D j) ↔ (∀ i, D i → E i (f i) ∧ ¬ D (f i))) := by
  intro I D E f forced
  constructor
  · intro h i hi
    obtain ⟨j, he, hj⟩ := h i hi
    exact (forced i j he) ▸ (show E i j ∧ ¬ D j from ⟨he, hj⟩)
  · intro h i hi
    exact ⟨f i, h i hi⟩
