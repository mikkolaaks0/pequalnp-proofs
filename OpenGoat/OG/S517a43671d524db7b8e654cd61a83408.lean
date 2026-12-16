import Mathlib.Tactic.Tauto

theorem OG.S517a43671d524db7b8e654cd61a83408 : ∀ d p q : Prop, (d → ((p ∨ q) ∧ ¬ (p ∧ q))) ↔ ((¬ d ∨ p ∨ q) ∧ (¬ d ∨ ¬ p ∨ ¬ q)) := by
  intro d p q
  tauto
