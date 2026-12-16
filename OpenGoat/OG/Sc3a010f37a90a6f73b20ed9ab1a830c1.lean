import Mathlib.Tactic.Tauto

theorem OG.Sc3a010f37a90a6f73b20ed9ab1a830c1 : ∀ d e a b c f : Prop, ¬ (((d ∧ e) ∧ a) ∨ ((d ∧ ¬ e) ∧ b) ∨ ((¬ d ∧ e) ∧ c) ∨ ((¬ d ∧ ¬ e) ∧ f)) ↔ ((a → ¬ d ∨ ¬ e) ∧ (b → ¬ d ∨ e) ∧ (c → d ∨ ¬ e) ∧ (f → d ∨ e)) := by
  intro d e a b c f
  tauto
