import Mathlib.Data.Bool.Basic

set_option maxHeartbeats 600000

-- Eight Boolean variables give 256 cases, including all boundary assignments.

theorem OG.Saa5930f6c49ad90fbe321f7104f6531e : ∀ a b c d e f g z : Bool, (a ≠ d ∨ d ≠ e) → (a ≠ f ∨ f ≠ g) → (b ≠ d ∨ d ≠ f) → (b ≠ e ∨ e ≠ g) → (c ≠ d ∨ d ≠ g) → (c ≠ e ∨ e ≠ f) → (a ≠ b ∨ b ≠ z) → a ≠ z := by
  decide +kernel
