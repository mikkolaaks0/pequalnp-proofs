import Mathlib.Data.Bool.Basic

set_option maxHeartbeats 600000

-- All seven colours are Boolean. The 128 assignments include every extension.

theorem OG.Sd28d9b593fdf9d9225feb6791dc4fde7 : let N := fun x y z : Bool => ¬ (x = y ∧ y = z)
let P := fun a b c d e f g : Bool => N a d e ∧ N a f g ∧ N b d f ∧ N b e g ∧ N c d g ∧ N c e f
∀ a b c : Bool, (∃ d e f g, P a b c d e f g) ↔ a = b ∧ b = c := by
  decide +kernel
