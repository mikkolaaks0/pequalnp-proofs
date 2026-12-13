import Mathlib.Data.Nat.Basic

theorem OG.Sd43bc2199239350bff17b863ea6922e8 : ∀ (X Y : Type) (p : Y → X) (A B : X → Prop) (C D : Y → Prop) (F : X → Bool) (G : ℕ → Y → Bool) (s L : ℕ), (∀ y, C y → A (p y)) → (∀ y, D y → B (p y)) → (∀ x, A x → F x = true) → (∀ x, B x → F x = false) → (∀ y, G (s+1) y = F (p y)) → (∀ t, (∀ y, C y → G t y = true) → (∀ y, D y → G t y = false) → L ≤ t) → L ≤ s + 1 := by
  intro X Y p A B C D F G s L liftC liftD yes no agree lower
  apply lower (s+1)
  · intro y h
    exact (agree y).trans (yes (p y) (liftC y h))
  · intro y h
    exact (agree y).trans (no (p y) (liftD y h))
