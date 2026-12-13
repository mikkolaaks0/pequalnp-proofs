import Mathlib.Tactic.Ring

theorem OG.S92a965989ac540f7f0728310972a86c5 : ∀ (q m A C X Y : ℕ), q^2 * (A+C) ≤ 4*(m+m) → X = A*m^15 → Y = C*m^15 → q^2 * (X+Y) ≤ 4*(m^16+m^16) := by
  intro q m A C X Y h x y
  subst X
  subst Y
  calc
    _ = (q^2 * (A+C)) * m^15 := by ring
    _ ≤ 4*(m+m)*m^15 := Nat.mul_le_mul_right _ h
    _ = _ := by ring
