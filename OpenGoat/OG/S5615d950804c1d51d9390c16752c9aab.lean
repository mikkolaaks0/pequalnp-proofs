import Mathlib.Data.Fintype.Card

theorem OG.S5615d950804c1d51d9390c16752c9aab : ∀ (p q : ℕ), let row : Fin p × Fin q → ℕ := fun z => (z.1 : ℕ) * q + (z.2 : ℕ); ∀ x y : Fin p × Fin q, row x < row y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  intro p q row x y
  have before (u v : Fin p × Fin q) (h : u.1 < v.1) : row u < row v := by
    calc
      row u < u.1.val*q + q := Nat.add_lt_add_left u.2.isLt _
      _ = (u.1.val+1)*q := (Nat.succ_mul _ _).symm
      _ ≤ v.1.val*q := Nat.mul_le_mul_right _ h
      _ ≤ row v := Nat.le_add_right _ _
  constructor
  · intro h
    rcases lt_trichotomy x.1 y.1 with hxy | eq | hyx
    · exact Or.inl hxy
    · right
      refine ⟨eq, ?_⟩
      unfold row at h
      rw [eq] at h
      exact Nat.lt_of_add_lt_add_left h
    · exact False.elim ((Nat.not_lt_of_ge (before y x hyx).le) h)
  · rintro (h | ⟨eq, h⟩)
    · exact before x y h
    · unfold row
      rw [eq]
      exact Nat.add_lt_add_left h _
