import Mathlib.Data.Nat.Basic

namespace PlaneShapes

/-- Under the two incidence bounds and the projective bound, these are all
    possible dimensions at area 47 or more. -/
theorem dimensions (x c : ℕ)
    (hits : 13*x + 2*c ≤ 60 + x*x) (dual : 11*c + 2*x ≤ 50 + c*c) (proj : x*(c+1) ≤ 60)
    (large : 47 ≤ x*c) :
    (x = 4 ∧ c = 12) ∨ (x = 5 ∧ c = 10) ∨
    (x = 6 ∧ c = 8) ∨ (x = 6 ∧ c = 9) ∨
    (x = 7 ∧ c = 7) ∨ (x = 8 ∧ c = 6) ∨
    (x = 10 ∧ c = 5) := by
  rw [Nat.mul_add, Nat.mul_one] at proj
  have cases_x : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
      x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 := by omega
  rcases cases_x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
  have hc : c = 4 := by omega
  subst c
  omega

/-- If the gain exceeds fifty, the product has exactly 54 cells. -/
theorem above_fifty (x c : ℕ) (hits : 13*x + 2*c ≤ 60 + x*x)
    (dual : 11*c + 2*x ≤ 50 + c*c) (proj : x*(c+1) ≤ 60) (large : 50 < x*c) :
    x = 6 ∧ c = 9 := by
  have h := dimensions x c hits dual proj (by omega)
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end PlaneShapes
