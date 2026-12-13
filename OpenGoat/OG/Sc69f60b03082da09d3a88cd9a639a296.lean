import Mathlib.Data.Nat.Basic

theorem OG.Sc69f60b03082da09d3a88cd9a639a296 : ∀ r c b : ℕ, r + 5*c ≤ 25 → r + 5*b ≤ 25 → c+b ≤ 3 → r*(c+b) ≤ 45 := by
  intro r c b first second cap
  by_cases short : c+b ≤ 1
  · have le := Nat.mul_le_mul (show r ≤ 25 by omega) short
    omega
  by_cases two : c+b ≤ 2
  · have le := Nat.mul_le_mul (show r ≤ 20 by omega) two
    omega
  · exact Nat.mul_le_mul (show r ≤ 15 by omega) cap
