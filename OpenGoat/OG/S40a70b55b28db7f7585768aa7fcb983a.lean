import Mathlib.Tactic.Ring

theorem OG.S40a70b55b28db7f7585768aa7fcb983a : ∀ n p e q r m : ℕ, p*q*((m+1)+r*(n+p*e+1)) ≤ (n+p+1)^2 * (q*((m+1)+r*(e+1))) := by
  intro n p e q r m
  let t := n+p+1
  have address : n+p*e+1 ≤ t*(e+1) := by
    calc
      _ ≤ n+p*e+1 + (n*e + p + e) := Nat.le_add_right _ _
      _ = _ := by unfold t; ring
  have base : m+1 ≤ t*(m+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have row : (m+1)+r*(n+p*e+1) ≤ t*((m+1)+r*(e+1)) := by
    calc
      _ ≤ t*(m+1)+r*(t*(e+1)) := Nat.add_le_add base (Nat.mul_le_mul_left r address)
      _ = _ := by ring
  calc
    _ ≤ t*q*(t*((m+1)+r*(e+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by unfold t; omega)) row
    _ = _ := by unfold t; ring
