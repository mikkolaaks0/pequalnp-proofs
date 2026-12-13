import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

theorem OG.S140bcda4b6bea17051ec2921f86f1f4a : ∀ v : ℕ, 3 ≤ v → v ≤ v * (v - 1) / 2 ∧ v * v ≤ 3 * (v * (v - 1) / 2) := by
  intro v hv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [show 3 + k - 1 = k + 2 by omega]
  have even : (3 + k) * (k + 2) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show (3 + k) % 2 = 0 ∨ (k + 2) % 2 = 0 by omega) with h | h <;> simp [h]
  have eq := Nat.mod_add_div ((3 + k) * (k + 2)) 2
  rw [even] at eq
  constructor <;> nlinarith
