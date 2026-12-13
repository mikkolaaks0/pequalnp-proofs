import Mathlib.Data.List.Basic

theorem OG.S68ceec88a6f00f4776599a5c02e3e18e : ∀ (v k : ℕ) (x w : List Bool), w = List.replicate k true ++ false :: x → x.length = v * (v - 1) / 2 → v + 1 ≤ w.length + 1 ∧ x.length + 1 ≤ w.length ∧ k + 1 ≤ w.length := by
  intro v k x w h len
  have vbound : v ≤ x.length + 1 := by
    rw [len]
    by_cases small : v ≤ 1
    · omega
    have h : 2 * (v-1) ≤ v * (v-1) := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [h, List.length_append, List.length_replicate, List.length_cons]
  omega
