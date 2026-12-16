import Mathlib.Data.Fin.Basic

theorem OG.S9c804f669dd24f0ec8761a98fd011e92 : ∀ (c : ℕ → Fin 2) (k : ℕ), (∀ i, i + 1 ≤ k → c i ≠ c (i+1)) → (c 0 = c k ↔ k % 2 = 0) := by
  intro c k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    have e := ih (fun i hi => h i (by omega))
    have d := h k (by omega)
    omega
