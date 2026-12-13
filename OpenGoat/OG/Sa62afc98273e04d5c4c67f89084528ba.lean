import Mathlib.Data.Nat.Basic

theorem OG.Sa62afc98273e04d5c4c67f89084528ba : ∀ (V W : Type) (p : V → V) (b : V → ℕ → W) (s : W → W), (∀ v w, p v = p w → v = w) → (∀ v w j k, j ≤ 54 → k ≤ 54 → b v j = b w k → v = w ∧ j = k) → (∀ v, s (b v 54) = b (p v) 0) → ∀ v w, s (b v 54) = s (b w 54) → v = w := by
  intro V W p b s hp hb wrap v w h
  rw [wrap v, wrap w] at h
  exact hp v w (hb _ _ _ _ (by decide) (by decide) h).1
