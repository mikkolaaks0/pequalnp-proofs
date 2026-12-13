import Mathlib

theorem OG.S1e6664d3207145ad1507a31b50d499d2 : ∀ (V W : Type) (p : V → V) (b : V → ℕ → W) (s : W → W), (∀ v w, p v = p w → v = w) → (∀ v w j k, j ≤ 54 → k ≤ 54 → b v j = b w k → v = w ∧ j = k) → (∀ x, ∃ v j, j ≤ 54 ∧ b v j = x) → (∀ v j, j < 54 → s (b v j) = b v (j+1)) → (∀ v, s (b v 54) = b (p v) 0) → ∀ x y, s x = s y → x = y := by
  intro V W p b s hp hb cover step wrap x y h
  obtain ⟨v, j, hj, rfl⟩ := cover x
  obtain ⟨w, k, hk, rfl⟩ := cover y
  by_cases ij : j < 54
  · rw [step v j ij] at h
    by_cases ik : k < 54
    · rw [step w k ik] at h
      obtain ⟨rfl, e⟩ := hb _ _ _ _ (by omega) (by omega) h
      rw [Nat.succ.inj e]
    · have ek : k = 54 := by omega
      rw [ek, wrap] at h
      have e := (hb _ _ _ _ (by omega) (by omega) h).2
      omega
  · have ej : j = 54 := by omega
    rw [ej, wrap] at h
    by_cases ik : k < 54
    · rw [step w k ik] at h
      have e := (hb _ _ _ _ (by omega) (by omega) h).2
      omega
    · have ek : k = 54 := by omega
      rw [ek, wrap] at h
      have e := (hb _ _ _ _ (by omega) (by omega) h).1
      rw [ej, ek, hp v w e]
