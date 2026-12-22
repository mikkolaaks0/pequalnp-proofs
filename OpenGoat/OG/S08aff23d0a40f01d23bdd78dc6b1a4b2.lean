import Mathlib.Data.Nat.Basic

theorem OG.S08aff23d0a40f01d23bdd78dc6b1a4b2 : ∀ (d : ℕ) (S : ℕ → Prop) (P : ℕ → ℕ), let F := fun i j : ℕ ↦ ∀ a, S a → P a = a+3*(d+(if i ≤ a then 1 else 0)+(if j ≤ a then 1 else 0)); ∀ l r : ℕ, let G := fun i j : ℕ ↦ l ≤ i ∧ i ≤ j ∧ j ≤ r ∧ F i j; ∀ i, G i i → ((∀ k h, G k h → k = i ∧ h = i) ↔ (l = i ∨ S (i-1)) ∧ (i = r ∨ S i)) := by
  intro d S P F l r G i hi
  obtain ⟨hl, _, hr, hf⟩ := hi
  constructor
  · intro hu
    constructor
    · by_cases he : l = i
      · exact Or.inl he
      right
      by_contra hn
      have ht : F (i - 1) i := by
        intro a ha
        have hne : a ≠ i - 1 := fun e => hn (e ▸ ha)
        have hw : (i - 1 ≤ a) = (i ≤ a) := propext (by omega)
        simp only [hw]
        exact hf a ha
      have e := (hu (i - 1) i ⟨by omega, by omega, hr, ht⟩).1
      omega
    · by_cases he : i = r
      · exact Or.inl he
      right
      by_contra hn
      have ht : F i (i + 1) := by
        intro a ha
        have hne : a ≠ i := fun e => hn (e ▸ ha)
        have hw : (i + 1 ≤ a) = (i ≤ a) := propext (by omega)
        simp only [hw]
        exact hf a ha
      have e := (hu i (i + 1) ⟨hl, by omega, by omega, ht⟩).2
      omega
  · rintro ⟨left, right⟩ k h ⟨hk, hkh, hh, hg⟩
    have low : i ≤ k := by
      by_contra hlow
      have obs : S (i-1) := left.resolve_left (by omega)
      have e := (hf _ obs).symm.trans (hg _ obs)
      rw [if_neg (show ¬ i ≤ i-1 by omega), if_pos (show k ≤ i-1 by omega)] at e
      omega
    have high : h ≤ i := by
      by_contra hhigh
      have obs : S i := right.resolve_left (by omega)
      have e := (hf _ obs).symm.trans (hg _ obs)
      rw [if_pos (le_refl i), if_neg (show ¬ h ≤ i by omega)] at e
      split at e <;> omega
    exact ⟨by omega, by omega⟩
