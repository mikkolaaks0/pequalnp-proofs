import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.S14f0fdb0fad2a870b8d1c76b7618168b : ∀ (W : Type) (n k s t : ℕ), (W ≃ Fin n) → (∃ (B : W → W → ℤ) (p : Fin k → W → Fin s) (q : Fin k → W → Fin t) (L : Fin k → W → W → Fin t → ℤ) (R : Fin k → W → W → Fin s → ℤ), let F := fun c i j : W => B i j + ∑ h : Fin k, L h c i (q h j) * R h c j (p h i); (∀ h, (∀ c d i v, L h c i v = L h d i v) ∨ (∀ c d j u, R h c j u = R h d j u)) ∧ (∀ c i j, F c i j ≠ 0 ↔ i = c ∧ j = c)) → (∃ (B : Fin n → Fin n → ℤ) (p : Fin k → Fin n → Fin s) (q : Fin k → Fin n → Fin t) (L : Fin k → Fin n → Fin n → Fin t → ℤ) (R : Fin k → Fin n → Fin n → Fin s → ℤ), let F := fun c i j : Fin n => B i j + ∑ h : Fin k, L h c i (q h j) * R h c j (p h i); (∀ h, (∀ c d i v, L h c i v = L h d i v) ∨ (∀ c d j u, R h c j u = R h d j u)) ∧ (∀ c i j, F c i j ≠ 0 ↔ i = c ∧ j = c)) := by
  intro W n k s t e h
  obtain ⟨B,p,q,L,R,side,supp⟩ := h
  refine ⟨fun i j => B (e.symm i) (e.symm j), fun a i => p a (e.symm i),
    fun a i => q a (e.symm i),fun a c i => L a (e.symm c) (e.symm i),
    fun a c i => R a (e.symm c) (e.symm i),?_,?_⟩
  · intro a
    rcases side a with l|r
    · exact .inl fun c d i v => l _ _ _ _
    · exact .inr fun c d j u => r _ _ _ _
  · intro c i j
    exact (supp (e.symm c) (e.symm i) (e.symm j)).trans
      (and_congr e.symm.injective.eq_iff e.symm.injective.eq_iff)
