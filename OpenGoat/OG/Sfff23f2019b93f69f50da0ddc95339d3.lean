import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.Sfff23f2019b93f69f50da0ddc95339d3 : ∀ (P : Finset (ℕ → ℕ)) (S : Finset (ℕ × ℕ)) (C : (ℕ → ℕ) → ℕ × ℕ) (w : ℕ × ℕ → ℤ), (∀ t, t ∈ S ↔ ∃ p ∈ P, C p = t) → (∀ p ∈ P, ∀ q ∈ P, C p = C q → p = q) → (∑ p ∈ P, w (C p)) = ∑ t ∈ S, w t := by
  intro P S C w cov inj
  classical
  have eq : S = P.image C := by
    ext t
    rw [cov,Finset.mem_image]
  rw [eq]
  exact (Finset.sum_image (fun p hp q hq h => inj p hp q hq h)).symm
