import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

theorem OG.Sd571be94c2dabb6ef28af4727ac11fe3 : ∀ n : ℕ, 4 ≤ n → n ≤ 8 → ∃ P : Fin 4 → Finset (Fin 14), Function.Injective P ∧ (∀ i, (P i).card = 2 ∧ 0 ∉ P i) ∧ (Finset.univ.biUnion P).card = n := by
  intro n low high
  have cases : n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · refine ⟨![{1,2},{2,3},{3,4},{1,4}],?_,?_,?_⟩
    · unfold Function.Injective; decide
    · decide
    · decide
  · refine ⟨![{1,2},{2,3},{3,4},{4,5}],?_,?_,?_⟩
    · unfold Function.Injective; decide
    · decide
    · decide
  · refine ⟨![{1,2},{2,3},{3,4},{5,6}],?_,?_,?_⟩
    · unfold Function.Injective; decide
    · decide
    · decide
  · refine ⟨![{1,2},{2,3},{4,5},{6,7}],?_,?_,?_⟩
    · unfold Function.Injective; decide
    · decide
    · decide
  · refine ⟨![{1,2},{3,4},{5,6},{7,8}],?_,?_,?_⟩
    · unfold Function.Injective; decide
    · decide
    · decide
