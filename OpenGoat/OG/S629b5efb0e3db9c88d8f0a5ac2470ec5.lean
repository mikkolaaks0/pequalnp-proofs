import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

theorem OG.S629b5efb0e3db9c88d8f0a5ac2470ec5 : ∀ (n : ℕ) (E : Fin n → Fin n → Bool) (S T : Finset (Fin n)) (seen : Finset (Fin n × Fin n)), (∀ s ∈ S, ∀ u, (s,u) ∈ seen → E s u = true → u ∈ T) → (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ E p.1 p.2 = true ∧ p ∉ seen)).card = 0 → ∀ s ∈ S, ∀ u, E s u = true → u ∈ T := by
  intro n E S T seen checked done s hs u edge
  apply checked s hs u _ edge
  by_contra unseen
  have hit : (s,u) ∈ Finset.univ.filter
      (fun p : Fin n × Fin n => p.1 ∈ S ∧ E p.1 p.2 = true ∧ p ∉ seen) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, edge, unseen⟩
  rw [Finset.card_eq_zero.mp done] at hit
  exact Finset.notMem_empty _ hit
