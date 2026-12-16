import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.SDiff

theorem OG.Sa57058f58c5bb6fcb2cdfaac65a7c42c : ∀ n e : ℕ, let V := Fin n; let E := Fin e; ∀ H : V → Finset E, let P := fun M : Finset E => ∀ v, (H v ∩ M).card = 1; let D := fun M N : Finset E => (M \ N) ∪ (N \ M); let J := fun M N => M ≠ N ∧ ∀ L, P L → D M L ⊆ D M N → L = M ∨ L = N; ∀ x y z : E, let F := fun M : Finset E => P M ∧ x ∈ M ∧ ∃ L : Finset E, P L ∧ y ∈ L ∧ z ∉ (M ∪ L) ∧ M ∩ L = ∅ ∧ P (Finset.univ \ (M ∪ L)); (∀ M N, F M → F N → M ≠ N → ∃ L, F L ∧ J M L ∧ (D L N).card + 1 ≤ (D M N).card) → ∀ Q : Finset (Finset E), (∀ M ∈ Q, F M) → (∀ M ∈ Q, ∀ N, F N → J M N → N ∈ Q) → ∀ M ∈ Q, ∀ N, F N → N ∈ Q := by
  intro n e V E H P D J x y z F step Q feasible closed M hM N hN
  suffices reach : ∀ b : ℕ, ∀ U ∈ Q, (D U N).card ≤ b → N ∈ Q from
    reach _ M hM le_rfl
  intro b
  induction b with
  | zero =>
    intro U hU h0
    by_cases h : U = N
    · exact h ▸ hU
    obtain ⟨L, _, _, hlt⟩ := step U N (feasible U hU) hN h
    omega
  | succ b ih =>
    intro U hU hb
    by_cases h : U = N
    · exact h ▸ hU
    obtain ⟨L, hL, hmove, hlt⟩ := step U N (feasible U hU) hN h
    exact ih L (closed U hU L hL hmove) (by omega)
