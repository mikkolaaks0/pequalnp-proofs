import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

theorem OG.Seb8d8df35d7099e8aa04628f58cbe5c6 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → let edges : Finset (Fin n × Fin n) := Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1.val + 1 ≤ e.2.val ∧ adj e.1 e.2 = true); ∀ S : Finset (Fin n), (∀ u v : Fin n, adj u v = true → u ∈ S ∨ v ∈ S) ↔ (∀ e ∈ edges, e.1 ∈ S ∨ e.2 ∈ S) := by
  intro n adj symm loop edges S
  constructor
  · intro cover e h
    exact cover _ _ (Finset.mem_filter.mp h).2.2
  · intro hit u v e
    by_cases h : u.val < v.val
    · exact hit (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, e⟩)
    have ne : u ≠ v := by
      intro eq
      subst v
      rw [loop] at e
      contradiction
    have lt : v.val < u.val := by omega
    exact (hit (v,u) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt, by change adj v u = true; rw [symm v u, e]⟩)).symm
