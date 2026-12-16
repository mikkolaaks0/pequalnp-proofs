import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

theorem OG.S2346ab86ebfe239aab505948475faa0a : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool), (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → let inc : Fin n → Finset (Fin n × Fin n) := fun v ↦ Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1.val + 1 ≤ e.2.val ∧ adj e.1 e.2 = true ∧ (e.1 = v ∨ e.2 = v)); (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v = false) ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (inc u) (inc v)) := by
  intro n k adj symm _ inc
  constructor
  · rintro ⟨S, size, independent⟩
    refine ⟨S, size, ?_⟩
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h₁ h₂
    obtain ⟨_, _, edge, ends₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, _, _, ends₂⟩ := Finset.mem_filter.mp h₂
    change a = u ∨ b = u at ends₁
    change a = v ∨ b = v at ends₂
    change adj a b = true at edge
    rcases ends₁ with rfl | rfl <;> rcases ends₂ with rfl | rfl
    · exact ne rfl
    · rw [independent _ hu _ hv ne] at edge
      contradiction
    · rw [independent _ hv _ hu ne.symm] at edge
      contradiction
    · exact ne rfl
  · rintro ⟨S, size, pack⟩
    refine ⟨S, size, ?_⟩
    intro u hu v hv ne
    have exclude (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S)
        (lt : a.val < b.val) : adj a b = false := by
      cases hit : adj a b with
      | false => rfl
      | true =>
        have hab : a ≠ b := by omega
        have bad := Finset.disjoint_left.mp (pack a ha b hb hab)
        have left : (a,b) ∈ inc a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt, hit, Or.inl rfl⟩
        have right : (a,b) ∈ inc b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt, hit, Or.inr rfl⟩
        exact (bad left right).elim
    by_cases h : u.val < v.val
    · exact exclude _ _ hu hv h
    · rw [symm u v]
      exact exclude _ _ hv hu (by omega)
