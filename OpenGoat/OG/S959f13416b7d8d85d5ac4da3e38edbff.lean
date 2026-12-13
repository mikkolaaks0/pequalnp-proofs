import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

theorem OG.S959f13416b7d8d85d5ac4da3e38edbff : ∀ (n k : ℕ), k ≤ n → ∃ r : Fin (2 ^ (n - k)) → (Fin n → Bool), ∀ x : (Fin n → Bool), ∃ t, ∀ i : Fin n, k ≤ i.val → x i = r t i := by
  intro n k hk
  let e : (Fin (n - k) → Bool) ≃ Fin (2 ^ (n - k)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  refine ⟨fun t i => if h : k ≤ i.val then
      e.symm t ⟨i.val - k, by omega⟩ else false, ?_⟩
  intro x
  let suffix : Fin (n - k) → Bool := fun i => x ⟨i.val + k, by omega⟩
  refine ⟨e suffix, ?_⟩
  intro i hi
  simp [hi, suffix, Nat.sub_add_cancel hi]
