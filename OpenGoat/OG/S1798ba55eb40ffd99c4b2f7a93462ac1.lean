import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

theorem OG.S1798ba55eb40ffd99c4b2f7a93462ac1 : ∀ (n t : ℕ) (a : Fin n → ℕ), let S : ℕ := ∑ i : Fin n, a i; t ≤ S → let b : Fin n ⊕ Bool → ℕ := fun x => match x with | Sum.inl i => a i | Sum.inr false => 2 * S - t | Sum.inr true => S + t; (∃ I : Finset (Fin n), ∑ i ∈ I, a i = t) ↔ (∃ J : Finset (Fin n ⊕ Bool), 2 * (∑ x ∈ J, b x) = ∑ x : Fin n ⊕ Bool, b x) := by
  intro n t a S ht b
  have total : (∑ x : Fin n ⊕ Bool, b x) = 4*S := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    change S + ((S+t) + (2*S-t)) = 4*S
    omega
  rw [total]
  constructor
  · rintro ⟨I, eq⟩
    refine ⟨I.disjSum {false}, ?_⟩
    rw [Finset.sum_disjSum, Finset.sum_singleton]
    change 2 * ((∑ i ∈ I, a i) + (2*S-t)) = 4*S
    omega
  · rintro ⟨J, eq⟩
    have comp : (∑ i ∈ J.toLeft, a i) + (∑ i ∈ J.toLeftᶜ, a i) = S :=
      Finset.sum_add_sum_compl _ _
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at eq
    have casesB : ∀ R : Finset Bool,
        R = ∅ ∨ R = {false} ∨ R = {true} ∨ R = {true,false} := by decide
    rcases casesB J.toRight with e|e|e|e
    · rw [e, Finset.sum_empty] at eq
      change 2 * ((∑ i ∈ J.toLeft, a i) + 0) = 4*S at eq
      exact ⟨J.toLeft, by omega⟩
    · rw [e, Finset.sum_singleton] at eq
      change 2 * ((∑ i ∈ J.toLeft, a i) + (2*S-t)) = 4*S at eq
      exact ⟨J.toLeft, by omega⟩
    · rw [e, Finset.sum_singleton] at eq
      change 2 * ((∑ i ∈ J.toLeft, a i) + (S+t)) = 4*S at eq
      exact ⟨J.toLeftᶜ, by omega⟩
    · rw [e, Finset.sum_insert (by decide), Finset.sum_singleton] at eq
      change 2 * ((∑ i ∈ J.toLeft, a i) + ((S+t) + (2*S-t))) = 4*S at eq
      exact ⟨J.toLeft, by omega⟩
