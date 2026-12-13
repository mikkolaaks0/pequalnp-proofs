import Mathlib.Data.List.Basic

theorem OG.Saa05a2887bf7542fe47f3c5d3c45da50 : ∀ (v : List Bool → ℕ), v [] = 0 → (∀ (b : Bool) (xs : List Bool), v (b :: xs) = 2 * v xs + (if b then 1 else 0)) → ∀ w m : ℕ, 0 < m → m ≤ 2 ^ w → ∀ i : ℕ, i < m → ∃ xs : List Bool, xs.length = w ∧ v xs % m = i := by
  intro v nil cons w m pos bound i hi
  have rep (k a : ℕ) (h : a < 2 ^ k) : ∃ xs : List Bool, xs.length = k ∧ v xs = a := by
    induction k generalizing a with
    | zero =>
      rw [Nat.pow_zero] at h
      exact ⟨[],rfl,by omega⟩
    | succ k ih =>
      rw [Nat.pow_succ] at h
      obtain ⟨xs,len,val⟩ := ih (a/2) (by omega)
      refine ⟨decide (a%2 = 1) :: xs,by simp [len],?_⟩
      rw [cons,val]
      by_cases bit : a%2 = 1 <;> simp [bit] <;> omega
  obtain ⟨xs,len,val⟩ := rep w i (by omega)
  exact ⟨xs,len,by rw [val,Nat.mod_eq_of_lt hi]⟩
