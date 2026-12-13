import Mathlib.Computability.Language
import Mathlib.Data.Nat.Sqrt

theorem OG.S1cd3099d39d997307c82c99251f06d60 : ∀ (A : ℕ → ℕ → Language Bool) (L : ℕ → Language Bool) (p r : ℕ → ℕ) (b d D : ℕ), (∀ m < b, ∀ k ≥ d, A m k = L m) → (∀ n : ℕ, ∃ t ≥ n, t < n+D ∧ ∀ m < b, (t*t+m) % p m ≠ r m) → let M := fun i : ℕ => let s := Nat.sqrt i; let j := i - s*s; A (if j ≤ s then j else s) (if j ≤ s then s else j-s-1); ∀ n ≥ b+d, ∃ t ≥ n, t < n+D ∧ ∀ m < b, (t*t+m) % p m ≠ r m ∧ M (t*t+m) = L m := by
  intro A L p r b d D stable avoid M n hn
  obtain ⟨t,ht,upper,safe⟩ := avoid n
  refine ⟨t,ht,upper,?_⟩
  intro m hm
  refine ⟨safe m hm,?_⟩
  have sq : Nat.sqrt (t*t+m) = t := by
    have h1 : t ≤ Nat.sqrt (t*t+m) := Nat.le_sqrt.mpr (by omega)
    have h2 : Nat.sqrt (t*t+m) < t+1 := Nat.sqrt_lt.mpr (by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega)
    omega
  have sub : t*t+m-t*t = m := by omega
  simp only [M, sq, sub, show m ≤ t by omega, ite_true]
  exact stable m hm t (by omega)
