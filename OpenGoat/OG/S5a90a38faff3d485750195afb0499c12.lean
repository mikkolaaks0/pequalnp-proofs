import Mathlib.Data.Finset.Basic

theorem OG.S5a90a38faff3d485750195afb0499c12 : ∀ (m n : ℕ) (tag : Fin m → Fin (2 ^ n)) (P : Fin m → Fin (2 ^ n) → Bool) (E : Fin m → Finset (Fin m)), (∀ i j, i ∉ E j → (P i (tag j) = true ↔ j ≤ i)) → ∀ j k, tag j = tag k → ∀ i, j ≤ i → i < k → i ∈ E j ∨ i ∈ E k := by
  intro m n tag P E valid j k eq i lo hi
  by_cases hj : i ∈ E j
  · exact Or.inl hj
  right
  by_contra hk
  have yes := (valid i j hj).mpr lo
  rw [eq] at yes
  have back := (valid i k hk).mp yes
  omega
