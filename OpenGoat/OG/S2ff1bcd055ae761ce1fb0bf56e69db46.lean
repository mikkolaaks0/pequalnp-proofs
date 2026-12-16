import Mathlib

theorem OG.S2ff1bcd055ae761ce1fb0bf56e69db46 : ∀ (u v : Fin 3 → ℤ) (p q : ℤ), (∀ j, p * u j = q * v j) → p * (∑ j, u j) = q * (∑ j, v j) := by
  intro u v p q h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h j
