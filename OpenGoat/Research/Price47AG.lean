import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Integrality gap after choosing s = {1} in OpenGoat a5b028ab3080.
   The numerical premises of these lemmas are checked by Price47AG.py. -/
namespace MarkedCover
open Finset

variable {I R : Type}

/-- Conditioning the price on the actual first rectangle excludes
    every integral continuation. Repetitions are permitted throughout. -/
theorem no_completion (s : Finset I) (need : I → ℕ)
    (supply : R → I → ℕ) (first allowed : R → Prop)
    (prices : ∀ t, first t → ∃ p : I → ℕ,
      10 * 1000000 < ∑ i ∈ s, (need i - supply t i) * p i ∧
      ∀ w, allowed w → (∑ i ∈ s, supply w i * p i) ≤ 1000000)
    (t : R) (ht : first t) (u : Fin 10 → R) (hu : ∀ j, allowed (u j)) :
    ¬ ∀ i ∈ s, need i ≤ supply t i + ∑ j : Fin 10, supply (u j) i := by
  intro cover
  obtain ⟨p, hd, hc⟩ := prices t ht
  apply Nat.not_le_of_lt hd
  calc
    (∑ i ∈ s, (need i - supply t i) * p i)
        ≤ ∑ i ∈ s, (∑ j : Fin 10, supply (u j) i) * p i := by
      refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
      have h := cover i hi
      omega
    _ = ∑ j : Fin 10, ∑ i ∈ s, supply (u j) i * p i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j : Fin 10, 1000000 :=
      Finset.sum_le_sum fun j _ => hc (u j) (hu j)
    _ = 10 * 1000000 := by simp

/-- A fractional solution prevents separation by *any one* nonnegative
    price vector, even with separate caps for first and later slots.
    The integer multiplicities have denominator ten million. -/
theorem two_caps (s : Finset I) (t : Finset R) (need p : I → ℕ)
    (supply : R → I → ℕ) (early late : R → ℕ) (A B : ℕ)
    (cover : ∀ i ∈ s, 10000000 * need i ≤
      ∑ r ∈ t, (early r + late r) * supply r i)
    (mass₁ : ∑ r ∈ t, early r = 10000000)
    (mass₂ : ∑ r ∈ t, late r = 99520012)
    (cap₁ : ∀ r ∈ t, early r ≠ 0 → (∑ i ∈ s, supply r i * p i) ≤ A)
    (cap₂ : ∀ r ∈ t, late r ≠ 0 → (∑ i ∈ s, supply r i * p i) ≤ B) :
    (∑ i ∈ s, need i * p i) ≤ A + 10 * B := by
  have bound : 10000000 * (∑ i ∈ s, need i * p i) ≤
      10000000 * A + 99520012 * B := by
    calc
      10000000 * (∑ i ∈ s, need i * p i)
          = ∑ i ∈ s, 10000000 * need i * p i := by
            simp only [Finset.mul_sum, Nat.mul_assoc]
      _ ≤ ∑ i ∈ s, (∑ r ∈ t, (early r + late r) * supply r i) * p i :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (cover i hi)
      _ = ∑ r ∈ t, (early r + late r) * (∑ i ∈ s, supply r i * p i) := by
        simp only [Finset.sum_mul, Nat.mul_assoc, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ r ∈ t, (early r * A + late r * B) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · by_cases h : early r = 0
          · simp only [h, Nat.zero_mul, le_refl]
          · exact Nat.mul_le_mul_left _ (cap₁ r hr h)
        · by_cases h : late r = 0
          · simp only [h, Nat.zero_mul, le_refl]
          · exact Nat.mul_le_mul_left _ (cap₂ r hr h)
      _ = 10000000 * A + 99520012 * B := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mass₁, mass₂]
  omega

end MarkedCover
