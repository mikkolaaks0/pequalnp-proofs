import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- The hypotheses on the prices are verified for the concrete finite
   family by Price49A.py. The steps here do not assume any geometry. -/
namespace QuotaPricing
open Finset

/-- A certificate with no split penalty works for both Boolean outcomes. -/
theorem lift_unsplit {R : Type} (ok : R → Prop) (load : R → ℕ)
    (demand M : ℕ) (hd : 10 * M < demand) (hc : ∀ r, ok r → load r ≤ M) :
    ∃ (A : R → Bool) (l : ℕ), ∀ o : Bool, ∃ Z : ℕ,
      10 * M < demand + (if o then l else 11 - l) * Z ∧
      ∀ r, ok r → load r + (if A r = o then Z else 0) ≤ M := by
  refine ⟨fun _ => false, 0, fun _ => ⟨0, ?_, ?_⟩⟩
  · simpa only [Nat.mul_zero, Nat.add_zero] using hd
  · intro r hr
    simpa only [ite_self, Nat.add_zero] using hc r hr

/-- A demand greater than ten times the cap forbids satisfaction
    by ten allowed blocks, including repetitions. The index type
    can combine residual cells, rows, and columns by disjoint sum. -/
theorem no_ten {I R : Type} (s : Finset I) (price quota : I → ℕ)
    (contribution : R → I → ℕ) (ok : R → Prop) (M : ℕ)
    (hd : 10 * M < ∑ i ∈ s, quota i * price i)
    (hc : ∀ r, ok r → (∑ i ∈ s, contribution r i * price i) ≤ M)
    (blocks : Fin 10 → R) (hb : ∀ j, ok (blocks j)) :
    ¬ (∀ i ∈ s, quota i ≤ ∑ j : Fin 10, contribution (blocks j) i) := by
  intro h
  apply (Nat.not_le_of_lt hd)
  calc
    (∑ i ∈ s, quota i * price i)
        ≤ ∑ i ∈ s, (∑ j : Fin 10, contribution (blocks j) i) * price i :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i hi)
    _ = ∑ j : Fin 10, ∑ i ∈ s, contribution (blocks j) i * price i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j : Fin 10, M := Finset.sum_le_sum fun j _ => hc (blocks j) (hb j)
    _ = 10 * M := by simp

end QuotaPricing
