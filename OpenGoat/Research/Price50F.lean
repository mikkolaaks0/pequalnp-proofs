import Mathlib.Data.Nat.Basic

namespace QuotaPricing

/-- For a cut above eleven, a certificate for the false outcome
    already has unpenalized demand. Conversely an ordinary price
    vector works on both sides. A witness P can encode all prices. -/
theorem beyond_eleven {R P : Type} (ok : R → Prop) (load : P → R → ℕ)
    (demand : P → ℕ) :
    (∃ (A : R → Bool) (l : ℕ), ¬ l ≤ 11 ∧ ∀ o : Bool, ∃ (p : P) (M Z : ℕ),
      10 * M < demand p + (if o then l else 11 - l) * Z ∧
      ∀ w, ok w → load p w + (if A w = o then Z else 0) ≤ M) ↔
    (∃ (p : P) (M : ℕ), 10 * M < demand p ∧ ∀ w, ok w → load p w ≤ M) := by
  constructor
  · rintro ⟨A, l, hl, h⟩
    obtain ⟨p, M, Z, hd, hc⟩ := h false
    have hz : 11 - l = 0 := by omega
    refine ⟨p, M, ?_, ?_⟩
    · simpa [hz] using hd
    · intro w hw
      exact Nat.le_trans (Nat.le_add_right _ _) (hc w hw)
  · rintro ⟨p, M, hd, hc⟩
    refine ⟨fun _ => false, 12, by decide, fun _ => ⟨p, M, 0, ?_, ?_⟩⟩
    · simpa only [Nat.mul_zero, Nat.add_zero] using hd
    · intro w hw
      simpa only [ite_self, Nat.add_zero] using hc w hw

end QuotaPricing
