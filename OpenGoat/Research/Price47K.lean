import Mathlib.Data.Nat.Basic

namespace QuotaPricing

/-- When both outcomes use identical prices, the split constraint
    is equivalent to the pointwise strict bound. No maximizer is
    needed, so this also holds for the empty family. -/
theorem equal_prices_iff {R : Type} (allowed : R → Prop) (load : R → ℕ)
    (H top : ℕ) (bound : ∀ w, allowed w → load w ≤ top) :
    (∃ l : ℕ, (1 ≤ l ∧ l ≤ 5) ∧ ∀ w, allowed w → ∃ o : Bool,
      let k := if o then l else 11 - l
      k * load w + (10-k) * top < H) ↔
    (∀ w, allowed w → 10 * load w < H) := by
  constructor
  · rintro ⟨l, ⟨hl, hu⟩, h⟩ w hw
    obtain ⟨o, ho⟩ := h w hw
    let k := if o then l else 11 - l
    have hk : k ≤ 10 := by
      unfold k
      split <;> omega
    calc
      10 * load w = (k + (10-k)) * load w := by
        rw [Nat.add_sub_of_le hk]
      _ = k * load w + (10-k) * load w := Nat.add_mul _ _ _
      _ ≤ k * load w + (10-k) * top :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (bound w hw)) _
      _ < H := ho
  · intro h
    refine ⟨1, ⟨by decide, by decide⟩, fun w hw => ⟨false, ?_⟩⟩
    change 10 * load w + 0 * top < H
    simpa only [Nat.zero_mul, Nat.add_zero] using h w hw

end QuotaPricing
