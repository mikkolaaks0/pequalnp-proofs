import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_gct_168

private lemma not_nonunit {K : Type} [Field K] (O : ValuationSubring K) {a b : K}
    (product : a * b = 1) (inside : b ∈ O) : a ∉ O.nonunits := by
  intro nonunit
  have nonzero : a ≠ 0 := by
    intro zero
    simp [zero] at product
  have inverse : a⁻¹ = b := by
    calc
      a⁻¹ = a⁻¹ * 1 := by simp
      _ = a⁻¹ * (a * b) := by rw [product]
      _ = b := by rw [← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
  rcases O.mem_nonunits_iff_or.mp nonunit with zero | absent
  · exact nonzero zero
  · apply absent
    simpa only [inverse] using inside

end PEqualNP.Outside.L_gct_168

theorem PEqualNP.Outside.L_gct_168 :
    ∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O) := by
  intro K fieldK O a b c prod claim
  by_contra! h
  obtain ⟨ha, hb, hc⟩ := h
  rcases claim with first | second | third
  · exact PEqualNP.Outside.L_gct_168.not_nonunit O (by simpa only [mul_assoc] using prod) (O.mul_mem b c hb hc) first
  · have eq : b * (a * c) = 1 := by calc
      _ = a * b * c := by ring
      _ = 1 := prod
    exact PEqualNP.Outside.L_gct_168.not_nonunit O eq (O.mul_mem a c ha hc) second
  · have eq : c * (a * b) = 1 := by calc
      _ = a * b * c := by ring
      _ = 1 := prod
    exact PEqualNP.Outside.L_gct_168.not_nonunit O eq (O.mul_mem a b ha hb) third
