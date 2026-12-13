import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity
import Mathlib.Data.Finset.Card

/- The membership condition filters the proposed rows by the given
   labels. It does not force any of the negative examples to be present.
   With the labeling constantly true, only the all-ones row remains.
   This refutes the proposed converse, independently of circuit semantics. -/
theorem OG.S7b7625f2cd7e7988eb2c30678457d002 : ¬ (open PEqualNP.MetaComplexity in
∀ (n : ℕ), 2 ≤ n → ∀ (S : Finset (Fin n → Bool)) (b : (Fin n → Bool) → Bool),
  let fits := fun T : Finset (Fin n → Bool) => ∃ f, HasCircuitSize n f 0 ∧ ∀ x ∈ T, f x = b x
  let minimal := ¬ fits S ∧ ∀ x ∈ S, fits (S.erase x)
  (minimal → S.card ≤ n + 1) ∧
  ((minimal ∧ S.card = n + 1) ↔
    ∀ x, x ∈ S ↔ (x = (fun _ => true) ∧ b x = true) ∨
      ((∃ i : Fin n, x = fun j => if j = i then true else false) ∧ b x = false))) := by
  intro h
  have equiv := (h 2 (by decide) {fun _ => true} (fun _ => true)).2
  have bad := (equiv.mpr (by intro x; simp)).2
  simp at bad
