import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

theorem OG.Sd3fe2f1656c0c2b34e1235032fe421c1 : ∀ (n d : ℕ) (A : Finset (Fin n → Bool)) (w : (Fin n → Bool) → ℚ) (j : Fin n), (∀ S : Finset (Fin n), S.card ≤ d + 1 → Finset.sum (A.filter (fun x ↦ ∀ i : Fin n, i ∈ S → x i = true)) w = 0) → (∀ S : Finset (Fin n), S.card ≤ d → Finset.sum ((A.filter (fun x ↦ x j = false)).filter (fun x ↦ ∀ i : Fin n, i ∈ S → x i = true)) w = 0) := by
  intro n d A w j van S hs
  have size := Finset.card_insert_le j S
  have h := van S (by omega)
  have hj := van (insert j S) (by omega)
  let B := A.filter (fun x ↦ ∀ i : Fin n, i ∈ S → x i = true)
  have ht : B.filter (fun x ↦ x j = true) =
      A.filter (fun x ↦ ∀ i : Fin n, i ∈ insert j S → x i = true) := by
    ext x
    simp [B, and_assoc, and_left_comm, and_comm]
  have hf : (A.filter (fun x ↦ x j = false)).filter
        (fun x ↦ ∀ i : Fin n, i ∈ S → x i = true) =
      B.filter (fun x ↦ ¬ x j = true) := by
    ext x
    simp [B, and_assoc, and_left_comm, and_comm]
  change Finset.sum B w = 0 at h
  rw [← Finset.sum_filter_add_sum_filter_not B (fun x ↦ x j = true), ht, hj, zero_add] at h
  rw [hf]
  exact h
