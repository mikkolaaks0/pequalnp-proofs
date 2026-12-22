import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card

namespace PeakGain
open Finset

/-- A price vector may depend on the block of largest gain. Erase
    a single occurrence of that block from the proposed eleven
    positions. No ordering or distinctness hypotheses are required. -/
theorem exclude_peak {I R P : Type} [DecidableEq P]
    (s : Finset I) (need : I → ℕ) (supply : R → I → ℕ)
    (allowed : R → Prop) (gain : R → ℕ) (g M : ℕ)
    (cert : ∀ t, allowed t → gain t = g →
      ∃ p : I → ℕ, 10 * M < ∑ i ∈ s, (need i - supply t i) * p i ∧
        ∀ w, allowed w → gain w ≤ g → (∑ i ∈ s, supply w i * p i) ≤ M)
    (u : Finset P) (r : P → R) (size : u.card = 11)
    (ok : ∀ j ∈ u, allowed (r j))
    (cover : ∀ i ∈ s, need i ≤ ∑ j ∈ u, supply (r j) i) :
    u.sup (fun j => gain (r j)) ≠ g := by
  intro peak
  have hn : u.Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj,best⟩ := exists_max_image u (fun k => gain (r k)) hn
  have eq : gain (r j) = g := by
    rw [← peak]
    exact le_antisymm (le_sup (f := fun k => gain (r k)) hj) (Finset.sup_le best)
  obtain ⟨p,expensive,cheap⟩ := cert (r j) (ok j hj) eq
  have count : (u.erase j).card = 10 := by
    rw [card_erase_of_mem hj, size]
  apply Nat.not_le_of_lt expensive
  calc
    (∑ i ∈ s, (need i - supply (r j) i) * p i)
        ≤ ∑ i ∈ s, (∑ k ∈ u.erase j, supply (r k) i) * p i := by
      apply sum_le_sum
      intro i hi
      have h := cover i hi
      rw [← add_sum_erase _ _ hj] at h
      exact Nat.mul_le_mul_right _ (by omega)
    _ = ∑ k ∈ u.erase j, ∑ i ∈ s, supply (r k) i * p i := by
      simp_rw [sum_mul]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ u.erase j, M := by
      apply sum_le_sum
      intro k hk
      have hku := mem_of_mem_erase hk
      exact cheap _ (ok k hku) (le_trans (best k hku) eq.le)
    _ = 10 * M := by simp [count]

/-- These five hypotheses express the partition used by the
    independently checked files J, AG, I, AU and K. -/
theorem assemble {I : Type} (x y z : I) (P : Finset I → Finset I → Prop)
    (s t : Finset I) (range : s.card ≤ 2 ∨ 6 ≤ s.card)
    (j : x ∈ t → P s t)
    (ag : x ∉ t → y ∈ t → P s t)
    (i : x ∉ t → y ∉ t → z ∉ t → P s t)
    (au : s.card ≤ 2 → x ∉ t → y ∉ t → z ∈ t → P s t)
    (k : 6 ≤ s.card → x ∉ t → y ∉ t → z ∈ t → P s t) : P s t := by
  by_cases hx : x ∈ t
  · exact j hx
  by_cases hy : y ∈ t
  · exact ag hx hy
  by_cases hz : z ∈ t
  · exact range.elim (fun h => au h hx hy hz) (fun h => k h hx hy hz)
  · exact i hx hy hz

end PeakGain
