import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem OG.S10f73e3123156f19bc3a47172e57bd7a : ∀ (r : ℕ) (P : ℕ → Bool), 2 ^ ((Finset.range (r+1)).filter (fun i => P i = true)).card = (2 : ℕ) ^ ((Finset.range r).filter (fun i => P i = true)).card * (if P r = true then 2 else 1) := by
  intro r P
  rw [Finset.range_add_one, Finset.filter_insert]
  have fresh : r ∉ (Finset.range r).filter (fun i => P i = true) := by simp
  by_cases e : P r = true
  · rw [if_pos e, if_pos e, Finset.card_insert_of_notMem fresh, Nat.pow_succ]
  · rw [if_neg e, if_neg e, Nat.mul_one]
