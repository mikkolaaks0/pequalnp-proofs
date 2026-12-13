import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

theorem OG.S62fc7a11d27c104bbc4be5c158b5548b : ∀ (n m : ℕ) (A : ℕ → Fin n → Fin n → ZMod 2) (x : ℕ → Fin n → ZMod 2) (k : ℕ → Fin n), (∀ t, t < m → ∀ j, A t (k t) j = 0) → (∀ t, t < m → ∀ r j, A (t+1) r j = if r = k t then x t j else A t r j) → (∑ r : Fin n, if A m r = 0 then (1 : ℕ) else 0) + (∑ t : Fin m, if x t.val = 0 then (0 : ℕ) else 1) = ∑ r : Fin n, if A 0 r = 0 then (1 : ℕ) else 0 := by
  intro n m A x k vacant update
  let empty (t : ℕ) (r : Fin n) : ℕ := if A t r = 0 then 1 else 0
  let cost (t : ℕ) : ℕ := if x t = 0 then 0 else 1
  have step (t : ℕ) (ht : t < m) :
      (∑ r, empty (t+1) r) + cost t = ∑ r, empty t r := by
    have single : (∑ r : Fin n, if r = k t then cost t else 0) = cost t := by simp
    rw [← single, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro r _
    by_cases h : r = k t
    · subst r
      have e : A t (k t) = 0 := funext (vacant t ht)
      have val : A (t+1) (k t) = x t := by
        funext j
        simp [update t ht]
      by_cases z : x t = 0 <;> simp [empty, cost, e, val, z]
    · have eq : A (t+1) r = A t r := by
        funext j
        simp [update t ht, h]
      simp [empty, eq, h]
  have count (s : ℕ) (hs : s ≤ m) :
      (∑ r, empty s r) + (∑ t : Fin s, cost t.val) = ∑ r, empty 0 r := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ r, empty (s+1) r) + ((∑ t : Fin s, cost t.val) + cost s) = _
      rw [Nat.add_comm (∑ t : Fin s, cost t.val), ← Nat.add_assoc, step s hs]
      exact ih (by omega)
  exact count m le_rfl
