import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Push

theorem OG.S59c570c6f255e7ac21e4e8067ba8c414 : ∀ (F : Type) [Field F] (n k : ℕ) (x c : (Fin n → Bool)) (h : F), h + h = 1 → ¬ (∀ i : Fin n, k ≤ i.val → x i = c i) → (∏ i : Fin n, (if x i = true then (fun i : Fin n => if i.val < k then h else if c i = true then (1 : F) else 0) i else 1 - (fun i : Fin n => if i.val < k then h else if c i = true then (1 : F) else 0) i)) = 0 := by
  intro F inst n k x c h _ mismatch
  push Not at mismatch
  obtain ⟨i, hi, hdiff⟩ := mismatch
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have he : ¬ i.val < k := Nat.not_lt_of_le hi
  cases hx : x i <;> cases hc : c i <;> simp [hx, hc, he] at hdiff ⊢
