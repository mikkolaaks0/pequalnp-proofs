import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Push

theorem OG.S1ca5cf48a233d35100274d92a155e0ce : ∀ (F : Type) [Field F] (n k : ℕ) (A : (Fin n → Bool) → Bool) (c : (Fin n → Bool)) (h : F), h + h = 1 → k ≤ n → (∀ j : ℕ, 0 < j → j ≤ 2 ^ k → (j : F) ≠ 0) → ((∑ x : (Fin n → Bool), (if A x = true then (1 : F) else 0) * (∏ i : Fin n, (if x i = true then (fun i : Fin n => if i.val < k then h else if c i = true then (1 : F) else 0) i else 1 - (fun i : Fin n => if i.val < k then h else if c i = true then (1 : F) else 0) i))) ≠ 0 ↔ (∃ x : (Fin n → Bool), A x = true ∧ (∀ i : Fin n, k ≤ i.val → x i = c i))) := by
  intro F inst n k A c h half hk nozero
  classical
  have hn : h ≠ 0 := by
    intro e
    simp [e] at half
  have complement : 1 - h = h := sub_eq_iff_eq_add.mpr half.symm
  let matchBits (x : Fin n → Bool) := ∀ i : Fin n, k ≤ i.val → x i = c i
  let S := Finset.univ.filter (fun x => A x = true ∧ matchBits x)
  let W := ∏ i : Fin n, (if i.val < k then h else 1)
  have nonzero : W ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split
    · exact hn
    · exact one_ne_zero
  -- Two matching rows are identical if their first k bits agree.
  let start (x : Fin n → Bool) := fun j : Fin k => x (Fin.castLE hk j)
  have cap : S.card ≤ 2^k := by
    have le : S.card ≤ (Finset.univ : Finset (Fin k → Bool)).card := by
      apply Finset.card_le_card_of_injOn start
      · intro x _
        exact Finset.mem_univ _
      · intro x hx y hy e
        have mx := (Finset.mem_filter.mp hx).2.2
        have my := (Finset.mem_filter.mp hy).2.2
        funext i
        by_cases hi : i.val < k
        · exact congrFun e ⟨i.val, hi⟩
        · exact (mx i (Nat.le_of_not_gt hi)).trans (my i (Nat.le_of_not_gt hi)).symm
    simpa using le
  let z (i : Fin n) : F := if i.val < k then h else if c i then 1 else 0
  let weight (x : Fin n → Bool) := ∏ i : Fin n, (if x i then z i else 1 - z i)
  have total : (∑ x : Fin n → Bool, (if A x then (1 : F) else 0) * weight x)
      = (S.card : F) * W := by
    have count : (S.card : F) * W = ∑ _x ∈ S, W := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [count]
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases row : A x = true
    · by_cases suffix : matchBits x
      · simp only [row, suffix, if_true, and_self, one_mul]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i.val < k
        · simp [z, hi, complement]
        · rw [suffix i (Nat.le_of_not_gt hi)]
          cases e : c i <;> simp [z, hi, e]
      · have dead : weight x = 0 := by
          unfold matchBits at suffix
          push Not at suffix
          obtain ⟨i, hi, diff⟩ := suffix
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hx : x i <;> cases hc : c i <;>
            simp [z, hx, hc, Nat.not_lt_of_le hi] at diff ⊢
        simp [suffix, dead]
    · simp [row]
  change (∑ x, (if A x then (1 : F) else 0) * weight x) ≠ 0 ↔
    ∃ x, A x = true ∧ matchBits x
  rw [total]
  have iff : S.Nonempty ↔ ∃ x, A x = true ∧ matchBits x := by
    simp [S, Finset.Nonempty]
  rw [← iff, ← Finset.card_pos]
  constructor
  · intro neq
    by_contra none
    have emp : S.card = 0 := Nat.eq_zero_of_not_pos none
    simp [emp] at neq
  · intro many
    exact mul_ne_zero (nozero S.card many cap) nonzero
