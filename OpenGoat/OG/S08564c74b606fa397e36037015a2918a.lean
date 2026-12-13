import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem OG.S08564c74b606fa397e36037015a2918a : ∀ (n k T : ℕ) (hit : Fin T → (Fin n → Bool) → Bool), k ≤ n → T ≤ 2 ^ (n - k) → (∀ j, (∑ x : (Fin n → Bool), if hit j x then (1 : ℕ) else 0) ≤ 2 ^ k) → (∀ x, ∃ j, hit j x = true) → ∀ x, ∃! j, hit j x = true := by
  intro n k T hit hk size budget covers
  let S (x : Fin n → Bool) := Finset.univ.filter (fun j => hit j x = true)
  have lower (x : Fin n → Bool) : 1 ≤ (S x).card := by
    obtain ⟨j,hj⟩ := covers x
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have cap : (∑ x, (S x).card) ≤ ∑ _x : Fin n → Bool, (1 : ℕ) := by
    calc
      _ = ∑ j, ∑ x, if hit j x then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter]
        simp [S]
      _ ≤ ∑ _j : Fin T, (2:ℕ)^k := Finset.sum_le_sum fun j _ => budget j
      _ = T*2^k := by simp
      _ ≤ 2^(n-k)*2^k := Nat.mul_le_mul_right _ size
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]; simp
  intro x
  have card : (S x).card = 1 := by
    by_contra h
    have more := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun _ : Fin n → Bool => (1 : ℕ)) (g := fun y => (S y).card)
      (fun y _ => lower y) ⟨x,Finset.mem_univ _,by have := lower x; omega⟩
    exact (not_lt_of_ge cap) more
  obtain ⟨j,eq⟩ := Finset.card_eq_one.mp card
  have one (k : Fin T) : hit k x = true ↔ k = j := by
    have e : k ∈ S x ↔ k = j := by rw [eq]; simp
    simpa [S] using e
  exact ⟨j,(one j).mpr rfl,fun k h => (one k).mp h⟩
