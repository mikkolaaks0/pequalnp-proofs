import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

theorem OG.Saefeb0e6401de2b820e9ba832a5e9708 : ∀ (n : ℕ) (w : Finset (Fin n) → ℕ), (∀ U : Finset (Fin n), U.card ≤ 1 → w U = 0) → (∀ S : Finset (Fin n), 3 < S.card → (∑ i ∈ S, (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ (S.filter (fun j => j ≠ i))), w U)) ≤ (S.card - 2) * (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ S), w U)) → ∀ d : ℕ, (∀ T : Finset (Fin n), T.card = 3 → 2*d ≤ (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ T), w U)) → ∀ S : Finset (Fin n), 3 ≤ S.card → S.card * (S.card - 1) * d ≤ 3 * (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ S), w U) := by
  intro n w _small del d triple
  let W := fun S : Finset (Fin n) => ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ S), w U
  have loop (r : ℕ) : ∀ S : Finset (Fin n), S.card ≤ r → 3 ≤ S.card →
      S.card * (S.card-1) * d ≤ 3 * W S := by
    induction r with
    | zero => intro S hs hi; omega
    | succ r ih =>
      intro S hs hi
      by_cases eq : S.card = 3
      · have lb : 2*d ≤ W S := triple S eq
        rw [eq]
        omega
      have gt : 3 < S.card := by omega
      let F := fun i => S.filter (fun j => j ≠ i)
      have card (i) (hi : i ∈ S) : (F i).card = S.card - 1 := by
        have h : F i = S.erase i := by ext j; simp [F, and_comm]
        rw [h,Finset.card_erase_of_mem hi]
      have localBound (i) (hi : i ∈ S) :
          (S.card-1) * (S.card-2) * d ≤ 3 * W (F i) := by
        have c := card i hi
        have h := ih (F i) (by omega) (by omega)
        rw [c,show S.card-1-1 = S.card-2 by omega] at h
        exact h
      have sum := Finset.sum_le_sum localBound
      rw [Finset.sum_const_nat (m := (S.card-1)*(S.card-2)*d) (fun _ _ => rfl),← Finset.mul_sum] at sum
      have drop : (∑ i ∈ S, W (F i)) ≤ (S.card - 2) * W S := del S gt
      apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card-2 by omega)
      calc
        _ = S.card * ((S.card-1)*(S.card-2)*d) := by ac_rfl
        _ ≤ 3 * (∑ i ∈ S, W (F i)) := sum
        _ ≤ 3 * ((S.card - 2) * W S) := Nat.mul_le_mul_left _ drop
        _ = _ := by ac_rfl
  exact fun S => loop S.card S le_rfl
