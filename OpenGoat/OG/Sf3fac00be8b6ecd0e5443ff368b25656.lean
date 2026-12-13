import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.Sf3fac00be8b6ecd0e5443ff368b25656 : ∀ (α : Type) [DecidableEq α] (U : Finset α) (n : ℕ), 0 < n →
  ∀ (menu : Fin n → Finset (Finset α)) (q : α → ℕ),
  let mass := fun (p : α → ℕ) (S : Finset α) => ∑ x ∈ U ∩ S, p x
  let full := fun p : α → ℕ => ∑ x ∈ U, p x
  (∀ i : Fin n, ∀ A ∈ menu i, full q ≤ n * mass q A →
    ∃ (p : α → ℕ) (b : Fin n → ℕ),
      mass p A + (∑ j ∈ Finset.univ.erase i, b j) < full p ∧
      ∀ j : Fin n, j ≠ i → ∀ S ∈ menu j, mass p S ≤ b j) →
  ¬ ∃ take : Fin n → Finset α, (∀ i, take i ∈ menu i) ∧ ∀ x ∈ U, ∃ i, x ∈ take i := by
  intro α inst U n pos menu q mass full cert cover
  obtain ⟨take,valid,hit⟩ := cover
  have total (p : α → ℕ) : full p ≤ ∑ j, mass p (take j) := by
    have row (j) : mass p (take j) = ∑ x ∈ U, if x ∈ take j then p x else 0 := by
      rw [← Finset.sum_filter]
      have h : U.filter (fun x => x ∈ take j) = U ∩ take j := by ext; simp
      rw [h]
    simp_rw [row]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨i,hi⟩ := hit x hx
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => if x ∈ take j then p x else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa only [hi,ite_true] using h
  have heavy : ∃ i, full q ≤ n * mass q (take i) := by
    by_contra no
    have smaller : (∑ i, n * mass q (take i)) < (∑ _i : Fin n, full q) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,pos⟩⟩)
        (fun i _ => lt_of_not_ge (fun h => no ⟨i,h⟩))
    rw [← Finset.mul_sum,Finset.sum_const_nat (m := full q) (fun _ _ => rfl),
      Finset.card_univ,Fintype.card_fin] at smaller
    exact smaller.not_ge (Nat.mul_le_mul_left _ (total q))
  obtain ⟨i,hi⟩ := heavy
  obtain ⟨p,b,small,limit⟩ := cert i (take i) (valid i) hi
  have large := total p
  rw [← Finset.add_sum_erase _ (fun j => mass p (take j)) (Finset.mem_univ i)] at large
  exact small.not_ge (large.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun j hj =>
    limit j (Finset.mem_erase.mp hj).1 _ (valid j))) _))
