import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

theorem OG.Sd80d740e753fb83414b950b3af58f1d3 : ∀ (m n : ℕ) (C : Fin m → Finset (Fin n)) (J : Finset (Fin m)), let d := fun v : Fin n => (J.filter (fun i => v ∈ C i)).card; let N := J.biUnion C; let O := N.filter (fun v => Odd (d v)); (∀ i ∈ J, (C i).card ≤ 3) → 2 * N.card + 2 * (N.filter (fun v => 3 ≤ d v)).card + (J.filter (fun i => (C i).card ≤ 2)).card ≤ 3 * J.card + O.card := by
  intro m n C J d N O cap
  have tally : (∑ v ∈ N, d v) = ∑ i ∈ J, (C i).card := by
    have lhs (v) : d v = ∑ i ∈ J, if v ∈ C i then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
    rw [Finset.sum_congr rfl (fun v (_ : v ∈ N) => lhs v),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have eq : N.filter (fun v => v ∈ C i) = C i := by
      ext v
      exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
    rw [← Finset.sum_filter,eq, Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
  have odd (v) (hv : v ∈ N) :
      2 + (if 3 ≤ d v then 2 else 0) ≤ d v + (if Odd (d v) then 1 else 0) := by
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hv
    have h : 0 < d v := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,mem⟩⟩
    simp only [Nat.odd_iff]
    split_ifs <;> omega
  have short (i) (hi : i ∈ J) : (C i).card + (if (C i).card ≤ 2 then 1 else 0) ≤ 3 := by
    have := cap i hi
    split <;> omega
  have g := Finset.sum_le_sum odd
  have h := Finset.sum_le_sum short
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,tally,← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const_nat (m := 2) (fun _ _ => rfl), Finset.sum_const_nat (m := 2) (fun _ _ => rfl),
    Finset.sum_const_nat (m := 1) (fun _ _ => rfl)] at g
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const_nat (m := 1) (fun _ _ => rfl),
    Finset.sum_const_nat (m := 3) (fun _ _ => rfl)] at h
  unfold O
  omega
