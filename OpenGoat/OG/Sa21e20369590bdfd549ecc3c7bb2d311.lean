import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.Sa21e20369590bdfd549ecc3c7bb2d311 : ∀ P : Fin 4 → Finset (Fin 14), Function.Injective P → (∀ i, (P i).card = 2) → (Finset.univ.biUnion P).card ≤ 8 ∧ ((Finset.univ.biUnion P).card = 8 ↔ ∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  intro P _inj size
  let D := fun b => (Finset.univ.filter fun i => b ∈ P i).card
  let U := Finset.univ.biUnion P
  have inside (i) (b) (h : b ∈ P i) : b ∈ U :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have tally : (∑ b ∈ U, D b) = 8 := by
    have row (b) : D b = ∑ i, if b ∈ P i then 1 else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one]
    simp_rw [row]
    rw [Finset.sum_comm]
    have count (i) : (∑ b ∈ U, if b ∈ P i then 1 else 0) = 2 := by
      have eq : U.filter (fun b => b ∈ P i) = P i := by
        ext b
        exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨inside i b h,h⟩⟩
      rw [← Finset.sum_filter,eq,Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one,size]
    rw [Finset.sum_const_nat (m := 2) (fun i _ => count i),Finset.card_univ,Fintype.card_fin]
  have pos (b) (hb : b ∈ U) : 1 ≤ D b := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have upper := Finset.sum_le_sum pos
  rw [Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one,tally] at upper
  refine ⟨upper,?_,?_⟩
  · intro eq i j ne
    apply Finset.disjoint_left.mpr
    intro b hi hj
    have mem := inside i b hi
    have high : 2 ≤ D b := by
      have sub : ({i,j} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun k => b ∈ P k) := by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl <;> simp [hi,hj]
      have h := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem (by simpa using ne),Finset.card_singleton] at h
      exact h
    have lo := Finset.sum_le_sum (s := U.erase b) (fun x hx => pos x (Finset.mem_erase.mp hx).2)
    rw [Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one,Finset.card_erase_of_mem mem] at lo
    rw [← Finset.add_sum_erase U D mem] at tally
    change U.card = 8 at eq
    omega
  · intro dis
    have h : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) P :=
      fun i _ j _ ne => dis i j ne
    rw [Finset.card_biUnion h,Finset.sum_const_nat (m := 2) (fun i _ => size i)]
    rfl
