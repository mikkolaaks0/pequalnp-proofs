import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.S2203a9aae2521dc69dac611a61dd6b25 : ∀ P : Fin 4 → Finset (Fin 14), Function.Injective P → (∀ i, (P i).card = 2) → let D := fun b : Fin 14 => (Finset.univ.filter fun i => b ∈ P i).card; (∀ i, ∃ b ∈ P i, D b = 1) → 5 ≤ (Finset.univ.biUnion P).card := by
  intro P _inj size D priv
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
  let f := fun i => Classical.choose (priv i)
  have spec (i) : f i ∈ P i ∧ D (f i) = 1 := Classical.choose_spec (priv i)
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (spec j).2
    have q (k) (hk : f j ∈ P k) : k = b := by
      have mem : k ∈ Finset.univ.filter (fun l => f j ∈ P l) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      rw [hb] at mem
      exact Finset.mem_singleton.mp mem
    exact (q i (eq ▸ (spec i).1)).trans (q j (spec j).1).symm
  have many : 4 ≤ (U.filter (fun b => D b = 1)).card := by
    have sub : Finset.univ.image f ⊆ U.filter (fun b => D b = 1) := by
      intro b h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨inside i _ (spec i).1, (spec i).2⟩
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at c
    exact c
  have localBound (b) (_ : b ∈ U) : D b + (if D b = 1 then 3 else 0) ≤ 4 := by
    have h : D b ≤ 4 := by
      have a := Finset.card_le_univ (Finset.univ.filter fun i => b ∈ P i)
      rw [Fintype.card_fin] at a
      exact a
    split <;> omega
  have total := Finset.sum_le_sum localBound
  rw [Finset.sum_add_distrib,tally,← Finset.sum_filter,
    Finset.sum_const_nat (m := 3) (fun _ _ => rfl),Finset.sum_const_nat (m := 4) (fun _ _ => rfl)] at total
  change 5 ≤ U.card
  omega
