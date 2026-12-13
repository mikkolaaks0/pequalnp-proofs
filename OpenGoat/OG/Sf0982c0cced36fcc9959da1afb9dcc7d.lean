import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.Sf0982c0cced36fcc9959da1afb9dcc7d : ∀ (n N k : ℕ) (F : Finset (Fin n)) (R : Fin k → Fin n → Fin 65536) (A : Fin n → Fin 65536), (∀ i j, i ≠ j → 13 ≤ (F.filter fun t => R i t ≠ R j t).card) → N ≤ (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 31).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 7).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card = 0).card → F.card ≤ 49 → k + 49 ≤ N → F.card = 49 ∧ N ≤ k + 56 := by
  intro n N k F R A sep cap small large
  let S := fun j : Fin k => F.filter fun t => A t ≠ R j t
  let L := Finset.univ.filter fun j => (S j).card ≤ 7
  let Z := Finset.univ.filter fun j => (S j).card = 0
  have high : N ≤ k + L.card + Z.card := by
    have q := Finset.card_le_univ (Finset.univ.filter fun j => (S j).card ≤ 31)
    rw [Fintype.card_fin] at q
    exact cap.trans (Nat.add_le_add_right (Nat.add_le_add_right q _) _)
  have size (i) (hi : i ∈ L) : (S i).card ≤ 7 := (Finset.mem_filter.mp hi).2
  have pair (i j) (ne : i ≠ j) : 13 ≤ (S i ∪ S j).card := by
    apply (sep i j ne).trans
    apply Finset.card_le_card
    intro t ht
    obtain ⟨ft,hn⟩ := Finset.mem_filter.mp ht
    by_cases h : A t = R i t
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨ft,fun he => hn (h.symm.trans he)⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨ft,h⟩))
  have sub : Z ⊆ L := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have many : 2 ≤ L.card := by have := Finset.card_le_card sub; omega
  have two (i) (hi : i ∈ L) : ∃ j ∈ L, i ≠ j := by
    by_contra no
    have s : L ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hn
      exact no ⟨j,hj,Ne.symm hn⟩
    have := Finset.card_le_card s
    rw [Finset.card_singleton] at this
    omega
  have low (i) (hi : i ∈ L) : 6 ≤ (S i).card := by
    obtain ⟨j,hj,hn⟩ := two i hi
    have h := (pair i j hn).trans (Finset.card_union_le _ _)
    have := size j hj
    omega
  have empty : Z = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    have u := low i (sub h)
    have v := (Finset.mem_filter.mp h).2
    omega
  rw [empty,Finset.card_empty,Nat.add_zero] at high
  have totals : 7 * L.card ≤ (∑ i ∈ L, (S i).card) + 1 := by
    obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image L (fun i => (S i).card)
      (Finset.card_pos.mp (by omega))
    have full (j) (hj : j ∈ L.erase p) : 7 ≤ (S j).card := by
      have ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      have a := (pair j p ne).trans (Finset.card_union_le _ _)
      have := hmin j mem
      omega
    have tot := Finset.sum_le_sum full
    rw [Finset.sum_const_nat (m := 7) (fun _ _ => rfl),Finset.card_erase_of_mem hp] at tot
    have a := low p hp
    rw [← Finset.add_sum_erase L (fun i => (S i).card) hp]
    omega
  let G := fun t => L.filter (fun i => t ∈ S i)
  have degree (t) (ht : t ∈ F) : 6 * (G t).card ≤ F.card - 1 ∨ (G t).card ≤ 1 := by
    by_cases d : (G t).card ≤ 1
    · exact .inr d
    left
    have join (i j) (hi : i ∈ G t) (hj : j ∈ G t) (ne : i ≠ j) :
        (S i).card = 7 ∧ S i ∩ S j = {t} := by
      obtain ⟨hi,ti⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,tj⟩ := Finset.mem_filter.mp hj
      have a := size i hi
      have b := size j hj
      have u := pair i j ne
      have q := Finset.card_union_add_card_inter (S i) (S j)
      have st : ({t} : Finset (Fin n)) ⊆ S i ∩ S j := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨ti,tj⟩)
      have ls := Finset.card_le_card st
      rw [Finset.card_singleton] at ls
      exact ⟨by omega,(Finset.eq_of_subset_of_card_le st (by rw [Finset.card_singleton]; omega)).symm⟩
    have eq (i) (hi : i ∈ G t) : ((S i).erase t).card = 6 := by
      have m := Finset.card_erase_of_mem hi
      have pos : 0 < ((G t).erase i).card := by omega
      obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
      have ⟨ne,hj⟩ := Finset.mem_erase.mp hj
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2, (join i j hi hj (Ne.symm ne)).1]
    have dis : Set.PairwiseDisjoint (↑(G t) : Set (Fin k)) (fun i => (S i).erase t) := by
      intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
      have h := Finset.mem_inter.mpr ⟨hx,(Finset.mem_erase.mp hy).2⟩
      rw [(join i j hi hj ne).2,Finset.mem_singleton] at h
      exact hn h
    have s : (G t).biUnion (fun i => (S i).erase t) ⊆ F.erase t := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨ne,(Finset.mem_filter.mp hx).1⟩
    have count := Finset.card_le_card s
    rw [Finset.card_biUnion dis, Finset.sum_const_nat eq, Finset.card_erase_of_mem ht] at count
    omega
  have tally : (∑ i ∈ L, (S i).card) = ∑ t ∈ F, (G t).card := by
    have row (i) : (S i).card = ∑ t ∈ F, if t ∈ S i then 1 else 0 := by
      have e : F.filter (fun t => t ∈ S i) = S i :=
        Finset.ext fun x => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
      rw [← Finset.sum_filter,e,Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ L) => row i), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_filter,Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one]
  rw [tally] at totals
  have jump : F.card = 49 := by
    by_contra other
    have bound (t) (ht : t ∈ F) : (G t).card ≤ 7 := by have := degree t ht; omega
    have h := Finset.sum_le_sum bound
    rw [Finset.sum_const_nat (m := 7) (fun _ _ => rfl)] at h
    omega
  have bound (t) (ht : t ∈ F) : (G t).card ≤ 8 := by have := degree t ht; omega
  have h := Finset.sum_le_sum bound
  rw [Finset.sum_const_nat (m := 8) (fun _ _ => rfl)] at h
  exact ⟨jump,by omega⟩
