import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

private theorem packingCapacity : ∀ r : ℕ, 33 ≤ r → (∀ B : Fin r → Finset (Fin 43), (∀ i, (B i).card = 7) → (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) → False) → ∀ (n N k : ℕ) (F : Finset (Fin n)) (R : Fin k → Fin n → Fin 65536) (A : Fin n → Fin 65536), (∀ i j, i ≠ j → 13 ≤ (F.filter fun t => R i t ≠ R j t).card) → N ≤ (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 31).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 7).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card = 0).card → F.card = 43 → N < k + r := by
  intro r base exclude n N k F R A sep cap sizeF
  by_contra fail
  have large : k + r ≤ N := Nat.le_of_not_gt fail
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
  have full (b) (hb : b ∈ L) : (S b).card = 7 := by
    by_contra bad
    have six : (S b).card = 6 := by have := size b hb; have := low b hb; omega
    have apart (i) (hi : i ∈ L) (ine : i ≠ b) (x) (hx : x ∈ S i) : x ∉ S b := by
      intro hx'
      have q := Finset.card_union_add_card_inter (S i) (S b)
      have := Finset.card_pos.mpr (show (S i ∩ S b).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩)
      have u := pair i b ine
      have := size i hi
      omega
    have sb : S b ⊆ F := Finset.filter_subset _ _
    have degree (t) (ht : t ∈ F) : (G t).card + (if t ∈ S b then 5 else 0) ≤ 6 := by
      by_cases tb : t ∈ S b
      · have only : G t ⊆ ({b} : Finset (Fin k)) := by
          intro i hi
          obtain ⟨hi,ti⟩ := Finset.mem_filter.mp hi
          rw [Finset.mem_singleton]
          by_contra ne
          exact apart i hi ne _ ti tb
        have := Finset.card_le_card only
        rw [Finset.card_singleton] at this
        rw [ite_eq_left tb]
        omega
      rw [ite_eq_right tb]
      by_cases d : (G t).card ≤ 1
      · omega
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
      have s : (G t).biUnion (fun i => (S i).erase t) ⊆ (F \ S b).erase t := by
        intro x hx
        obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨hi,ti⟩ := Finset.mem_filter.mp hi
        have ine : i ≠ b := by intro e; subst i; exact tb ti
        exact Finset.mem_erase.mpr ⟨ne,Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp hx).1,apart i hi ine x hx⟩⟩
      have count := Finset.card_le_card s
      rw [Finset.card_biUnion dis, Finset.sum_const_nat eq,
        Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨ht,tb⟩),Finset.card_sdiff_of_subset sb] at count
      omega
    have h := Finset.sum_le_sum degree
    have reduced : F.filter (fun t => t ∈ S b) = S b :=
      Finset.ext fun x => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨sb h,h⟩⟩
    rw [Finset.sum_add_distrib,← Finset.sum_filter,reduced,Finset.sum_const_nat (m := 5) (fun _ _ => rfl),
      Finset.sum_const_nat (m := 6) (fun _ _ => rfl)] at h
    omega
  have enough : r ≤ L.card := by omega
  let pick : Fin r → (↑L : Type) := fun i =>
    (Fintype.equivFin (↑L : Type)).symm (Fin.castLE (by simpa using enough) i)
  let g : Fin r → Fin k := fun i => (pick i).val
  have gl (i) : g i ∈ L := (pick i).property
  have gi : Function.Injective g := by
    intro i j h
    have q : pick i = pick j := Subtype.ext h
    have e := (Fintype.equivFin (↑L : Type)).symm.injective q
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card (↑L : Type)) => z.val) e)
  let e : Fin 43 ≃ (↑F : Type) := (Fintype.equivFinOfCardEq (α := (↑F : Type)) (by simpa using sizeF)).symm
  let t := fun i => (e i).val
  have ti : Function.Injective t := fun _ _ h => e.injective (Subtype.ext h)
  let B := fun i => Finset.univ.filter fun x => t x ∈ S (g i)
  have im (i) : (B i).image t = S (g i) := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hz).2
    · intro h
      obtain ⟨z,hz⟩ := e.surjective ⟨x,(Finset.mem_filter.mp h).1⟩
      have tx : t z = x := congrArg Subtype.val hz
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tx.symm ▸ h⟩,tx⟩
  apply exclude B
  · intro i
    rw [← Finset.card_image_of_injective _ ti,im,full _ (gl _)]
  · intro i j ne
    have c := Finset.card_union_add_card_inter (S (g i)) (S (g j))
    have u := pair _ _ (gi.ne ne)
    have h1 := full _ (gl i)
    have h2 := full _ (gl j)
    have inc : ((B i).filter (fun x => x ∈ B j)).image t ⊆ S (g i) ∩ S (g j) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hz,hw⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz).2,(Finset.mem_filter.mp hw).2⟩
    have h := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ ti] at h
    omega

theorem OG.Sb7101626e0b9c3918badaaea24707cb4 : (∀ B : Fin 42 → Finset (Fin 43), (∀ i, (B i).card = 7) → (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) → False) → ∀ (n N k : ℕ) (F : Finset (Fin n)) (R : Fin k → Fin n → Fin 65536) (A : Fin n → Fin 65536), (∀ i j, i ≠ j → 13 ≤ (F.filter fun t => R i t ≠ R j t).card) → N ≤ (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 31).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 7).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card = 0).card → F.card = 43 → N ≤ k + 41 := by
  intro exclude n N k F R A sep cap size
  have h := packingCapacity 42 (by decide) exclude n N k F R A sep cap size
  omega
