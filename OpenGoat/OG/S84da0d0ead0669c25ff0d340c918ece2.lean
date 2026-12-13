import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem OG.S84da0d0ead0669c25ff0d340c918ece2 : ∀ (n N k : ℕ) (F : Finset (Fin n)) (X : Fin N → Fin n → Fin 65536) (R : Fin k → Fin n → Fin 65536) (A : Fin n → Fin 65536), F.card + 48 = n → (∀ w, ∀ t ∈ F, X w t = A t) → (∀ u v, u ≠ v → (Finset.univ.filter fun t => t ∉ F ∧ X u t = X v t).card ≤ 1) → (∀ w, ∃ j, (Finset.univ.filter fun t => X w t ≠ R j t).card < 32) → N ≤ (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 31).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 7).card + (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card = 0).card := by
  intro n N k F X R A card fixed distinct approx
  let f : Fin N → Fin k := fun w => Classical.choose (approx w)
  have near (w) : (Finset.univ.filter fun t => X w t ≠ R (f w) t).card < 32 :=
    Classical.choose_spec (approx w)
  let V := (Finset.univ : Finset (Fin n)) \ F
  let E := fun a => F.filter fun t => A t ≠ R a t
  let H := fun w => V.filter fun t => X w t = R (f w) t
  have v48 : V.card = 48 := by
    unfold V
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have fits (w) : (E (f w)).card + (V \ H w).card ≤ 31 := by
    have sep' : Disjoint (E (f w)) (V \ H w) := by
      apply Finset.disjoint_left.mpr
      intro t ht hv
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 (Finset.mem_filter.mp ht).1
    have sub : E (f w) ∪ (V \ H w) ⊆ Finset.univ.filter fun t => X w t ≠ R (f w) t := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp ht with h|h
      · obtain ⟨ft,no⟩ := Finset.mem_filter.mp h
        rw [fixed w t ft]
        exact no
      · obtain ⟨vt,no⟩ := Finset.mem_sdiff.mp h
        exact fun e => no (Finset.mem_filter.mpr ⟨vt,e⟩)
    have h := (Finset.card_le_card sub).trans_lt (near w)
    rw [Finset.card_union_of_disjoint sep'] at h
    omega
  have hsub (w) : H w ⊆ V := Finset.filter_subset _ _
  have fit (w a) (hw : f w = a) : 17 + (E a).card ≤ (H w).card := by
    have m := fits w
    rw [Finset.card_sdiff_of_subset (hsub w),hw] at m
    omega
  have acceptable (w) : (E (f w)).card ≤ 31 := by have := fits w; omega
  have joint (u v) (ne : u ≠ v) (eq : f u = f v) : (H u ∩ H v).card ≤ 1 := by
    apply le_trans _ (distinct u v ne)
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp ht
    have q := (Finset.mem_filter.mp hu).2
    rw [eq] at q
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2,q.trans (Finset.mem_filter.mp hv).2.symm⟩
  have pair (u v) (ne : u ≠ v) (eq : f u = f v) : (E (f u)).card ≤ 7 := by
    have m1 := fit u _ rfl
    have m2 := fit v _ eq.symm
    have h1 := joint u v ne eq
    have h2 := Finset.card_union_add_card_inter (H u) (H v)
    have h3 := Finset.card_le_card (Finset.union_subset (hsub u) (hsub v))
    omega
  let fibre := fun a => Finset.univ.filter fun w => f w = a
  have limit (a) : (fibre a).card ≤ (if (E a).card ≤ 31 then 1 else 0) +
      (if (E a).card ≤ 7 then 1 else 0) + (if (E a).card = 0 then 1 else 0) := by
    let D := fibre a
    change D.card ≤ _
    by_cases empty : D.card = 0
    · omega
    obtain ⟨u,du⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    have au : f u = a := (Finset.mem_filter.mp du).2
    have d1 := acceptable u
    rw [au] at d1
    rw [ite_eq_left d1]
    by_cases one : D.card ≤ 1
    · omega
    have more : 0 < (D.erase u).card := by rw [Finset.card_erase_of_mem du]; omega
    obtain ⟨v,dv⟩ := Finset.card_pos.mp more
    have ne := (Finset.mem_erase.mp dv).1.symm
    have av : f v = a := (Finset.mem_filter.mp (Finset.mem_erase.mp dv).2).2
    have eq := au.trans av.symm
    have small := pair u v ne eq
    rw [au] at small
    rw [ite_eq_left small]
    by_cases few : D.card ≤ 2
    · omega
    have pos : 0 < ((D.erase u).erase v).card := by
      rw [Finset.card_erase_of_mem dv,Finset.card_erase_of_mem du]
      omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
    obtain ⟨wv,wu'⟩ := Finset.mem_erase.mp hw
    obtain ⟨wu,wd⟩ := Finset.mem_erase.mp wu'
    have aw := (Finset.mem_filter.mp wd).2
    let W := H u ∪ H v ∪ H w
    have subW : W ⊆ V := Finset.union_subset (Finset.union_subset (hsub u) (hsub v)) (hsub w)
    have cw := Finset.card_le_card subW
    have triple : 48 + 3 * (E a).card ≤ W.card := by
      have m1 := fit u a au
      have m2 := fit v a av
      have m3 := fit w a aw
      have h1 := joint u v ne eq
      have h2 := joint u w wu.symm (au.trans aw.symm)
      have h3 := joint v w wv.symm (av.trans aw.symm)
      have t1 := Finset.card_union_add_card_inter (H u) (H v)
      have t2 := Finset.card_union_add_card_inter (H u ∪ H v) (H w)
      rw [Finset.union_inter_distrib_right] at t2
      have t3 := Finset.card_union_le (H u ∩ H w) (H v ∩ H w)
      unfold W
      omega
    have zero : (E a).card = 0 := by omega
    have full : W = V := Finset.eq_of_subset_of_card_le subW (by omega)
    have mx : D.card ≤ 3 := by
      by_contra no
      have more : 0 < (((D.erase u).erase v).erase w).card := by
        rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem dv,Finset.card_erase_of_mem du]
        omega
      obtain ⟨d,hd⟩ := Finset.card_pos.mp more
      obtain ⟨dw,h1⟩ := Finset.mem_erase.mp hd
      obtain ⟨dv',h2⟩ := Finset.mem_erase.mp h1
      obtain ⟨du',h3⟩ := Finset.mem_erase.mp h2
      have ad := (Finset.mem_filter.mp h3).2
      have q1 := joint u d du'.symm (au.trans ad.symm)
      have q2 := joint v d dv'.symm (av.trans ad.symm)
      have q3 := joint w d dw.symm (aw.trans ad.symm)
      have q4 := Finset.card_union_le (H u ∩ H d) (H v ∩ H d)
      have q5 := Finset.card_union_le (H u ∩ H d ∪ H v ∩ H d) (H w ∩ H d)
      have eqd : W ∩ H d = H d := by rw [full,Finset.inter_eq_right.mpr (hsub d)]
      unfold W at eqd
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right] at eqd
      rw [eqd] at q5
      have m := fit d a ad
      omega
    rw [ite_eq_left zero]
    exact mx
  have total : (∑ a, (fibre a).card) = N := by
    have row (a) : (fibre a).card = ∑ w, if f w = a then 1 else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one]
    simp_rw [row]
    rw [Finset.sum_comm]
    simp
  have ans := Finset.sum_le_sum (s := Finset.univ) (fun a _ => limit a)
  rw [total,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter,← Finset.sum_filter] at ans
  rw [Finset.sum_const_nat (m := 1) (fun _ _ => rfl),Finset.sum_const_nat (m := 1) (fun _ _ => rfl),
    Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one,Nat.mul_one,Nat.mul_one] at ans
  exact ans
