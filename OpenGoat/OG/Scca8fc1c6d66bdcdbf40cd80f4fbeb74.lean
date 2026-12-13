import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push

theorem OG.Scca8fc1c6d66bdcdbf40cd80f4fbeb74 : ∀ (n N k : ℕ) (F : Finset (Fin n)) (X : Fin N → Fin n → Fin 65536) (R : Fin k → Fin n → Fin 65536) (A : Fin n → Fin 65536), F.card + 48 = n → (∀ w, ∀ t ∈ F, X w t = A t) → (∀ u v, u ≠ v → (Finset.univ.filter fun t => t ∉ F ∧ X u t = X v t).card ≤ 1) → (∀ w, ∃ j, (Finset.univ.filter fun t => X w t ≠ R j t).card < 32) → (∀ i j, i ≠ j → 15 ≤ (F.filter fun t => R i t ≠ R j t).card) → N ≤ k + 2 ∧ (N = k + 2 → (∀ j, (F.filter fun t => A t ≠ R j t).card ≤ 31) ∧ ∃ j, (F.filter fun t => A t ≠ R j t).card = 0) := by
  intro n N k F X R A card fixed distinct approx sep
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
  have dist (a b) (ne : a ≠ b) : 15 ≤ (E a).card + (E b).card := by
    apply le_trans (sep a b ne)
    apply le_trans _ (Finset.card_union_le (E a) (E b))
    apply Finset.card_le_card
    intro t ht
    obtain ⟨ft,hn⟩ := Finset.mem_filter.mp ht
    by_cases h : A t = R a t
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨ft,fun he => hn (h.symm.trans he)⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨ft,h⟩))
  have pair (u v) (ne : u ≠ v) (eq : f u = f v) : (E (f u)).card ≤ 7 := by
    have m1 := fit u _ rfl
    have m2 := fit v _ eq.symm
    have h1 := joint u v ne eq
    have h2 := Finset.card_union_add_card_inter (H u) (H v)
    have h3 := Finset.card_le_card (Finset.union_subset (hsub u) (hsub v))
    omega
  by_cases inj : Function.Injective f
  · have hn := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at hn
    exact ⟨by omega,fun he => by omega⟩
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨u,v,eq,ne⟩ := inj
  let a := f u
  have au : f u = a := rfl
  have av : f v = a := eq.symm
  have small : (E a).card ≤ 7 := pair u v ne eq
  let D := Finset.univ.filter (fun w => f w = a)
  let O := Finset.univ.filter (fun w => f w ≠ a)
  have count : D.card + O.card = N := by
    unfold D O
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have oinj : Set.InjOn f (↑O : Set (Fin N)) := by
    intro b hb c _ e
    by_contra hn
    have lt := pair b c hn e
    have hi := dist (f b) a (Finset.mem_filter.mp hb).2
    omega
  let J := insert a (O.image f)
  have ja : a ∉ O.image f := by
    intro h
    obtain ⟨b,hb,ee⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hb).2 ee
  have cj : J.card = O.card + 1 := by
    unfold J
    rw [Finset.card_insert_of_notMem ja, Finset.card_image_of_injOn oinj]
  have jk : J.card ≤ k := by simpa using Finset.card_le_univ J
  have du : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,au⟩
  have dv : v ∈ D.erase u := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,av⟩⟩
  by_cases few : D.card ≤ 2
  · exact ⟨by omega,fun he => by omega⟩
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
  refine ⟨by omega,fun sat => ⟨?_,a,zero⟩⟩
  have top : J = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ, Fintype.card_fin]; omega)
  intro j
  have hj : j ∈ J := by rw [top]; exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hj with h|h
  · subst j; exact small.trans (by decide)
  · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
    exact acceptable w
