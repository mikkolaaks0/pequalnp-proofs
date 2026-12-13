import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

theorem OG.S3e91b08f9968b3f40b5873644eea02d6 : let forced := fun X : Fin 5 → Finset (Fin 3) => Finset.univ.filter (fun p : Fin 5 × Fin 3 => X p.1 = {p.2}); let live := fun (X Y : Fin 5 → Finset (Fin 3)) (d : Bool) => Finset.univ.filter (fun k => ∃ x ∈ X k, ∃ y ∈ Y k, d = false ∨ x ≠ y); ∀ X Y : Fin 5 → Finset (Fin 3), live X Y true = ∅ ↔ (forced X ∩ forced Y).card = (live X Y false).card := by
  intro forced live X Y
  let T := forced X ∩ forced Y
  have mark (p : Fin 5 × Fin 3) : p ∈ T ↔ X p.1 = {p.2} ∧ Y p.1 = {p.2} := by
    simp [T,forced]
  have one : Set.InjOn Prod.fst (↑T : Set (Fin 5 × Fin 3)) := by
    intro p hp q hq eq
    have a := ((mark p).mp hp).1
    have b := ((mark q).mp hq).1
    rw [eq,b] at a
    exact Prod.ext eq (Finset.singleton_inj.mp a).symm
  have sub : T.image Prod.fst ⊆ live X Y false := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨a,b⟩ := (mark p).mp hp
    simp [live,a,b]
  rw [show (forced X ∩ forced Y).card = (T.image Prod.fst).card from
    (Finset.card_image_of_injOn one).symm]
  constructor
  · intro empty
    have common (k) (a) (ha : a ∈ X k) (b) (hb : b ∈ Y k) : a = b := by
      by_contra hn
      have hh : k ∈ live X Y true := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,a,ha,b,hb,.inr hn⟩
      rw [empty] at hh
      exact Finset.notMem_empty _ hh
    apply congrArg Finset.card
    apply Finset.Subset.antisymm sub
    intro k hk
    obtain ⟨a,ha,b,hb,_⟩ := (Finset.mem_filter.mp hk).2
    have eq := common k a ha b hb
    subst b
    refine Finset.mem_image.mpr ⟨(k,a),(mark _).mpr ⟨?_,?_⟩,rfl⟩
    · ext t
      rw [Finset.mem_singleton]
      exact ⟨fun h => common k t h a hb,fun h => h.symm ▸ ha⟩
    · ext t
      rw [Finset.mem_singleton]
      exact ⟨fun h => (common k a ha t h).symm,fun h => h.symm ▸ hb⟩
  · intro count
    have eq := Finset.eq_of_subset_of_card_le sub count.ge
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨a,ha,b,hb,h⟩ := (Finset.mem_filter.mp hk).2
    have no := h.resolve_left (by decide)
    have mem : k ∈ live X Y false := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,a,ha,b,hb,.inl rfl⟩
    rw [← eq] at mem
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    have ⟨f,g⟩ := (mark p).mp hp
    rw [f,Finset.mem_singleton] at ha
    rw [g,Finset.mem_singleton] at hb
    exact no (ha.trans hb.symm)
