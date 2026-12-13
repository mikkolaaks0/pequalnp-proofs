import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

private theorem canonicalPivot : ∀ (n : ℕ) (x : Fin n → Bool) , (Finset.univ.filter fun i => x i = true).card = 1 → let a := fun i : Fin n => if x i = true then (1 : ZMod 2) else 0; (∀ i, x i = false → a i = 0) ∧ (∑ i, a i) = 1 ∧ (∀ j, x j = true → (∑ i, if i < j then a i else 0) = 0 ∧ (∑ i, if j < i then a i else 0) = 0) := by
  intro n x h a
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h
  have truth (i) : x i = true ↔ i = p := by
    have e : i ∈ (Finset.univ.filter fun k => x k = true) ↔ x i = true := by simp
    rw [← e,hp,Finset.mem_singleton]
  refine ⟨fun i hi => by simp [a,hi],?_,?_⟩
  · simp [a,truth]
  · intro j hj
    have eq := (truth j).mp hj
    subst j
    constructor
    · apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = p <;> simp [h,a,truth]
    · apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = p <;> simp [h,a,truth]

theorem OG.S40fd6d1bb56fcc4a59ea7cbdbdabc7bc : ∀ (n : ℕ) (x : Fin n → Bool) , (∃ a : Fin n → ZMod 2, (∀ i, x i = false → a i = 0) ∧ (∑ i, a i) = 1 ∧ (∀ j, x j = true → (∑ i, if i < j then a i else 0) = 0 ∧ (∑ i, if j < i then a i else 0) = 0)) ↔ (Finset.univ.filter fun i => x i = true).card = 1 := by
  intro n x
  constructor
  · rintro ⟨a,supp,total,cut⟩
    let S := Finset.univ.filter fun i => x i = true
    have mem (i) : i ∈ S ↔ x i = true := by simp [S]
    have zero (i) (hi : i ∉ S) : a i = 0 := supp i (by
      cases h : x i
      · rfl
      · exact (hi ((mem i).mpr h)).elim)
    have ne : S.Nonempty := by
      by_contra no
      have h := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => zero i (fun hi => no ⟨i,hi⟩))
      exact one_ne_zero (total.symm.trans h)
    let p := S.min' ne
    have hp : p ∈ S := Finset.min'_mem _ _
    have minp (i) (hi : i ∈ S) : p ≤ i := Finset.min'_le _ _ hi
    have only (i) (hi : i ∈ S) : i = p := by
      by_contra hne
      have ne' : (S.erase p).Nonempty := ⟨i, Finset.mem_erase.mpr ⟨hne,hi⟩⟩
      let q := (S.erase p).min' ne'
      have hq : q ∈ S.erase p := Finset.min'_mem _ _
      obtain ⟨qp,hit⟩ := Finset.mem_erase.mp hq
      have pq := lt_of_le_of_ne (minp q hit) (Ne.symm qp)
      have s1 := (cut p ((mem p).mp hp)).2
      have s2 := (cut q ((mem q).mp hit)).1
      have partition : (∑ i, a i) =
          (∑ i, if p < i then a i else 0) + (∑ i, if i < q then a i else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ S
        · by_cases jp : j = p
          · subst j; simp [pq]
          · have qj : q ≤ j := Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨jp,hj⟩)
            simp [lt_of_le_of_ne (minp j hj) (Ne.symm jp), not_lt.mpr qj]
        · simp [zero j hj]
      rw [total,s1,s2,zero_add] at partition
      exact one_ne_zero partition
    exact Finset.card_eq_one.mpr ⟨p, by
      ext i
      rw [Finset.mem_singleton]
      exact ⟨only i,fun h => h.symm ▸ hp⟩⟩
  · intro h
    exact ⟨_, canonicalPivot n x h⟩
