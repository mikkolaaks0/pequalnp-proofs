import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem OG.Sbc9bdb9f7f8f4d45ddfe3dc772d04ee1 : ∀ n : ℕ, 2 ≤ n → ∃ (k : ℕ) (l : Fin (3*n-2) → Fin n × Bool) (v : Fin (3*n-2) → Fin k → ZMod 2) (t : Fin k → ZMod 2), ∀ x : Fin n → Bool, (∃ c : Fin (3*n-2) → ZMod 2, (∀ r, x (l r).1 ≠ (l r).2 → c r = 0) ∧ ∀ j, ∑ r, c r * v r j = t j) ↔ (Finset.univ.filter fun i => x i = true).card = 1 := by
  intro n hn
  let R := Fin n ⊕ Fin (n-1) ⊕ Fin (n-1)
  let C := Option (Fin (n-1) ⊕ Fin (n-1))
  let left := fun i : Fin (n-1) => (⟨i.val,by omega⟩ : Fin n)
  let right := fun i : Fin (n-1) => (⟨i.val+1,by omega⟩ : Fin n)
  let label : R → Fin n × Bool :=
    Sum.elim (fun i => (i,true)) (Sum.elim (fun i => (left i,false)) (fun i => (right i,false)))
  let vec : R → C → ZMod 2 :=
    Sum.elim (fun i => fun
        | none => 1
        | some (.inl j) => if left j < i then 1 else 0
        | some (.inr j) => if i < right j then 1 else 0)
      (Sum.elim (fun i => fun
          | some (.inl j) => if j = i then 1 else 0
          | _ => 0)
        (fun i => fun
          | some (.inr j) => if j = i then 1 else 0
          | _ => 0))
  let tgt : C → ZMod 2 := fun j => if j = none then 1 else 0
  let e : Fin (3*n-2) ≃ R := Fintype.equivOfCardEq (by
    simp only [R,Fintype.card_fin,Fintype.card_sum]
    omega)
  let d : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  have total (b : R → ZMod 2) :
      (∑ r, b r * vec r none) = ∑ i : Fin n, b (.inl i) := by
    simp [R,Fintype.sum_sum_type,vec]
  have after (b : R → ZMod 2) (j : Fin (n-1)) :
      (∑ r, b r * vec r (some (.inl j))) =
        (∑ i : Fin n, if left j < i then b (.inl i) else 0) + b (.inr (.inl j)) := by
    simp [R,Fintype.sum_sum_type,vec,mul_ite]
  have before (b : R → ZMod 2) (j : Fin (n-1)) :
      (∑ r, b r * vec r (some (.inr j))) =
        (∑ i : Fin n, if i < right j then b (.inl i) else 0) + b (.inr (.inr j)) := by
    simp [R,Fintype.sum_sum_type,vec,mul_ite]
  refine ⟨Fintype.card C,fun i => label (e i),fun i j => vec (e i) (d j),fun j => tgt (d j),?_⟩
  intro x
  let S := Finset.univ.filter fun i => x i = true
  have mem (i) : i ∈ S ↔ x i = true := by simp [S]
  constructor
  · rintro ⟨c,hc,he⟩
    let b := c ∘ e.symm
    have allowed (r : R) (h : x (label r).1 ≠ (label r).2) : b r = 0 := by
      exact hc (e.symm r) (by simpa only [e.apply_symm_apply])
    have eq (j : C) : (∑ r, b r * vec r j) = tgt j := by
      rw [← Equiv.sum_comp e (fun r => b r * vec r j)]
      simpa only [b, Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using he (d.symm j)
    have eq1 : (∑ i : Fin n, b (.inl i)) = 1 := (total b).symm.trans (eq none)
    have zero (i) (hi : i ∉ S) : b (.inl i) = 0 :=
      allowed (.inl i) (fun hx => hi ((mem i).mpr hx))
    have ne : S.Nonempty := by
      by_contra no
      have h := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => zero i (fun hi => no ⟨i,hi⟩))
      exact one_ne_zero (eq1.symm.trans h)
    let p := S.min' ne
    have hp : p ∈ S := Finset.min'_mem _ _
    have minp (i) (hi : i ∈ S) : p ≤ i := Finset.min'_le _ _ hi
    have only : ∀ i ∈ S, i = p := by
      intro i hi
      by_contra hne
      have ne' : (S.erase p).Nonempty := ⟨i, Finset.mem_erase.mpr ⟨hne,hi⟩⟩
      let q := (S.erase p).min' ne'
      have hq : q ∈ S.erase p := Finset.min'_mem _ _
      obtain ⟨qp,hit⟩ := Finset.mem_erase.mp hq
      have pq := lt_of_le_of_ne (minp q hit) (Ne.symm qp)
      let j : Fin (n-1) := ⟨p.val, by omega⟩
      let k : Fin (n-1) := ⟨q.val-1, by omega⟩
      have ej : left j = p := rfl
      have ek : right k = q := by apply Fin.ext; simp only [right,k]; omega
      have z1 : b (.inr (.inl j)) = 0 := allowed _ (by
        change x (left j) ≠ false
        rw [ej,(mem p).mp hp]; decide)
      have z2 : b (.inr (.inr k)) = 0 := allowed _ (by
        change x (right k) ≠ false
        rw [ek,(mem q).mp hit]; decide)
      have s1 := eq (some (.inl j))
      have s2 := eq (some (.inr k))
      rw [after,z1,add_zero,ej] at s1
      rw [before,z2,add_zero,ek] at s2
      have partition : (∑ a : Fin n, b (.inl a)) =
          (∑ a : Fin n, if p < a then b (.inl a) else 0) +
          (∑ a : Fin n, if a < q then b (.inl a) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a ∈ S
        · by_cases ap : a = p
          · subst a; simp [pq]
          · have qa : q ≤ a := Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨ap,ha⟩)
            simp [lt_of_le_of_ne (minp a ha) (Ne.symm ap), not_lt.mpr qa]
        · simp [zero a ha]
      rw [eq1,s1,s2] at partition
      exact one_ne_zero (partition.trans (zero_add (0 : ZMod 2)))
    exact Finset.card_eq_one.mpr ⟨p, by
      ext i
      rw [Finset.mem_singleton]
      exact ⟨only i,fun h => h.symm ▸ hp⟩⟩
  · intro h
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show S.card = 1 from h)
    have truth (i) : x i = true ↔ i = p := by rw [← mem,hp,Finset.mem_singleton]
    let b : R → ZMod 2 := Sum.elim (fun i => if i = p then 1 else 0)
      (Sum.elim (fun i => if left i < p then -1 else 0) (fun i => if p < right i then -1 else 0))
    have allowed (r : R) (hr : x (label r).1 ≠ (label r).2) : b r = 0 := by
      rcases r with i|i|i
      · change x i ≠ true at hr
        simp [b,mt (truth i).mpr hr]
      · change x (left i) ≠ false at hr
        have eq := (truth (left i)).mp (by cases hx : x (left i) <;> first | rfl | exact (hr hx).elim)
        simp [b,eq]
      · change x (right i) ≠ false at hr
        have eq := (truth (right i)).mp (by cases hx : x (right i) <;> first | rfl | exact (hr hx).elim)
        simp [b,eq]
    have eq (j : C) : (∑ r, b r * vec r j) = tgt j := by
      rcases j with _|j|j
      · rw [total]
        simp [b,tgt]
      · rw [after, Finset.sum_eq_single p]
        · by_cases test : left j < p <;> simp [b,test,tgt] <;> decide
        · intro a _ ap
          simp [b,ap]
        · simp
      · rw [before, Finset.sum_eq_single p]
        · by_cases test : p < right j <;> simp [b,test,tgt] <;> decide
        · intro a _ ap
          simp [b,ap]
        · simp
    exact ⟨fun i => b (e i), fun i => allowed (e i),
      fun j => (Equiv.sum_comp e (fun r => b r * vec r (d j))).trans (eq (d j))⟩
