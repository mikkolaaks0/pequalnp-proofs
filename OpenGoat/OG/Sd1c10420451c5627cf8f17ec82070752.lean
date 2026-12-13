import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Action.Defs

theorem OG.Sd1c10420451c5627cf8f17ec82070752 : ∀ n : ℕ, let V := Fin (n+1); ∀ (r E D : ℕ) (a : Fin r → V × V → Bool) (b : Fin r → Bool), (Finset.univ.filter (fun i : Fin r => D < (Finset.univ.filter (fun t : V × V => a i t ≠ b i)).card)).card ≤ E → (Finset.univ.filter (fun t : Fin r × (V × V) => a t.1 t.2 = true)).card ≤ ((Finset.univ.filter (fun i : Fin r => b i = true)).card + E)*(n+1)^2 + r*D := by
  intro n V r E D a b exceptions
  let W := V × V
  let err (i : Fin r) := (Finset.univ.filter (fun t : W => a i t ≠ b i)).card
  let acc (i : Fin r) := (Finset.univ.filter (fun t : W => a i t = true)).card
  let total := (n+1)^2
  have cap (i : Fin r) : acc i ≤ total := by
    apply (Finset.card_filter_le _ _).trans
    simp [total,W,V,Fintype.card_prod,pow_two]
  have bound (i : Fin r) : acc i ≤
      ((if b i = true then 1 else 0) + (if D < err i then 1 else 0)) * total + D := by
    by_cases h : b i = true
    · simp only [h, ite_true]
      rw [Nat.add_mul, one_mul]
      exact (cap i).trans (by omega)
    by_cases e : D < err i
    · simp [h,e]
      exact (cap i).trans (by omega)
    have q : acc i ≤ err i := by
      apply Finset.card_le_card
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun eq =>
        h (eq.symm.trans (Finset.mem_filter.mp ht).2)⟩
    simp [h, e]
    exact q.trans (le_of_not_gt e)
  calc
    _ = ∑ i : Fin r, acc i := by
      have count : (∑ t : Fin r × W, if a t.1 t.2 = true then 1 else 0 : ℕ) =
          ∑ i : Fin r, acc i := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_boole, Nat.cast_id]
      rw [Finset.sum_boole, Nat.cast_id] at count
      exact count
    _ ≤ ∑ i : Fin r, (((if b i = true then 1 else 0) +
        (if D < err i then 1 else 0)) * total + D) :=
      Finset.sum_le_sum (fun i _ => bound i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left exceptions _)) _
