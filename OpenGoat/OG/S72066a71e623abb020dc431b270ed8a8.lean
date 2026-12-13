import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

theorem OG.S72066a71e623abb020dc431b270ed8a8 : ∀ (n : ℕ) (h s : Fin n) (x y : Fin n → ℚ) (a b : Fin n → Fin n → ℚ), (∀ i j, h < i → a i j = b i j) → (∀ i, i ≠ h → x i = Finset.sum (Finset.filter (fun j => j < i) Finset.univ) (fun j => a i j * x j)) → (∀ i, i ≠ h → y i = Finset.sum (Finset.filter (fun j => j < i) Finset.univ) (fun j => b i j * y j)) → x s ≠ 0 → y s = 0 → ∀ i, y i = 0 := by
  intro n h s x y a b agree fx fy nz zero
  have pair (i : Fin n) : (i < h → x i = 0 ∧ y i = 0) ∧ x i * y h = y i * x h := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases lt_trichotomy i h with lt|eq|gt
      · have u : x i = 0 := by
          rw [fx i lt.ne]
          apply Finset.sum_eq_zero
          intro j hj
          have ji := (Finset.mem_filter.mp hj).2
          rw [((ih j ji).1 (ji.trans lt)).1,mul_zero]
        have v : y i = 0 := by
          rw [fy i lt.ne]
          apply Finset.sum_eq_zero
          intro j hj
          have ji := (Finset.mem_filter.mp hj).2
          rw [((ih j ji).1 (ji.trans lt)).2,mul_zero]
        exact ⟨fun _ => ⟨u,v⟩,by simp [u,v]⟩
      · subst i
        exact ⟨fun k => (lt_irrefl _ k).elim,mul_comm _ _⟩
      · refine ⟨fun k => (gt.not_ge k.le).elim,?_⟩
        rw [fx i gt.ne',fy i gt.ne',Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [agree i j gt,mul_assoc,mul_assoc,(ih j (Finset.mem_filter.mp hj).2).2]
  have hy : y h = 0 := by
    have e := (pair s).2
    rw [zero,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left nz
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases eq : i = h
    · exact eq.symm ▸ hy
    rw [fy i eq]
    apply Finset.sum_eq_zero
    intro j hj
    rw [ih j (Finset.mem_filter.mp hj).2,mul_zero]
