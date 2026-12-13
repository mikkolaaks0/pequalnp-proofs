import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.Count

theorem OG.S8ae358b60f04bf3d0fb9f8ee678802a7 : ∀ (P J : ℝ → ℝ), let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ∀ (l : List ℝ) (z : ℝ × ℝ) (o : Option (ℝ × ℝ × ℝ)), ∀ u v : List ℝ, l = u ++ v → l.foldl run (z,o) = v.foldl run ((z.1 + ∑ t ∈ u.toFinset, (u.count t : ℝ) * P t, z.2 + (u.map P).sum + (u.map J).sum), (u.foldl run (z,o)).2) := by
  intro P J step ok pick push run l z o u v h
  have aggregate (S : Finset ℝ) (L : List ℝ) (cov : ∀ t ∈ L, t ∈ S) :
      (∑ t ∈ S, (L.count t : ℝ) * P t) = (L.map P).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have mem := cov a List.mem_cons_self
      have tail := ih (fun t ht => cov t (List.mem_cons_of_mem _ ht))
      have one : (∑ t ∈ S, ((if a = t then 1 else 0 : ℕ) : ℝ) * P t) = P a := by
        rw [Finset.sum_eq_single_of_mem a mem]
        · simp
        · intro b _ hba
          simp [Ne.symm hba]
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, add_mul, List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, tail, one, add_comm]
  have totals (L : List ℝ) (x : ℝ × ℝ) (w : Option (ℝ × ℝ × ℝ)) :
      (L.foldl run (x,w)).1 = (x.1 + (L.map P).sum, x.2 + (L.map P).sum + (L.map J).sum) := by
    induction L generalizing x w with
    | nil => simp
    | cons a L ih =>
      change (L.foldl run (step x a, push w (a, step x a))).1 = _
      rw [ih]
      simp only [step, List.map_cons, List.sum_cons]
      apply Prod.ext <;> dsimp <;> ac_rfl
  subst l
  rw [List.foldl_append, aggregate u.toFinset u (by simp)]
  apply congrArg (fun h => v.foldl run h)
  exact Prod.ext (totals u z o) rfl
