import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

theorem OG.S4e6ca5fd29d1c1e4d0600178314bb812 : ∀ (P J : ℝ → ℝ), let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ∀ (l : List ℝ) (z : ℝ × ℝ), let rows := l.zip (l.scanl step z).tail; ∀ r, (l.foldl run (z,none)).2 = some r → r ∈ rows ∧ ok r = true := by
  intro P J step ok pick push run l z rows r final
  have aux (L : List ℝ) (u : ℝ × ℝ) (o : Option (ℝ × ℝ × ℝ))
      (wins : (L.foldl run (u,o)).2 = some r) :
      o = some r ∨ (r ∈ L.zip (L.scanl step u).tail ∧ ok r = true) := by
    induction L generalizing u o with
    | nil => exact Or.inl wins
    | cons t L ih =>
      have scan : L.scanl step (step u t) =
          step u t :: (L.scanl step (step u t)).tail := by
        cases L <;> simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
      have zip : (t::L).zip ((t::L).scanl step u).tail =
          (t,step u t) :: L.zip (L.scanl step (step u t)).tail := by
        rw [List.scanl_cons, List.tail_cons, scan]
        rfl
      rw [zip, List.mem_cons]
      rcases ih (step u t) (push o (t,step u t)) wins with old | ⟨hit,good⟩
      · unfold push at old
        split at old
        · next selected =>
          have eq := Option.some.inj old
          unfold pick at eq
          split at eq
          · subst r
            exact Or.inr ⟨Or.inl rfl, selected⟩
          · cases o with
            | none =>
              change (t,step u t) = r at eq
              subst r
              exact Or.inr ⟨Or.inl rfl, selected⟩
            | some p => exact Or.inl (congrArg some eq)
        · exact Or.inl old
      · exact Or.inr ⟨Or.inr hit,good⟩
  exact (aux l z none final).resolve_left (by simp)
