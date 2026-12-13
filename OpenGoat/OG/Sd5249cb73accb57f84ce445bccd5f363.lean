import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic

theorem OG.Sd5249cb73accb57f84ce445bccd5f363 : ∀ (P J : ℝ → ℝ), let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ∀ (l : List ℝ) (z : ℝ × ℝ), let rows := l.zip (l.scanl step z).tail; ∀ r, (l.foldl run (z,none)).2 = some r → ∀ t ∈ rows, ok t = true → t.2.2 * r.2.1 ≤ r.2.2 * t.2.1 ∧ (t.2.2 * r.2.1 = r.2.2 * t.2.1 → t.1 ≤ r.1) := by
  intro P J step ok pick push run l z rows r final
  let rel := fun t u : ℝ × ℝ × ℝ =>
    t.2.2 * u.2.1 ≤ u.2.2 * t.2.1 ∧ (t.2.2 * u.2.1 = u.2.2 * t.2.1 → t.1 ≤ u.1)
  have trans (a b c) (ha : ok a = true) (hb : ok b = true) (hc : ok c = true)
      (ab : rel a b) (bc : rel b c) : rel a c := by
    have pa := (of_decide_eq_true ha : 0 < a.1 ∧ 0 < a.2.1).2
    have pb := (of_decide_eq_true hb : 0 < b.1 ∧ 0 < b.2.1).2
    have pc := (of_decide_eq_true hc : 0 < c.1 ∧ 0 < c.2.1).2
    have x := (div_le_div_iff₀ pa pb).mpr ab.1
    have y := (div_le_div_iff₀ pb pc).mpr bc.1
    refine ⟨(div_le_div_iff₀ pa pc).mp (x.trans y), ?_⟩
    intro eq
    have back := (div_le_div_iff₀ pc pa).mpr eq.symm.le
    exact (ab.2 (le_antisymm ab.1 ((div_le_div_iff₀ pb pa).mp (y.trans back)))).trans
      (bc.2 (le_antisymm bc.1 ((div_le_div_iff₀ pc pb).mp (back.trans x))))
  have refl (t) : rel t t := ⟨le_rfl,fun _ => le_rfl⟩
  have localMax (a b) (ha : ok a = true) (hb : ok b = true) :
      ok (pick a b) = true ∧ rel a (pick a b) ∧ rel b (pick a b) := by
    unfold pick
    split
    · next yes =>
      refine ⟨hb,?_,refl b⟩
      rcases yes with h|⟨h,k⟩
      · exact ⟨h.le, fun eq => (h.ne eq).elim⟩
      · exact ⟨h.le, fun _ => k.le⟩
    · next no =>
      exact ⟨ha,refl a,le_of_not_gt (fun h => no (.inl h)),
        fun eq => le_of_not_gt (fun k => no (.inr ⟨eq.symm,k⟩))⟩
  have best (L : List ℝ) (u : ℝ × ℝ) (o : Option (ℝ × ℝ × ℝ))
      (leg : ∀ a, o = some a → ok a = true)
      (wins : (L.foldl run (u,o)).2 = some r) :
      ok r = true ∧ (∀ a, o = some a → rel a r) ∧
        ∀ t ∈ L.zip (L.scanl step u).tail, ok t = true → rel t r := by
    induction L generalizing u o with
    | nil =>
      change o = some r at wins
      subst o
      exact ⟨leg r rfl, fun a h => Option.some.inj h ▸ refl a, by simp⟩
    | cons t L ih =>
      have scan : L.scanl step (step u t) =
          step u t :: (L.scanl step (step u t)).tail := by
        cases L <;> simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
      have zip : (t::L).zip ((t::L).scanl step u).tail =
          (t,step u t) :: L.zip (L.scanl step (step u t)).tail := by
        rw [List.scanl_cons, List.tail_cons, scan]
        rfl
      rw [zip]
      let b := (t,step u t)
      change (L.foldl run (step u t,push o b)).2 = some r at wins
      by_cases good : ok b = true
      · let a := o.getD b
        have ha : ok a = true := by
          unfold a
          cases o with
          | none => exact good
          | some x => exact leg x rfl
        have sel : push o b = some (pick a b) := by simp only [push, good, ite_true, a]
        rw [sel] at wins
        obtain ⟨hp,ap,bp⟩ := localMax a b ha good
        obtain ⟨hr,old,tail⟩ := ih (step u t) (some (pick a b))
          (fun x hx => Option.some.inj hx ▸ hp) wins
        have pr := old _ rfl
        refine ⟨hr, ?_, ?_⟩
        · intro x hx
          have ax : a = x := by simp [a,hx]
          exact ax ▸ trans a _ r ha hp hr ap pr
        · intro x hx okx
          rcases List.mem_cons.mp hx with eq|hit
          · subst x
            exact trans b _ r good hp hr bp pr
          · exact tail _ hit okx
      · have sel : push o b = o := by unfold push; exact ite_eq_right good
        rw [sel] at wins
        obtain ⟨hr,old,tail⟩ := ih (step u t) o leg wins
        refine ⟨hr,old,?_⟩
        intro x hx okx
        rcases List.mem_cons.mp hx with eq|hit
        · subst x
          exact (good okx).elim
        · exact tail _ hit okx
  exact (best l z none (by simp) final).2.2
