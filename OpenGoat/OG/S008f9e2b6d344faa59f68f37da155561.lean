import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

private theorem failedScan : ∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); let D := fun t : ℝ => ∑ i ∈ E, if t ≤ hi i then w i else 0; let A := fun t : ℝ => ∑ i ∈ E, if t ≤ lo i then (if c (a i) = c (b i) then 0 else 2*w i) else if t ≤ hi i then w i else 0; ∀ l : List ℝ, l.Pairwise (· > ·) → l.toFinset = Z → let out := l.foldl run ((0,0),none); (∀ i ∈ E, 0 ≤ w i) → (out.2 = none ↔ ∀ i ∈ E, 0 < w i → x (a i) = 0 ∧ x (b i) = 0) := by
  intro V I a b w E x Z c hi lo P J step ok pick push run _D _A l sorted levels out nonneg
  have term (t : ℝ) (i : I) (hiE : i ∈ E) :
      0 ≤ (if hi i = t then w i else 0) := by
    split
    · exact nonneg i hiE
    · exact le_rfl
  have posP (t : ℝ) : 0 ≤ P t := Finset.sum_nonneg (term t)
  -- A chosen candidate can be replaced, but it can never disappear.
  have keep (L : List ℝ) (z : ℝ × ℝ) (o : Option (ℝ × ℝ × ℝ)) :
      (L.foldl run (z,o)).2 = none → o = none := by
    induction L generalizing z o with
    | nil => exact id
    | cons t L ih =>
      intro e
      have prev := ih (step z t) (push o (t,step z t)) e
      unfold push at prev
      split at prev
      · contradiction
      · exact prev
  -- Until the first positive gain, the score is zero at positive thresholds.
  have scan (L : List ℝ) (order : L.Pairwise (· > ·)) (z : ℝ × ℝ)
      (start : ∀ s ∈ L, 0 < s → z.1 = 0) :
      (L.foldl run (z,none)).2 = none ↔ ∀ s ∈ L, 0 < s → P s = 0 := by
    induction L generalizing z with
    | nil => simp
    | cons t L ih =>
      obtain ⟨decr, tail⟩ := List.pairwise_cons.mp order
      have here : 0 < t → z.1 = 0 := start t (by simp)
      by_cases good : 0 < t ∧ 0 < P t
      · have take : ok (t,step z t) = true := by
          simp [ok, step, here good.1, good.1, good.2]
        constructor
        · intro e
          have prev := keep L (step z t) (push none (t,step z t)) e
          simp [push, take] at prev
        · intro h
          exact False.elim (good.2.ne' (h t (by simp) good.1))
      · have zero (ht : 0 < t) : P t = 0 :=
          le_antisymm (le_of_not_gt (fun g => good ⟨ht,g⟩)) (posP t)
        have stay : push none (t,step z t) = none := by
          by_cases ht : 0 < t
          · simp [push, ok, step, here ht, zero ht]
          · simp [push, ok, ht]
        have next (s : ℝ) (hs : s ∈ L) (hp : 0 < s) : (step z t).1 = 0 := by
          have ht : 0 < t := lt_trans hp (decr s hs)
          simp [step, here ht, zero ht]
        change (L.foldl run (step z t,push none (t,step z t))).2 = none ↔ _
        rw [stay, ih tail (step z t) next]
        constructor
        · intro h s hs hp
          rcases List.mem_cons.mp hs with eq | mem
          · subst s
            exact zero hp
          · exact h s mem hp
        · exact fun h s hs => h s (List.mem_cons_of_mem _ hs)
  change (l.foldl run ((0,0),none)).2 = none ↔ _
  rw [scan l sorted (0,0) (by intros; rfl)]
  constructor
  · intro silent i mem hw
    have inZ : hi i ∈ Z := by
      unfold Z hi
      rcases le_total (x (a i)^2) (x (b i)^2) with e | e
      · rw [max_eq_right e]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ mem))
      · rw [max_eq_left e]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ mem))
    have listed : hi i ∈ l := List.mem_toFinset.mp (levels.symm ▸ inZ)
    have bound : hi i ≤ 0 := by
      by_contra! h
      have le := Finset.single_le_sum (term (hi i)) mem
      change (if hi i = hi i then w i else 0) ≤ P (hi i) at le
      rw [silent (hi i) listed h, ite_eq_left rfl] at le
      exact hw.not_ge le
    have both := max_le_iff.mp bound
    constructor
    · by_contra ha
      exact (sq_pos_of_ne_zero ha).not_ge both.1
    · by_contra hb
      exact (sq_pos_of_ne_zero hb).not_ge both.2
  · intro vanish t _ ht
    apply Finset.sum_eq_zero
    intro i mem
    by_cases hw : 0 < w i
    · obtain ⟨ha,hb⟩ := vanish i mem hw
      simp [hi, ha, hb, ht.ne]
    · simp [le_antisymm (le_of_not_gt hw) (nonneg i mem)]

theorem OG.S008f9e2b6d344faa59f68f37da155561 : ∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); let D := fun t : ℝ => ∑ i ∈ E, if t ≤ hi i then w i else 0; let A := fun t : ℝ => ∑ i ∈ E, if t ≤ lo i then (if c (a i) = c (b i) then 0 else 2*w i) else if t ≤ hi i then w i else 0; let out := ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let m := fun F : Finset I => ∑ i ∈ F, w i; let R := fun t : ℝ => E.filter (fun i => hi i < t); let cut := fun (F : Finset I) (p : V → Bool) => ∑ i ∈ F, if p (a i) ≠ p (b i) then w i else 0; let go := fun r : ℝ × ℝ × ℝ => r.2.1 < r.2.2; (∀ i ∈ E, 0 ≤ w i) → m E = 0 → out = none := by
  intro V I a b w E x Z _c _hi _lo _P _J _step _ok _pick _push _run _D _A _out m _R _cut _go nonneg mass
  have ordered : (Z.sort (· ≥ ·)).Pairwise (· > ·) := (Finset.sortedGT_sort Z).pairwise
  have levels : (Z.sort (· ≥ ·)).toFinset = Z := by ext t; simp
  have criterion := failedScan a b w E x (Z.sort (· ≥ ·)) ordered levels nonneg
  apply criterion.mpr
  intro i hi positive
  have allZero := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp mass
  exact False.elim (positive.ne' (allZero i hi))
