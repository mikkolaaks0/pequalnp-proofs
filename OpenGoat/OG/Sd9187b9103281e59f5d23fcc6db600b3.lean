import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

theorem OG.Sd9187b9103281e59f5d23fcc6db600b3 : ¬ (∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); let D := fun t : ℝ => ∑ i ∈ E, if t ≤ hi i then w i else 0; let A := fun t : ℝ => ∑ i ∈ E, if t ≤ lo i then (if c (a i) = c (b i) then 0 else 2*w i) else if t ≤ hi i then w i else 0; let out := ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let m := fun F : Finset I => ∑ i ∈ F, w i; let R := fun t : ℝ => E.filter (fun i => hi i < t); let cut := fun (F : Finset I) (p : V → Bool) => ∑ i ∈ F, if p (a i) ≠ p (b i) then w i else 0; let go := fun r : ℝ × ℝ × ℝ => r.2.1 < r.2.2; (∀ i ∈ E, 0 ≤ w i) → out = none ↔ (∑ i ∈ E, w i * (x (a i)^2 + x (b i)^2)) = 0) := by
  -- The implication is the left operand of the equivalence as written.
  -- With a negative weight that implication holds vacuously, but the
  -- energy of a constant nonzero vector on the single edge is -2.
  intro claim
  have counter := claim (fun _ : Unit => ()) (fun _ : Unit => ())
    (fun _ => (-1 : ℝ)) {()} (fun _ => (1 : ℝ))
  have energy : (∑ _i ∈ ({()} : Finset Unit), (-1 : ℝ) * (1^2 + 1^2)) = 0 := by
    apply counter.mp
    intro nonneg
    have impossible := nonneg () (Finset.mem_singleton_self ())
    norm_num at impossible
  norm_num at energy
