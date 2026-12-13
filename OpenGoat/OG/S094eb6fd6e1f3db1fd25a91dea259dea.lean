import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OG.S094eb6fd6e1f3db1fd25a91dea259dea : ∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i) ^ 2)) ∪ (E.image (fun i => x (b i) ^ 2)); let s := fun (t : ℝ) (v : V) => decide (t ≤ x v ^ 2); let c := fun v => decide (0 ≤ x v); let R := fun t => E.filter (fun i => s t (a i) = false ∧ s t (b i) = false); let H := fun t i => if s t (a i) = true ∧ s t (b i) = true then (if c (a i) ≠ c (b i) then 2 * w i else 0) else if s t (a i) ≠ s t (b i) then w i else 0; let D := fun t => (∑ i ∈ E, w i) - ∑ i ∈ R t, w i; let A := fun t => ∑ i ∈ E, H t i; let g := fun t => A t / (2 * D t); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let delta := fun i => if c (a i) = c (b i) then -w i else w i; let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then delta i else 0; ∀ t ∈ Z, ∀ u ∈ Z, u < t → (∀ v ∈ Z, v ≤ u ∨ t ≤ v) → D u = D t + P u ∧ A u = A t + P u + J u := by
  intro V I a b w E x Z s c R H D A g hi lo delta P J t _ u _ lt gap
  have line (y v : ℝ) (hy : y ∈ Z) : (if u ≤ y then v else 0) =
      (if t ≤ y then v else 0) + (if y = u then v else 0) := by
    rcases gap y hy with h|h
    · rcases h.lt_or_eq with less|eq
      · simp [not_le.mpr less, not_le.mpr (less.trans lt), less.ne]
      · simp [eq,not_le.mpr lt]
    · simp [h,lt.le.trans h,(lt.trans_le h).ne']
  have keys (i) (he : i ∈ E) : hi i ∈ Z ∧ lo i ∈ Z := by
    have ax : x (a i)^2 ∈ Z := Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,he,rfl⟩))
    have bx : x (b i)^2 ∈ Z := Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,he,rfl⟩))
    rcases le_total (x (a i)^2) (x (b i)^2) with h|h
    · simpa only [hi,lo,max_eq_right h,min_eq_left h] using And.intro bx ax
    · simpa only [hi,lo,max_eq_left h,min_eq_right h] using And.intro ax bx
  have mass (q : ℝ) : D q = ∑ i ∈ E, if q ≤ hi i then w i else 0 := by
    unfold D R
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha : q ≤ x (a i)^2 <;> by_cases hb : q ≤ x (b i)^2 <;>
      simp [s,hi,le_max_iff,ha,hb]
  have score (q : ℝ) (i : I) : H q i = (if q ≤ hi i then w i else 0) +
      (if q ≤ lo i then delta i else 0) := by
    by_cases ha : q ≤ x (a i)^2 <;> by_cases hb : q ≤ x (b i)^2 <;>
      by_cases hc : c (a i) = c (b i) <;>
      simp [s,H,delta,hi,lo,le_max_iff,le_min_iff,ha,hb,hc] <;> ring
  constructor
  · rw [mass,mass]
    unfold P
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i h => line _ _ (keys i h).1
  · unfold A P J
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i h
    rw [score,score,line _ _ (keys i h).1, line _ _ (keys i h).2]
    ring
