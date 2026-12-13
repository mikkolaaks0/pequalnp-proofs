import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

private theorem traceScores : ∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); let D := fun t : ℝ => ∑ i ∈ E, if t ≤ hi i then w i else 0; let A := fun t : ℝ => ∑ i ∈ E, if t ≤ lo i then (if c (a i) = c (b i) then 0 else 2*w i) else if t ≤ hi i then w i else 0;
    let L := Z.sort (· ≥ ·)
    L.zip (L.scanl step (0,0)).tail = L.map (fun t => (t,D t,A t)) := by
  intro V I a b w E x Z c hi lo P J step _ok _pick _push _run D A L
  let delta := fun i => if c (a i) = c (b i) then -w i else w i
  let mass := fun W : Finset ℝ => ∑ i ∈ E, if hi i ∈ W then w i else 0
  let gain := fun W : Finset ℝ => ∑ i ∈ E, if lo i ∈ W then delta i else 0
  let state := fun W : Finset ℝ => (mass W, mass W + gain W)
  have update (W : Finset ℝ) (t : ℝ) (notin : t ∉ W) :
      step (state W) t = state (insert t W) := by
    have atom (y v : ℝ) : (if y ∈ insert t W then v else 0) =
        (if y ∈ W then v else 0) + (if y = t then v else 0) := by
      by_cases eq : y = t
      · simp [eq,notin]
      · simp [eq]
    have m : mass (insert t W) = mass W + P t := by
      unfold mass P
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => atom _ _
    have g : gain (insert t W) = gain W + J t := by
      unfold gain J
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => atom _ _
    simp only [step,state,m,g]
    apply Prod.ext <;> dsimp <;> ac_rfl
  have keys (i) (he : i ∈ E) : hi i ∈ Z ∧ lo i ∈ Z := by
    have ax : x (a i)^2 ∈ Z := Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,he,rfl⟩))
    have bx : x (b i)^2 ∈ Z := Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,he,rfl⟩))
    rcases le_total (x (a i)^2) (x (b i)^2) with h|h
    · simpa only [hi,lo,max_eq_right h,min_eq_left h] using And.intro bx ax
    · simpa only [hi,lo,max_eq_left h,min_eq_right h] using And.intro ax bx
  have read (W : Finset ℝ) (t : ℝ) (q : ∀ y ∈ Z, y ∈ W ↔ t ≤ y) :
      state W = (D t,A t) := by
    apply Prod.ext
    · change mass W = D t
      apply Finset.sum_congr rfl
      intro i he
      simp only [q _ (keys i he).1]
    · change mass W + gain W = A t
      unfold mass gain A
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i he
      simp only [q _ (keys i he).1, q _ (keys i he).2]
      by_cases le : t ≤ lo i
      · have ge : t ≤ hi i := le.trans min_le_max
        by_cases diff : c (a i) = c (b i) <;> simp [le,ge,delta,diff] <;> ring
      · simp [le]
  have loop (l : List ℝ) (W : Finset ℝ) (sorted : l.Pairwise (· > ·))
      (early : ∀ y ∈ W, ∀ u ∈ l, u < y) (all : ∀ y ∈ Z, y ∈ W ∨ y ∈ l) :
      l.zip (l.scanl step (state W)).tail = l.map (fun t => (t,D t,A t)) := by
    induction l generalizing W with
    | nil => simp
    | cons t l ih =>
      have ⟨head,order⟩ := List.pairwise_cons.mp sorted
      have ne : t ∉ W := fun ht => (lt_irrefl t) (early t ht t List.mem_cons_self)
      have nxt (y) (hy : y ∈ insert t W) (u) (hu : u ∈ l) : u < y := by
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact head u hu
        · exact early y hy u (List.mem_cons_of_mem _ hu)
      have every (y) (hy : y ∈ Z) : y ∈ insert t W ∨ y ∈ l := by
        rcases all y hy with h|h
        · exact .inl (Finset.mem_insert_of_mem h)
        rcases List.mem_cons.mp h with h|h
        · exact .inl (Finset.mem_insert.mpr (.inl h))
        · exact .inr h
      have obs : state (insert t W) = (D t,A t) := by
        apply read
        intro y hy
        constructor
        · intro h
          rcases Finset.mem_insert.mp h with eq|h
          · exact eq.ge
          · exact (early y h t List.mem_cons_self).le
        · intro h
          exact (every y hy).resolve_right (fun k => h.not_gt (head y k))
      have scan : l.scanl step (state (insert t W)) =
          state (insert t W) :: (l.scanl step (state (insert t W))).tail := by
        cases l <;> simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
      rw [List.scanl_cons, List.tail_cons,update W t ne,scan,List.zip_cons_cons,List.map_cons]
      exact congrArg₂ List.cons (congrArg (Prod.mk t) obs) (ih _ order nxt every)
  have init : state ∅ = (0,0) := by simp [state,mass,gain]
  rw [← init]
  apply loop L ∅ (Finset.sortedGT_sort Z).pairwise
  · simp
  · simp [L]

private theorem winnerSeen : ∀ (P J : ℝ → ℝ), let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ∀ (l : List ℝ) (z : ℝ × ℝ), let rows := l.zip (l.scanl step z).tail; ∀ r, (l.foldl run (z,none)).2 = some r → r ∈ rows ∧ ok r = true := by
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

theorem OG.Sf4aaf9363d6716f42979411db286079a : ∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); let D := fun t : ℝ => ∑ i ∈ E, if t ≤ hi i then w i else 0; let A := fun t : ℝ => ∑ i ∈ E, if t ≤ lo i then (if c (a i) = c (b i) then 0 else 2*w i) else if t ≤ hi i then w i else 0; let out := ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let m := fun F : Finset I => ∑ i ∈ F, w i; let R := fun t : ℝ => E.filter (fun i => hi i < t); let cut := fun (F : Finset I) (p : V → Bool) => ∑ i ∈ F, if p (a i) ≠ p (b i) then w i else 0; let go := fun r : ℝ × ℝ × ℝ => r.2.1 < r.2.2; (∀ i ∈ E, 0 ≤ w i) → ∀ r : ℝ × ℝ × ℝ, out = some r → go r → ∀ p : V → Bool, let s := fun v => decide (r.1 ≤ x v ^ 2); let u := fun v => if s v then c v else p v; let z := fun v => Bool.xor (u v) (s v); let q := if cut E u < cut E z then z else u; m E - m (R r.1) < 2 * (cut E q - cut (R r.1) p) := by
  intro V I a b w E x Z c hi lo P J step ok pick push run D A out m R cut go _ r hr improve p s u z q
  let L := Z.sort (· ≥ ·)
  have trace : L.zip (L.scanl step (0,0)).tail = L.map (fun t => (t,D t,A t)) :=
    traceScores a b w E x
  have seen (r) (hr : out = some r) : 0 < r.1 ∧ 0 < r.2.1 ∧ D r.1 = r.2.1 ∧ A r.1 = r.2.2 := by
    obtain ⟨hit,good⟩ := winnerSeen P J L (0,0) r hr
    change r ∈ L.zip (L.scanl step (0,0)).tail at hit
    rw [trace] at hit
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
    have q := (of_decide_eq_true good : 0 < t ∧ 0 < D t)
    exact ⟨q.1,q.2,rfl,rfl⟩
  obtain ⟨_,_,hd,ha⟩ := seen r hr
  have mass : m E - m (R r.1) = D r.1 := by
    unfold m R D
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : r.1 ≤ hi i
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  have avg : cut E u + cut E z = A r.1 + 2 * cut (R r.1) p := by
    unfold cut R A
    rw [Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ax : r.1 ≤ x (a i)^2 <;> by_cases bx : r.1 ≤ x (b i)^2 <;>
      simp only [u,z,s,hi,lo,le_min_iff,le_max_iff,max_lt_iff,lt_iff_not_ge,ax,bx,
        decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true] <;>
      cases xa : c (a i) <;> cases xb : c (b i) <;>
      cases pa : p (a i) <;> cases pb : p (b i) <;> simp <;> ring
  have better : cut E u + cut E z ≤ 2 * cut E q := by
    unfold q
    split <;> linarith
  change r.2.1 < r.2.2 at improve
  rw [mass]
  linarith
