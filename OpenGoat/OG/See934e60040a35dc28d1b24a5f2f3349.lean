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

private theorem winnerBest : ∀ (P J : ℝ → ℝ), let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); ∀ (l : List ℝ) (z : ℝ × ℝ), let rows := l.zip (l.scanl step z).tail; ∀ r, (l.foldl run (z,none)).2 = some r → ∀ t ∈ rows, ok t = true → t.2.2 * r.2.1 ≤ r.2.2 * t.2.1 ∧ (t.2.2 * r.2.1 = r.2.2 * t.2.1 → t.1 ≤ r.1) := by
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

private theorem gainCriterion : ∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); let D := fun t : ℝ => ∑ i ∈ E, if t ≤ hi i then w i else 0; let A := fun t : ℝ => ∑ i ∈ E, if t ≤ lo i then (if c (a i) = c (b i) then 0 else 2*w i) else if t ≤ hi i then w i else 0; let out := ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let m := fun F : Finset I => ∑ i ∈ F, w i; let R := fun t : ℝ => E.filter (fun i => hi i < t); let cut := fun (F : Finset I) (p : V → Bool) => ∑ i ∈ F, if p (a i) ≠ p (b i) then w i else 0; let go := fun r : ℝ × ℝ × ℝ => r.2.1 < r.2.2; (∀ i ∈ E, 0 ≤ w i) → ((∃ r, out = some r ∧ go r) ↔ ∃ t : ℝ, 0 < t ∧ D t < A t) := by
  intro V I a b w E x Z c hi lo P J step ok pick push run D A out _m _R _cut go nonneg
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
  constructor
  · rintro ⟨r,hr,yes⟩
    obtain ⟨pos,_,hd,ha⟩ := seen r hr
    exact ⟨r.1,pos,by rw [hd,ha]; exact yes⟩
  rintro ⟨t,positive,gain⟩
  have bound : A t ≤ 2 * D t := by
    unfold A D
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i he
    have low := nonneg i he
    by_cases q : t ≤ lo i
    · have h : t ≤ hi i := q.trans min_le_max
      simp only [q,h,ite_true]
      split <;> linarith
    · simp only [q,ite_false]
      split <;> linarith
  have pos : 0 < D t := by linarith
  have keys (i) (he : i ∈ E) : hi i ∈ Z ∧ lo i ∈ Z := by
    have ax : x (a i)^2 ∈ Z := Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,he,rfl⟩))
    have bx : x (b i)^2 ∈ Z := Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,he,rfl⟩))
    rcases le_total (x (a i)^2) (x (b i)^2) with h|h
    · simpa only [hi,lo,max_eq_right h,min_eq_left h] using And.intro bx ax
    · simpa only [hi,lo,max_eq_left h,min_eq_right h] using And.intro ax bx
  let S := Z.filter (fun y => t ≤ y)
  have ex : S.Nonempty := by
    by_contra no
    apply pos.ne'
    apply Finset.sum_eq_zero
    intro i he
    exact ite_eq_right (fun ge => no ⟨hi i,Finset.mem_filter.mpr ⟨(keys i he).1,ge⟩⟩)
  let u := S.min' ex
  have hu : u ∈ S := Finset.min'_mem _ _
  have ⟨uz,tu⟩ := Finset.mem_filter.mp hu
  have same (y) (hy : y ∈ Z) : u ≤ y ↔ t ≤ y :=
    ⟨fun h => tu.trans h,fun h => Finset.min'_le S y (Finset.mem_filter.mpr ⟨hy,h⟩)⟩
  have du : D u = D t := by
    apply Finset.sum_congr rfl
    intro i he
    simp only [same _ (keys i he).1]
  have au : A u = A t := by
    apply Finset.sum_congr rfl
    intro i he
    simp only [same _ (keys i he).1, same _ (keys i he).2]
  let row : ℝ × ℝ × ℝ := (u,D u,A u)
  have good : ok row = true :=
    decide_eq_true (show 0 < u ∧ 0 < D u from ⟨positive.trans_le tu, du.symm ▸ pos⟩)
  have hit : row ∈ L.zip (L.scanl step (0,0)).tail := by
    rw [trace]
    exact List.mem_map.mpr ⟨u,by simpa [L] using uz,rfl⟩
  cases ho : out with
  | none =>
    have lost (l : List ℝ) (z : ℝ × ℝ) (o : Option (ℝ × ℝ × ℝ))
        (h : (l.foldl run (z,o)).2 = none) :
        o = none ∧ (∀ r ∈ l.zip (l.scanl step z).tail, ok r ≠ true) := by
      induction l generalizing z o with
      | nil => exact ⟨h,by simp⟩
      | cons t l ih =>
        have scan : l.scanl step (step z t) = step z t :: (l.scanl step (step z t)).tail := by
          cases l <;> simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
        obtain ⟨prev,rest⟩ := ih (step z t) (push o (t,step z t)) h
        unfold push at prev
        split at prev
        · contradiction
        · next bad =>
          refine ⟨prev,?_⟩
          rw [List.scanl_cons,List.tail_cons,scan,List.zip_cons_cons]
          intro r hr
          rcases List.mem_cons.mp hr with rfl|hr
          · exact bad
          · exact rest r hr
    exact ((lost L (0,0) none ho).2 row hit good).elim
  | some r =>
    have best := (winnerBest P J L (0,0) r ho row hit good).1
    change A u * r.2.1 ≤ r.2.2 * D u at best
    rw [du,au] at best
    have rp := (seen r ho).2.1
    refine ⟨r,rfl,?_⟩
    change r.2.1 < r.2.2
    have hh := (mul_lt_mul_of_pos_right gain rp).trans_le best
    rw [mul_comm r.2.2] at hh
    exact lt_of_mul_lt_mul_left hh pos.le

theorem OG.See934e60040a35dc28d1b24a5f2f3349 : ∀ {V I : Type} (a b : I → V) (w : I → ℝ) (E : Finset I) (x : V → ℝ), let Z := (E.image (fun i => x (a i)^2)) ∪ (E.image (fun i => x (b i)^2)); let c := fun v => decide (0 ≤ x v); let hi := fun i => max (x (a i)^2) (x (b i)^2); let lo := fun i => min (x (a i)^2) (x (b i)^2); let P := fun t => ∑ i ∈ E, if hi i = t then w i else 0; let J := fun t => ∑ i ∈ E, if lo i = t then (if c (a i) = c (b i) then -w i else w i) else 0; let step := fun (z : ℝ × ℝ) (t : ℝ) => (z.1 + P t, z.2 + P t + J t); let ok := fun (r : ℝ × ℝ × ℝ) => decide (0 < r.1 ∧ 0 < r.2.1); let pick := fun (r t : ℝ × ℝ × ℝ) => if r.2.2 * t.2.1 < t.2.2 * r.2.1 ∨ (r.2.2 * t.2.1 = t.2.2 * r.2.1 ∧ r.1 < t.1) then t else r; let push := fun (o : Option (ℝ × ℝ × ℝ)) (r : ℝ × ℝ × ℝ) => if ok r then some (pick (o.getD r) r) else o; let run := fun (h : (ℝ × ℝ) × Option (ℝ × ℝ × ℝ)) (t : ℝ) => let z := step h.1 t; (z, push h.2 (t,z)); let D := fun t : ℝ => ∑ i ∈ E, if t ≤ hi i then w i else 0; let A := fun t : ℝ => ∑ i ∈ E, if t ≤ lo i then (if c (a i) = c (b i) then 0 else 2*w i) else if t ≤ hi i then w i else 0; let out := ((Z.sort (· ≥ ·)).foldl run ((0,0),none)).2; let m := fun F : Finset I => ∑ i ∈ F, w i; let R := fun t : ℝ => E.filter (fun i => hi i < t); let cut := fun (F : Finset I) (p : V → Bool) => ∑ i ∈ F, if p (a i) ≠ p (b i) then w i else 0; let go := fun r : ℝ × ℝ × ℝ => r.2.1 < r.2.2; (∀ i ∈ E, 0 ≤ w i) → ∀ r : ℝ × ℝ × ℝ, out = some r → r.2.1 = r.2.2 → ∀ t : ℝ, 0 < t → A t ≤ D t := by
  intro V I a b w E x _Z _c _hi _lo _P _J _step _ok _pick _push _run D A out _m _R _cut go nonneg r hr tie t positive
  apply le_of_not_gt
  intro gain
  have good : ∃ v, out = some v ∧ go v :=
    (gainCriterion a b w E x nonneg).mpr ⟨t,positive,gain⟩
  obtain ⟨v,hv,yes⟩ := good
  have eq := Option.some.inj (hr.symm.trans hv)
  subst v
  exact (ne_of_lt yes) tie
