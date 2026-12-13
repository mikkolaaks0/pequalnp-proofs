import Mathlib

private theorem bitSumLt (k : ℕ) (s : Finset (Fin 30)) (h : ∀ j ∈ s, j.val < k) :
    (∑ j ∈ s, 2 ^ j.val : ℕ) < 2 ^ k := by
  induction k generalizing s with
  | zero =>
    have e : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => Nat.not_lt_zero _ (h j hj)
    simp [e]
  | succ k ih =>
    rw [Nat.pow_succ]
    by_cases q : ∃ j ∈ s, j.val = k
    · obtain ⟨j,hj,ej⟩ := q
      have u := ih (s.erase j) (by
        intro x hx
        have ⟨hn,hs⟩ := Finset.mem_erase.mp hx
        have := h x hs
        omega)
      rw [← Finset.add_sum_erase s (fun j => (2 : ℕ)^j.val) hj, ej]
      omega
    · have u := ih s (by
        intro x hx
        have := h x hx
        have ne : x.val ≠ k := fun e => q ⟨x,hx,e⟩
        omega)
      omega

private theorem decodeCols {s t : Finset (Fin 30)}
    (h : (∑ j ∈ s, 2 ^ j.val : ℕ) = ∑ j ∈ t, 2 ^ j.val) : s = t := by
  let f : Fin 30 → ℕ := fun j => 2 ^ j.val
  have a := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := s) (s₂ := t))
  have b := Finset.sum_sdiff (f := f) (Finset.inter_subset_right (s₁ := s) (s₂ := t))
  have es : s \ (s ∩ t) = s \ t := by ext j; simp
  have et : t \ (s ∩ t) = t \ s := by ext j; simp
  rw [es] at a
  rw [et] at b
  have same : (∑ j ∈ s \ t, f j) = ∑ j ∈ t \ s, f j :=
    Nat.add_right_cancel (a.trans (h.trans b.symm))
  by_contra hn
  have ne : (s \ t ∪ t \ s).Nonempty := by
    by_contra n
    apply hn
    ext x
    exact ⟨fun hs => by
      by_contra ht
      exact n ⟨x,Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hs,ht⟩))⟩,
      fun ht => by
      by_contra hs
      exact n ⟨x,Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨ht,hs⟩))⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ Fin.val ne
  have absrd (u v : Finset (Fin 30)) (hu : j ∈ u) (hv : j ∉ v)
      (hm : ∀ k ∈ v, k.val ≤ j.val) (eq : (∑ k ∈ u, f k) = ∑ k ∈ v, f k) : False := by
    have low : f j ≤ ∑ k ∈ u, f k := Finset.single_le_sum (fun k _ => Nat.zero_le (f k)) hu
    have high := bitSumLt j.val v (by
      intro k hk
      apply lt_of_le_of_ne (hm k hk)
      intro he
      exact hv (Fin.ext he ▸ hk))
    exact (not_lt_of_ge (low.trans_eq eq)) high
  rcases Finset.mem_union.mp hj with hs|ht
  · exact absrd _ _ hs (fun hh => (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp hh).1)
      (fun k hk => hmax k (Finset.mem_union.mpr (.inr hk))) same
  · exact absrd _ _ ht (fun hh => (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mp hh).1)
      (fun k hk => hmax k (Finset.mem_union.mpr (.inl hk))) same.symm

private theorem rows24 :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
∀ p : Fin 25, 24 ≤ (Finset.univ.filter (fun j => z p j)).card := by
  decide +kernel

private theorem coverWidth (p : Fin 25)
    (T : List (Finset (Fin 25) × Finset (Fin 30)))
    (width : ∀ s ∈ T, s.2.card ≤ 9) (W : Finset (Fin 30))
    (h : ∀ j ∈ W, ∃ s ∈ T, p ∈ s.1 ∧ j ∈ s.2) :
    W.card ≤ 9 * T.countP (fun s => p ∈ s.1) := by
  induction T generalizing W with
  | nil =>
    have e : W = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      (h j hj).elim fun _ hx => List.not_mem_nil hx.1
    simp [e]
  | cons s T ih =>
    have w := width s List.mem_cons_self
    have tail := ih (fun t ht => width t (List.mem_cons_of_mem _ ht))
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases hp : p ∈ s.1
    · have a := tail (W \ s.2) (by
        intro j hj
        obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
        obtain ⟨t,ht,u,v⟩ := h j hj
        rcases List.mem_cons.mp ht with rfl|ht
        · exact (hn v).elim
        · exact ⟨t,ht,u,v⟩)
      have := Finset.card_le_card_sdiff_add_card (s := W) (t := s.2)
      rw [ite_eq_left hp]
      omega
    · rw [ite_eq_right hp, Nat.add_zero]
      apply tail
      intro j hj
      obtain ⟨t,ht,u,v⟩ := h j hj
      rcases List.mem_cons.mp ht with rfl|ht
      · exact (hp u).elim
      · exact ⟨t,ht,u,v⟩

private theorem rowSum (X : Finset (Fin 25)) (m : ℕ) :
    (∑ p : Fin 25, if p ∈ X then m else 0) = X.card * m := by
  rw [← Finset.sum_filter, Finset.sum_const_nat (m := m) (fun _ _ => rfl)]
  have he : Finset.univ.filter (fun p => p ∈ X) = X := by ext; simp
  rw [he]

private theorem maxHeight (T : List (Finset (Fin 25) × Finset (Fin 30)))
    (height : ∀ s ∈ T, s.1.card ≤ 6) :
    (∑ p : Fin 25, T.countP (fun s => p ∈ s.1)) ≤ 6 * T.length := by
  induction T with
  | nil => simp
  | cons s T ih =>
    have a := ih (fun t ht => height t (List.mem_cons_of_mem _ ht))
    have b := height s List.mem_cons_self
    simp only [List.countP_cons, decide_eq_true_eq, List.length_cons]
    rw [Finset.sum_add_distrib, rowSum]
    omega

private theorem bigSide (z : Fin 25 → Fin 30 → Prop)
    [dec : ∀ x j, Decidable (z x j)]
    (zsize : ∀ x, 24 ≤ (Finset.univ.filter (fun j => z x j)).card)
    (A B r : Finset (Fin 25) × Finset (Fin 30))
    (T : List (Finset (Fin 25) × Finset (Fin 30))) (i : Fin 25)
    (a1 : A.1.card = 6) (a2 : A.2.card = 9) (b2 : B.2.card = 5)
    (len : T.length = 11) (hi : i ∈ A.1) (hr : r.1 = {i})
    (cover : ∀ p j, z p j → ∃ s ∈ A :: B :: r :: T, p ∈ s.1 ∧ j ∈ s.2) :
    ∃ s ∈ T, 7 ≤ s.1.card ∨ 10 ≤ s.2.card := by
  by_contra no
  have height (s) (hs : s ∈ T) : s.1.card ≤ 6 := by
    by_contra h
    exact no ⟨s,hs,.inl (by omega)⟩
  have width (s) (hs : s ∈ T) : s.2.card ≤ 9 := by
    by_contra h
    exact no ⟨s,hs,.inr (by omega)⟩
  have bound (p : Fin 25) : 3 ≤ T.countP (fun s => p ∈ s.1) +
      (if p ∈ A.1 then 1 else 0) + (if p ∈ ({i} : Finset (Fin 25)) then 2 else 0) := by
    by_cases pi : p = i
    · subst p
      simp only [hi, Finset.mem_singleton, ite_true]
      omega
    let W := Finset.univ.filter (fun j => z p j)
    have hW : 24 ≤ W.card := zsize p
    have rem := Finset.card_le_card_sdiff_add_card (s := W) (t := B.2)
    have upper := coverWidth p (A :: T) (by
      intro s hs
      rcases List.mem_cons.mp hs with eq|hs
      · rw [eq, a2]
      · exact width s hs) (W \ B.2) (by
        intro j hj
        obtain ⟨hj,nb⟩ := Finset.mem_sdiff.mp hj
        obtain ⟨s,hs,hp,hj⟩ := cover p j (Finset.mem_filter.mp hj).2
        simp only [List.mem_cons] at hs
        rcases hs with eq|eq|eq|hs
        · exact ⟨s,List.mem_cons.mpr (.inl eq),hp,hj⟩
        · subst s; exact (nb hj).elim
        · subst s; exact (pi (Finset.mem_singleton.mp (hr ▸ hp))).elim
        · exact ⟨s,List.mem_cons_of_mem _ hs,hp,hj⟩)
    simp only [List.countP_cons, decide_eq_true_eq] at upper
    by_cases hp : p ∈ A.1
    · rw [ite_eq_left hp] at upper ⊢
      omega
    · rw [ite_eq_right hp] at upper ⊢
      omega
  have low := Finset.sum_le_sum (s := Finset.univ) (fun p _ => bound p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, rowSum, rowSum, a1,
    Finset.card_singleton, Finset.sum_const_nat (m := 3) (fun _ _ => rfl)] at low
  have card : (Finset.univ : Finset (Fin 25)).card = 25 := by decide
  rw [card] at low
  have high := maxHeight T height
  omega

theorem OG.Split.S1e3513cb875ed709ae1b116fe0c5255e :
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {2,7,11,19,21}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {4,8,10,15,23}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {2,7,13,15,23}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {7,11,19,23,25}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {2,8,12,18,27}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {4,6,12,19,27}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {7,12,19,24,27}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
let J : Finset (Fin 30) := {4,7,12,19,23}
let B : R := (rows J,J)
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
  i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
  (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
  (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
  (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))) →
    (let R := Finset (Fin 25) × Finset (Fin 30)
let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let maxl : R → Prop := fun r => r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
∀ B : R, (∑ j ∈ B.2, 2^j.val : ℕ) ∈ ([2623620, 8422672, 8429700, 42469504, 134484228, 134746192, 151523456, 8917136] : List ℕ) →
let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
let fit := fun K : List R =>
  let L := A :: B :: K
  let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
  let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
  46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
¬ (∃ (r : R) (T : List R) (i : Fin 25), T.length = 11 ∧ fit (r :: T) ∧
  i ∈ A.1 ∩ B.1 ∧ r.1 = {i} ∧ (F r).card ∈ [13,14,15] ∧ ∀ s ∈ T, i ∉ s.1)) := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 R A M z maxl B codes F fit bad
  obtain ⟨r,T,i,len,sat,hi,hr,area,avoid⟩ := bad
  let rows := fun J : Finset (Fin 30) => Finset.univ.filter (fun x : Fin 25 => ∀ j ∈ J, z x j)
  let box := fun X : Finset (Fin 25) => (X, Finset.univ.filter (fun j : Fin 30 => ∀ x ∈ X, z x j))
  let goal (J : Finset (Fin 30)) : Prop :=
    let B : R := (rows J,J)
    let F := fun r : R => r.1.product r.2 \ (A.1.product A.2 ∪ B.1.product B.2)
    let fit := fun K : List R =>
      let L := A :: B :: K
      let cov : Prop := (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
      let m := fun (i : Fin 25) (j : Fin 30) => L.countP (fun r => decide (i ∈ r.1 ∧ j ∈ r.2))
      46 ≤ (∑ j : Fin 30, ∑ i : Fin 25, (m i j - 1) * (m i j - 2)) ∧ B.1.card = 10 ∧ B.2.card = 5 ∧ cov ∧ (∀ r ∈ L, maxl r) ∧ (∀ p : Fin 25, 3 ≤ L.countP (fun r => p ∈ r.1)) ∧ (∀ l : Fin 30, 3 ≤ L.countP (fun r => l ∈ r.2));
    ¬ (∃ (U : List (Finset (Fin 25))) (i : Fin 25), U.length = 11 ∧ fit (box {i} :: U.map box) ∧
      i ∈ A.1 ∩ B.1 ∧ (F (box {i})).card ∈ [13,14,15] ∧ (∀ X ∈ U, i ∉ X) ∧
      (∀ X ∈ U, ∃ j ∈ (box X).2, ¬ z i j) ∧ (∀ j, ¬ z i j → 3 ≤ U.countP (fun X => j ∈ (box X).2)) ∧
      (∀ p j, z p j → ¬ z i j → ∃ X ∈ U, p ∈ X ∧ j ∈ (box X).2) ∧
      (∃ X ∈ U, 7 ≤ X.card ∨ 10 ≤ (box X).2.card))
  have impossible : goal B.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at codes
    rcases codes with c0|c1|c2|c3|c4|c5|c6|c7
    · have eq : B.2 = ({2,7,11,19,21} : Finset (Fin 30)) := decodeCols (c0.trans (by decide))
      rw [eq]
      exact h1
    · have eq : B.2 = ({4,8,10,15,23} : Finset (Fin 30)) := decodeCols (c1.trans (by decide))
      rw [eq]
      exact h2
    · have eq : B.2 = ({2,7,13,15,23} : Finset (Fin 30)) := decodeCols (c2.trans (by decide))
      rw [eq]
      exact h3
    · have eq : B.2 = ({7,11,19,23,25} : Finset (Fin 30)) := decodeCols (c3.trans (by decide))
      rw [eq]
      exact h4
    · have eq : B.2 = ({2,8,12,18,27} : Finset (Fin 30)) := decodeCols (c4.trans (by decide))
      rw [eq]
      exact h5
    · have eq : B.2 = ({4,6,12,19,27} : Finset (Fin 30)) := decodeCols (c5.trans (by decide))
      rw [eq]
      exact h6
    · have eq : B.2 = ({7,12,19,24,27} : Finset (Fin 30)) := decodeCols (c6.trans (by decide))
      rw [eq]
      exact h7
    · have eq : B.2 = ({4,7,12,19,23} : Finset (Fin 30)) := decodeCols (c7.trans (by decide))
      rw [eq]
      exact h8
  let L : List R := A :: B :: r :: T
  have compat : ∀ s ∈ L, ∀ p ∈ s.1, ∀ j ∈ s.2, z p j := sat.2.2.2.1.1
  have cover : ∀ p j, z p j → ∃ s ∈ L, p ∈ s.1 ∧ j ∈ s.2 := sat.2.2.2.1.2
  have mx : ∀ s ∈ L, maxl s := sat.2.2.2.2.1
  have deg : ∀ j : Fin 30, 3 ≤ L.countP (fun s => j ∈ s.2) := sat.2.2.2.2.2.2
  have am : A ∈ L := List.mem_cons_self
  have bm : B ∈ L := List.mem_cons_of_mem _ List.mem_cons_self
  have rm : r ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have tm (s : R) (hs : s ∈ T) : s ∈ L :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
  have canon : (rows B.2,B.2) = B := by
    refine Prod.ext ?_ rfl
    apply Finset.ext
    intro x
    exact ⟨fun hx => (mx B bm).2.2.1 x (Finset.mem_filter.mp hx).2,
      fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, compat B bm x hx⟩⟩
  have fixed (s : R) (hs : s ∈ L) : box s.1 = s := by
    refine Prod.ext rfl ?_
    apply Finset.ext
    intro j
    exact ⟨fun hj => (mx s hs).2.2.2 j (Finset.mem_filter.mp hj).2,
      fun hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x hx => compat s hs x hx j hj⟩⟩
  have single : box {i} = r := hr ▸ fixed r rm
  let U := T.map Prod.fst
  have back : U.map box = T := by
    unfold U
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun s hs => fixed s (tm s hs))).trans (List.map_id _)
  have absent (j : Fin 30) (hn : ¬ z i j) :
      j ∉ A.2 ∧ j ∉ B.2 ∧ j ∉ r.2 :=
    ⟨fun hj => hn (compat A am i (Finset.mem_inter.mp hi).1 j hj),
      fun hj => hn (compat B bm i (Finset.mem_inter.mp hi).2 j hj),
      fun hj => hn (compat r rm i (by rw [hr]; exact Finset.mem_singleton_self _) j hj)⟩
  unfold goal at impossible
  rw [canon] at impossible
  apply impossible
  refine ⟨U, i, (List.length_map _).trans len, ?_, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [single,back]
    exact sat
  · rw [single]
    exact area
  · intro X hX
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hX
    exact avoid s hs
  · intro X hX
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hX
    rw [fixed s (tm s hs)]
    by_contra no
    apply avoid s hs
    apply (mx s (tm s hs)).2.2.1 i
    intro j hj
    by_contra hn
    exact no ⟨j,hj,hn⟩
  · intro j hn
    obtain ⟨a,b,c⟩ := absent j hn
    have dt := deg j
    simp only [L, List.countP_cons, decide_eq_true_eq, a, b, c, ite_false, Nat.add_zero] at dt
    have lift : 3 ≤ (U.map box).countP (fun s => j ∈ s.2) := by rw [back]; exact dt
    rw [List.countP_map] at lift
    exact lift
  · intro p j hp hn
    obtain ⟨a,b,c⟩ := absent j hn
    obtain ⟨s,hs,hp',hj⟩ := cover p j hp
    simp only [L, List.mem_cons] at hs
    rcases hs with rfl|rfl|rfl|hs
    · exact (a hj).elim
    · exact (b hj).elim
    · exact (c hj).elim
    · exact ⟨s.1, List.mem_map.mpr ⟨s,hs,rfl⟩,hp',by rw [fixed s (tm s hs)]; exact hj⟩
  · obtain ⟨s,hs,sz⟩ := bigSide z rows24 A B r T i (by decide) (by decide) sat.2.2.1
      len (Finset.mem_inter.mp hi).1 hr cover
    refine ⟨s.1, List.mem_map.mpr ⟨s,hs,rfl⟩, ?_⟩
    rw [fixed s (tm s hs)]
    exact sz
