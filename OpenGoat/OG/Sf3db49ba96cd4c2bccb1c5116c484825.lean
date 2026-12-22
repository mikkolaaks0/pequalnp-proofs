import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases

namespace PlaneGap
open Finset

abbrev I := Fin 25
abbrev J := Fin 30
abbrev Box := Finset I × Finset J

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

def line (j : J) : Finset I :=
  univ.filter (fun i => (rows.getD i.val 0).testBit j.val = true)

def K (L : J → Finset I) (S : Finset I) (j : J) := (S ∩ L j).card

def cost (n : ℕ) := if n = 0 then 0 else (n-2)*(n-2)+(2-n)*(2-n)

theorem lineSize : ∀ j, (line j).card = 5 := by
  decide

set_option maxHeartbeats 2600000 in
theorem designCheck : ∀ p q : I,
    (univ.filter (fun j => p ∈ line j ∧ q ∈ line j)).card =
      if p = q then 6 else 1 := by
  decide

/-- Choose a consecutive pair at which to test the second moment. -/
def level (h : ℕ) : ℕ :=
  if h ≤ 7 then 1 else if h ≤ 13 then 2 else if h ≤ 20 then 3 else 4

theorem level_le (h : ℕ) : level h ≤ 5 := by
  unfold level
  split_ifs <;> decide

theorem numPoint : ∀ a k : Fin 6, ∀ b : Bool, (b = true → k.val = 0) →
    (2 * a.val + 1) * k.val + (if b then a.val * (a.val+1) else 0)
      ≤ k.val * k.val + a.val * (a.val+1) := by
  decide

theorem costPoint : ∀ k : Fin 6, ∀ b : Bool, (b = true → k.val = 0) →
    cost k.val + 4 * k.val + (if b then 4 else 0) ≤ k.val * k.val + 4 := by
  decide

theorem shortPoint : ∀ k : Fin 4, k.val ≠ 1 →
    k.val * k.val = 2 * k.val + 3 * (if k.val = 3 then 1 else 0) := by
  decide

set_option maxHeartbeats 800000 in
theorem numFinish : ∀ x : Fin 26, ∀ y : Fin 31,
    let h := x.val
    let c := y.val
    let a := level h
    (2*a+1)*(6*h) + c*(a*(a+1)) ≤ h*(h+5) + 30*(a*(a+1)) →
    (h = 7 → c ≤ 7) → (h = 8 → c ≤ 6) → h*c ≤ 54 := by
  decide

theorem colSum (C : Finset J) (v : ℕ) :
    (∑ j : J, if j ∈ C then v else 0) = C.card * v := by
  rw [← sum_filter]
  simp

/-- Summing the pointwise estimates. -/
theorem estimates (L : J → Finset I) (S : Finset I) (C : Finset J)
    (maxK : ∀ j, K L S j ≤ 5)
    (zero : ∀ j ∈ C, K L S j = 0)
    (m1 : (∑ j, K L S j) = 6 * S.card)
    (m2 : (∑ j, K L S j * K L S j) = S.card * (S.card+5)) :
    let a := level S.card
    ((2*a+1)*(6*S.card) + C.card*(a*(a+1)) ≤ S.card*(S.card+5) + 30*(a*(a+1))) ∧
    ((∑ j, cost (K L S j)) + 4*(6*S.card) + C.card*4 ≤ S.card*(S.card+5) + 30*4) := by
  intro a
  constructor
  · have aux : ∀ j : J, (2*a+1)*K L S j + (if j ∈ C then a*(a+1) else 0)
        ≤ K L S j * K L S j + a*(a+1) := by
      intro j
      have hh := numPoint ⟨a, Nat.lt_succ_of_le (level_le _)⟩
        ⟨K L S j, Nat.lt_succ_of_le (maxK j)⟩ (decide (j ∈ C))
        (fun h => zero j (of_decide_eq_true h))
      simpa only [decide_eq_true_eq] using hh
    have t := sum_le_sum (s := (univ : Finset J)) (fun j _ => aux j)
    rw [sum_add_distrib, ← mul_sum, m1, colSum, sum_add_distrib, m2, sum_const] at t
    simpa [J] using t
  · have aux : ∀ j : J, cost (K L S j) + 4 * K L S j + (if j ∈ C then 4 else 0)
        ≤ K L S j * K L S j + 4 := by
      intro j
      have hh := costPoint ⟨K L S j, Nat.lt_succ_of_le (maxK j)⟩
        (decide (j ∈ C)) (fun h => zero j (of_decide_eq_true h))
      simpa only [decide_eq_true_eq] using hh
    have t := sum_le_sum (s := (univ : Finset J)) (fun j _ => aux j)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, m1, colSum, sum_add_distrib,
      m2, sum_const] at t
    simpa [J] using t

/-- For any 8 points, some line must be a singleton.
Otherwise each of the six lines through a selected point contains at least
two selected points. Their counts sum to 13, so no count exceeds three. -/
theorem singleton_eight (L : J → Finset I) (S : Finset I)
    (design : ∀ p q : I, (univ.filter (fun j => p ∈ L j ∧ q ∈ L j)).card =
      if p = q then 6 else 1)
    (picked : ∀ p ∈ S, (∑ j : J, if p ∈ L j then K L S j else 0) = 13)
    (m1 : (∑ j, K L S j) = 48)
    (m2 : (∑ j, K L S j * K L S j) = 104)
    : ∃ j, K L S j = 1 := by
  by_contra miss
  have none : ∀ j, K L S j ≠ 1 := fun j e => miss ⟨j,e⟩
  have short : ∀ j, K L S j ≤ 3 := by
    intro k
    by_contra big
    have pos : 0 < (S ∩ L k).card := by change 0 < K L S k; omega
    obtain ⟨p,hp⟩ := card_pos.mp pos
    obtain ⟨ps,pk⟩ := mem_inter.mp hp
    have degree : (univ.filter (fun j => p ∈ L j)).card = 6 := by
      simpa using design p p
    have twice : (∑ j : J, if p ∈ L j then 2 else 0) = 12 := by
      rw [← sum_filter, sum_const, degree]
      decide
    have aux : ∀ j : J, (if p ∈ L j then 2 else 0) + (if j = k then 2 else 0) ≤
        (if p ∈ L j then K L S j else 0) := by
      intro j
      by_cases eq : j = k
      · subst j
        simp only [pk, ite_true]
        omega
      by_cases hit : p ∈ L j
      · have pos' : 0 < K L S j := card_pos.mpr ⟨p, mem_inter.mpr ⟨ps,hit⟩⟩
        have n := none j
        simp only [hit, eq, ite_true, ite_false]
        omega
      simp [hit,eq]
    have t := sum_le_sum (s := (univ : Finset J)) (fun j _ => aux j)
    rw [sum_add_distrib, twice, picked p ps] at t
    simp at t
  have e : 104 = 2 * 48 + 3 * (∑ j, if K L S j = 3 then 1 else 0) := by
    rw [← m2, ← m1, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    exact shortPoint ⟨K L S j, Nat.lt_succ_of_le (short j)⟩ (none j)
  omega

open Finset

private theorem area_sum_on_line (L : J → Finset I) (S : Finset I) (j : J) (a : ℕ) :
    (∑ p ∈ S, if p ∈ L j then a else 0) = K L S j * a := by
  have h : S.filter (fun p => p ∈ L j) = S ∩ L j := by
    ext p
    simp
  rw [← Finset.sum_filter, h]
  simp [K, nsmul_eq_mul]

private theorem area_indicator_count {α : Type} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ x ∈ s, if P x then (1 : ℕ) else 0) = (s.filter P).card := by
  rw [← Finset.sum_filter]
  simp

theorem pencil (L : J → Finset I) (S : Finset I)
    (design : ∀ p q : I, (univ.filter (fun j => p ∈ L j ∧ q ∈ L j)).card =
      if p = q then 6 else 1) (p : I) :
    (∑ j : J, if p ∈ L j then K L S j else 0) = S.card + (if p ∈ S then 5 else 0) := by
  calc
    _ = ∑ j : J, ∑ q ∈ S, if p ∈ L j ∧ q ∈ L j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hp : p ∈ L j
      · simp only [hp, ite_true, true_and, area_sum_on_line, mul_one]
      · simp [hp]
    _ = ∑ q ∈ S, ∑ j : J, if p ∈ L j ∧ q ∈ L j then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ q ∈ S, (1 + if p = q then 5 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      rw [area_indicator_count, design p q]
      by_cases h : p = q <;> simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

theorem firstMoment (L : J → Finset I) (S : Finset I)
    (design : ∀ p q : I, (univ.filter (fun j => p ∈ L j ∧ q ∈ L j)).card =
      if p = q then 6 else 1) :
    (∑ j, K L S j) = 6 * S.card := by
  calc
    _ = ∑ j : J, ∑ p ∈ S, if p ∈ L j then (1 : ℕ) else 0 := by
      simp only [area_sum_on_line, mul_one]
    _ = ∑ p ∈ S, ∑ j : J, if p ∈ L j then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ _p ∈ S, (6 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [area_indicator_count]
      simpa using design p p
    _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]

theorem secondMoment (L : J → Finset I) (S : Finset I)
    (design : ∀ p q : I, (univ.filter (fun j => p ∈ L j ∧ q ∈ L j)).card =
      if p = q then 6 else 1) :
    (∑ j, K L S j * K L S j) = S.card * (S.card + 5) := by
  calc
    _ = ∑ j : J, ∑ p ∈ S, if p ∈ L j then K L S j else 0 := by
      simp only [area_sum_on_line]
    _ = ∑ p ∈ S, ∑ j : J, if p ∈ L j then K L S j else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ _p ∈ S, (S.card + 5) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      rw [pencil L S design p, ite_eq_left hp]
    _ = _ := by simp [nsmul_eq_mul]

theorem linePair (L : J → Finset I)
    (design : ∀ p q : I, (univ.filter (fun j => p ∈ L j ∧ q ∈ L j)).card =
      if p = q then 6 else 1) (j k : J) (ne : j ≠ k) :
    (L j ∩ L k).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  by_contra hpq
  have h : (univ.filter (fun i => p ∈ L i ∧ q ∈ L i)).card ≤ 1 := by
    simp [design p q, hpq]
  obtain ⟨hpj, hpk⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqj, hqk⟩ := Finset.mem_inter.mp hq
  apply ne
  apply Finset.card_le_one.mp h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj, hqj⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk, hqk⟩

private theorem parityOutsideCard (A B : Finset I) :
    (A \ B).card + (B ∩ A).card = A.card := by
  have hd : Disjoint (A \ B) (B ∩ A) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).1
  have hu : (A \ B) ∪ (B ∩ A) = A := by
    ext p
    by_cases hp : p ∈ B <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem paritySevenSum (T : Finset J) (a : J → ℕ)
    (h : (∑ j ∈ T, a j) = 7) : 1 ≤ ∑ j ∈ T, a j % 2 := by
  by_contra hn
  have he : 2 * (∑ j ∈ T, a j / 2) = 7 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hh : a j % 2 ≤ ∑ k ∈ T, a k % 2 :=
      Finset.single_le_sum (f := fun k => a k % 2) (fun _ _ => Nat.zero_le _) hj
    omega
  omega

private theorem parityCost (n : ℕ) (hn : n ≤ 5) : n % 2 ≤ cost n := by
  have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem parityCover (L : J → Finset I) (S U : Finset I) (T : Finset J)
    (c : ℕ) (size : ∀ j, (L j).card = 5)
    (hU : ∀ p ∈ U, (∑ j ∈ T, if p ∈ L j then K L S j else 0) = 7)
    (width : ∀ j ∈ T, K L S j ≠ 0 → (U ∩ L j).card ≤ c) :
    U.card ≤ c * (∑ j ∈ T, cost (K L S j)) := by
  calc
    U.card = ∑ _p ∈ U, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ U, ∑ j ∈ T, (if p ∈ L j then K L S j else 0) % 2 := by
      refine Finset.sum_le_sum ?_
      intro p hp
      exact paritySevenSum T (fun j => if p ∈ L j then K L S j else 0) (hU p hp)
    _ = ∑ j ∈ T, (U ∩ L j).card * (K L S j % 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      calc
        (∑ p ∈ U, (if p ∈ L j then K L S j else 0) % 2) =
            ∑ p ∈ U, if p ∈ L j then K L S j % 2 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro p _
          by_cases hp : p ∈ L j <;> simp [hp]
        _ = (U ∩ L j).card * (K L S j % 2) := by
          have hf : U.filter (fun p => p ∈ L j) = U ∩ L j := by
            ext p
            simp
          rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]
          simp
    _ ≤ c * (∑ j ∈ T, cost (K L S j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j hj
      by_cases hz : K L S j = 0
      · simp [hz]
      have hsub : S ∩ L j ⊆ L j := by
        intro p hp
        exact (Finset.mem_inter.mp hp).2
      have hk : K L S j ≤ 5 := (Finset.card_le_card hsub).trans (le_of_eq (size j))
      exact Nat.mul_le_mul (width j hj hz) (parityCost _ hk)

theorem parity7 (L : J → Finset I) (S : Finset I)
    (size : ∀ j, (L j).card = 5)
    (outside : ∀ p : I, p ∉ S → (∑ j : J, if p ∈ L j then K L S j else 0) = S.card)
    (hs : S.card = 7) (low : (∑ j, cost (K L S j)) ≤ 4) : False := by
  have hu : (univ \ S).card = 18 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hs]
    simp [I]
  have hU : ∀ p ∈ univ \ S, (∑ j : J, if p ∈ L j then K L S j else 0) = 7 := by
    intro p hp
    exact (outside p (Finset.mem_sdiff.mp hp).2).trans hs
  have hw : ∀ j ∈ (univ : Finset J), K L S j ≠ 0 → ((univ \ S) ∩ L j).card ≤ 4 := by
    intro j _ hj
    have he : (univ \ S) ∩ L j = L j \ S := by
      ext p
      by_cases hp : p ∈ S <;> simp [hp]
    rw [he]
    have hc := parityOutsideCard (L j) S
    rw [size j] at hc
    unfold K at hj
    omega
  have hc := parityCover L S (univ \ S) univ 4 size hU hw
  omega

theorem parity8 (L : J → Finset I) (S : Finset I)
    (size : ∀ j, (L j).card = 5)
    (pair : ∀ j k, j ≠ k → (L j ∩ L k).card ≤ 1)
    (outside : ∀ p : I, p ∉ S → (∑ j : J, if p ∈ L j then K L S j else 0) = S.card)
    (hs : S.card = 8) (low : (∑ j, cost (K L S j)) ≤ 4)
    (single : ∃ j, K L S j = 1) : False := by
  obtain ⟨l, hl⟩ := single
  have hu : (L l \ S).card = 4 := by
    have he := parityOutsideCard (L l) S
    change (L l \ S).card + K L S l = (L l).card at he
    rw [hl, size l] at he
    omega
  have ht : (∑ j ∈ univ.erase l, cost (K L S j)) ≤ 3 := by
    have he := Finset.sum_erase_add univ (fun j => cost (K L S j)) (Finset.mem_univ l)
    rw [hl, show cost 1 = 1 by decide] at he
    omega
  have hU : ∀ p ∈ L l \ S,
      (∑ j ∈ univ.erase l, if p ∈ L j then K L S j else 0) = 7 := by
    intro p hp
    obtain ⟨hpl, hps⟩ := Finset.mem_sdiff.mp hp
    have he := Finset.sum_erase_add univ
      (fun j => if p ∈ L j then K L S j else 0) (Finset.mem_univ l)
    rw [ite_eq_left hpl, hl, outside p hps, hs] at he
    omega
  have hw : ∀ j ∈ univ.erase l, K L S j ≠ 0 → ((L l \ S) ∩ L j).card ≤ 1 := by
    intro j hj _
    have hsub : (L l \ S) ∩ L j ⊆ L l ∩ L j := by
      intro p hp
      obtain ⟨hpl, hpj⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hpl).1, hpj⟩
    exact (Finset.card_le_card hsub).trans (pair l j (Ne.symm (Finset.mem_erase.mp hj).1))
  have hc := parityCover L S (L l \ S) (univ.erase l) 1 size hU hw
  omega

/-- A sharp product bound for every clear rectangle, without closure
or additional conditions on the remaining rectangles. -/
theorem clearBound (S : Finset I) (C : Finset J)
    (clear : ∀ i ∈ S, ∀ j ∈ C, (rows.getD i.val 0).testBit j.val = false) :
    S.card * C.card ≤ 54 := by
  have zero : ∀ j ∈ C, K line S j = 0 := by
    intro j hj
    unfold K
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hs, hl⟩ := mem_inter.mp hi
    have e := (mem_filter.mp hl).2
    rw [clear i hs j hj] at e
    contradiction
  have km : ∀ j, K line S j ≤ 5 := by
    intro j
    have sub : S ∩ line j ⊆ line j := fun _ h => (mem_inter.mp h).2
    exact (card_le_card sub).trans (le_of_eq (lineSize j))
  have outside : ∀ p : I, p ∉ S → (∑ j : J, if p ∈ line j then K line S j else 0) = S.card := by
    intro p hp
    simpa [hp] using pencil line S designCheck p
  have m1 := firstMoment line S designCheck
  have m2 := secondMoment line S designCheck
  obtain ⟨main, deviation⟩ := estimates line S C km zero m1 m2
  have hs : S.card ≤ 25 := by simpa [I] using card_le_univ S
  have hc : C.card ≤ 30 := by simpa [J] using card_le_univ C
  apply numFinish ⟨S.card, Nat.lt_succ_of_le hs⟩ ⟨C.card, Nat.lt_succ_of_le hc⟩ main
  · intro se
    change S.card = 7 at se
    change C.card ≤ 7
    by_contra high
    rw [se] at deviation
    exact parity7 line S lineSize outside se (by omega)
  · intro ei
    change S.card = 8 at ei
    change C.card ≤ 6
    by_contra high
    rw [ei] at deviation m1 m2
    have picked : ∀ p ∈ S, (∑ j : J, if p ∈ line j then K line S j else 0) = 13 := by
      intro p hp
      simpa [ei,hp] using pencil line S designCheck p
    have hit := singleton_eight line S designCheck picked m1 m2
    exact parity8 line S lineSize (linePair line designCheck) outside ei (by omega) hit

/-- Each point outside S sees counts summing to |S|. If this is nonzero
modulo d, at least one of its lines contributes a nonzero residue. -/
theorem residueBound (S : Finset I) (d : ℕ) (nz : S.card % d ≠ 0) :
    25 - S.card ≤ ∑ j : J, (5 - K line S j) * (K line S j % d) := by
  let U := univ \ S
  have count : U.card = 25 - S.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ S)]
    simp [I]
  have width : ∀ j, (U ∩ line j).card = 5 - K line S j := by
    intro j
    have e : U ∩ line j = line j \ S := by
      ext p
      by_cases hp : p ∈ S <;> simp [U,hp]
    rw [e]
    have w := parityOutsideCard (line j) S
    rw [lineSize j] at w
    unfold K
    omega
  calc
    25 - S.card = ∑ _p ∈ U, (1 : ℕ) := by simp [count]
    _ ≤ ∑ p ∈ U, ∑ j : J, if p ∈ line j then K line S j % d else 0 := by
      refine sum_le_sum ?_
      intro p hp
      by_contra hn
      have all : ∀ j, d ∣ (if p ∈ line j then K line S j else 0) := by
        intro j
        have hle := single_le_sum (f := fun k => if p ∈ line k then K line S k % d else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ j)
        by_cases hit : p ∈ line j
        · rw [ite_eq_left hit] at hle ⊢
          exact Nat.dvd_of_mod_eq_zero (by omega)
        simp [hit]
      have h := Finset.dvd_sum (s := (univ : Finset J)) (fun j _ => all j)
      rw [pencil line S designCheck p, ite_eq_right (mem_sdiff.mp hp).2, add_zero] at h
      exact nz (Nat.mod_eq_zero_of_dvd h)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      rw [area_sum_on_line]
      change (U ∩ line j).card * _ = _
      rw [width]

/-- At height 9 use residues mod 2. At height 13 use residues mod 3.
A quadratic majorant turns the two moments into a strict improvement. -/
theorem residueEstimate (S : Finset I) (C : Finset J)
    (zero : ∀ j ∈ C, K line S j = 0)
    (d a b c : ℕ) (nz : S.card % d ≠ 0)
    (major : ∀ k : Fin 6, ∀ e : Bool, (e = true → k.val = 0) →
      (5 - k.val)*(k.val % d) + a*k.val + (if e then b else 0) ≤
        c*(k.val*k.val)+b) :
    25 - S.card + a*(6*S.card) + C.card*b ≤ c*(S.card*(S.card+5))+30*b := by
  have aux : ∀ j : J, (5 - K line S j)*(K line S j % d) + a*K line S j +
      (if j ∈ C then b else 0) ≤ c*(K line S j*K line S j)+b := by
    intro j
    have sub : S ∩ line j ⊆ line j := fun _ h => (mem_inter.mp h).2
    have bound : K line S j ≤ 5 := (card_le_card sub).trans (le_of_eq (lineSize j))
    have hh := major ⟨K line S j, Nat.lt_succ_of_le bound⟩
      (decide (j ∈ C)) (fun h => zero j (of_decide_eq_true h))
    simpa only [decide_eq_true_eq] using hh
  have t := sum_le_sum (s := (univ : Finset J)) (fun j _ => aux j)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, firstMoment line S designCheck,
    colSum, sum_add_distrib, ← mul_sum, secondMoment line S designCheck, sum_const] at t
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (residueBound S d nz) _) _)
    (by simpa [J] using t)

set_option maxHeartbeats 1300000 in
theorem numSharp : ∀ x : Fin 26, ∀ y : Fin 31,
    let h := x.val
    let c := y.val
    let a := level h
    (2*a+1)*(6*h) + c*(a*(a+1)) ≤ h*(h+5) + 30*(a*(a+1)) →
    h*c ≤ 54 → (h = 9 → c ≤ 5) → (h = 13 → c ≤ 3) →
    (h*c ≠ 54 → h*c ≤ 50) ∧ h*c ≠ 41 ∧ (h-1)*c ≤ 45 ∧
    (h*c = 54 → h = 6 ∧ c = 9) := by
  decide

theorem sharp (S : Finset I) (C : Finset J)
    (clear : ∀ i ∈ S, ∀ j ∈ C, (rows.getD i.val 0).testBit j.val = false) :
    let h := S.card
    let c := C.card
    h*c ≤ 54 ∧ (h*c ≠ 54 → h*c ≤ 50) ∧ h*c ≠ 41 ∧ (h-1)*c ≤ 45 ∧
      (h*c = 54 → h = 6 ∧ c = 9) := by
  have zero : ∀ j ∈ C, K line S j = 0 := by
    intro j hj
    unfold K
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hs, hl⟩ := mem_inter.mp hi
    have e := (mem_filter.mp hl).2
    rw [clear i hs j hj] at e
    contradiction
  have km : ∀ j, K line S j ≤ 5 := by
    intro j
    have sub : S ∩ line j ⊆ line j := fun _ h => (mem_inter.mp h).2
    exact (card_le_card sub).trans (le_of_eq (lineSize j))
  have hs : S.card ≤ 25 := by simpa [I] using card_le_univ S
  have hc : C.card ≤ 30 := by simpa [J] using card_le_univ C
  have a := (estimates line S C km zero (firstMoment line S designCheck)
    (secondMoment line S designCheck)).1
  have bound := clearBound S C clear
  refine ⟨bound, numSharp ⟨S.card, Nat.lt_succ_of_le hs⟩ ⟨C.card, Nat.lt_succ_of_le hc⟩ a bound ?_ ?_⟩
  · intro hn
    change S.card = 9 at hn
    change C.card ≤ 5
    have t := residueEstimate S C zero 2 13 14 3 (by rw [hn]; decide) (by decide)
    rw [hn] at t
    omega
  · intro hn
    change S.card = 13 at hn
    change C.card ≤ 3
    have t := residueEstimate S C zero 3 60 90 10 (by rw [hn]; decide) (by decide)
    rw [hn] at t
    omega

private theorem totals_cap (f : Finset I → ℕ) (n : ℕ) (L : List (Finset I))
    (h : ∀ S ∈ L, f S ≤ n) : (L.map f).sum ≤ L.length * n := by
  induction L with
  | nil => simp
  | cons S L ih =>
    have hs := h S (by simp)
    have hl := ih (fun U hu => h U (by simp [hu]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem totals_one (a : Finset I → ℕ) (bound : ∀ S, a S ≤ 54)
    (L : List (Finset I)) (S : Finset I) (hs : S ∈ L) :
    (L.map a).sum + 54 ≤ L.length * 54 + a S := by
  induction L with
  | nil => simp at hs
  | cons U L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases List.mem_cons.mp hs with e | h
    · subst U
      have hl := totals_cap a 54 L (fun V _ => bound V)
      omega
    · have hl := ih h
      have hu := bound U
      omega

theorem totals (a off : Finset I → ℕ) (bound : ∀ S, a S ≤ 54)
    (gap : ∀ S, a S ≠ 54 → a S ≤ 50) (no41 : ∀ S, a S ≠ 41)
    (smaller : ∀ S, off S ≤ a S) (off5 : ∀ S, (5:I) ∈ S → off S ≤ 45)
    (Q R T : List (Finset I)) (q : Q.length = 3) (r : R.length = 6)
    (t : T.length = 2) (hq : ∀ S ∈ Q, (5:I) ∈ S)
    (hr : ∀ S ∈ R, 526 ≤ (R.map a).sum + 45 * Q.length + 2 * a S)
    (hv : 539 ≤ ((T ++ R ++ Q).map off).sum) :
    296 ≤ (R.map a).sum ∧ (∀ S ∈ R, 42 ≤ a S) ∧ ∃ S ∈ T ++ R, a S = 54 := by
  have hQ := totals_cap off 45 Q (fun S h => off5 S (hq S h))
  have hT := totals_cap off 54 T (fun S _ => (smaller S).trans (bound S))
  have hmono : ∀ L : List (Finset I), (L.map off).sum ≤ (L.map a).sum := by
    intro L
    induction L with
    | nil => simp
    | cons S L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (smaller S) ih
  have hR := hmono R
  simp only [List.map_append, List.sum_append] at hv
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro S hs
    have hu := totals_one a bound R S hs
    have hl := hr S hs
    have hn := no41 S
    omega
  · by_contra h
    have htr := totals_cap off 50 (T ++ R) (fun S hs =>
      (smaller S).trans (gap S (fun e => h ⟨S, hs, e⟩)))
    simp only [List.length_append, List.map_append, List.sum_append] at htr
    omega

end PlaneGap

theorem OG.Sf3db49ba96cd4c2bccb1c5116c484825 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let U := Finset (Fin 25); let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false; let C := fun S : U => Finset.univ.filter fun k => ∀ i ∈ S, z i k; let a := fun S : U => S.card * (C S).card; let fit := fun V : List U => let L := ({0,1,5,6,13,23} : U) :: {3,5,10,19} :: (Finset.univ.filter fun i => z i 7 ∧ z i 22) :: V; (∀ i k, z i k → ∃ S ∈ L, i ∈ S ∧ k ∈ C S) ∧ (∀ i : Fin 25, 3 ≤ L.countP fun S => decide (i ∈ S)) ∧ (∀ k : Fin 30, 3 ≤ L.countP fun S => decide (k ∈ C S)); let off := fun S : U => (S.erase 5).card * (C S).card; ∀ Q R T : List U, ¬ (Q.length = 2) → let V := T ++ R ++ Q; (2 ≤ Q.length ∧ Q.length ≤ 3) → Q.length + R.length = 9 → T.length = 2 → (∀ S ∈ T, 5 ∉ S) → (∀ S ∈ Q, 5 ∈ S) → (∀ S ∈ R, 5 ∉ S ∧ 526 ≤ (R.map a).sum + 45 * Q.length + 2 * a S) → fit V → (549 ≤ (V.map a).sum ∧ 539 ≤ (V.map off).sum) → V.Nodup → 296 ≤ (R.map a).sum ∧ (∀ S ∈ R, 42 ≤ a S) ∧ ∃ S ∈ T ++ R, a S = 54 := by
  intro M U z C a fit off Q R T nq V qs qr t _ hq hr _ hv _
  have g : ∀ S : U, a S ≤ 54 ∧ (a S ≠ 54 → a S ≤ 50) ∧ a S ≠ 41 ∧
      (S.card-1)*(C S).card ≤ 45 ∧ (a S = 54 → S.card = 6 ∧ (C S).card = 9) := by
    intro S
    apply PlaneGap.sharp S (C S)
    intro i hi j hj
    exact (Finset.mem_filter.mp hj).2 i hi
  have sm : ∀ S, off S ≤ a S := fun S =>
    Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
  have red : ∀ S, (5 : Fin 25) ∈ S → off S ≤ 45 := by
    intro S hh
    unfold off
    rw [Finset.card_erase_of_mem hh]
    exact (g S).2.2.2.1
  exact PlaneGap.totals a off (fun S => (g S).1) (fun S => (g S).2.1)
    (fun S => (g S).2.2.1) sm red Q R T (by omega) (by omega) t hq
    (fun S h => (hr S h).2) hv.2
