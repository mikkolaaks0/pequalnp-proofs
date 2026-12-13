import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace Plane

private abbrev I := Fin 25
private abbrev J := Fin 30
private def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
private def hit (i:I) (j:J) : ℕ := if (M.getD i.val 0).testBit j.val then 1 else 0
private def cnt (B:Finset I) (j:J) : ℕ := ∑ i ∈ B, hit i j
private def cost (n : ℕ) : ℕ := if n = 0 then 0 else (n-2)*(n-2)+(2-n)*(2-n)
private def emp (n : ℕ) : ℕ := if n = 0 then 1 else 0

private theorem hit01 (i:I) (j:J) : hit i j = 0 ∨ hit i j = 1 := by
  unfold hit
  split <;> simp

private theorem zeroHit (B : Finset I) (i : I) (hi : i ∈ B) (j : J) (hz : cnt B j = 0) : hit i j = 0 :=
  Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun i => hit i j) (fun _ _ => Nat.zero_le _) hi).trans hz.le)

private theorem colSum : ∀ j:J, (∑ i:I, hit i j) = 5 := by
  decide +kernel

private theorem meet : ∀ j k:J, j ≠ k → (∑ i:I, hit i j * hit i k) ≤ 1 := by
  decide +kernel


-- Each point lies on six lines. Distinct points have exactly one common line.
private theorem incDegree : ∀ i : I, (∑ j : J, hit i j) = 6 := by
  decide +kernel

private theorem incPair : ∀ i k : I, (∑ j : J, hit i j * hit k j) =
    1 + (if k = i then 5 else 0) := by
  decide +kernel

private theorem rowSum (B : Finset I) (i : I) :
    (∑ j : J, hit i j * cnt B j) = B.card + (if i ∈ B then 5 else 0) := by
  calc
    _ = ∑ k ∈ B, ∑ j : J, hit i j * hit k j := by
      simp only [cnt, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ k ∈ B, (1 + (if k = i then 5 else 0) : ℕ) :=
      Finset.sum_congr rfl (fun k _ => incPair i k)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (m := 1) (fun _ _ => rfl),
        Nat.mul_one]
      simp

private theorem sums (B : Finset I) :
    (∑ j : J, cnt B j) = 6 * B.card ∧
    (∑ j : J, cnt B j * cnt B j) = B.card * (B.card + 5) := by
  constructor
  · unfold cnt
    rw [Finset.sum_comm, Finset.sum_const_nat (m := 6) (fun i _ => incDegree i),
      Nat.mul_comm]
  · calc
      _ = ∑ i ∈ B, ∑ j : J, hit i j * cnt B j := by
        rw [Finset.sum_comm (s := B)]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_mul B (fun i => hit i j) (cnt B j)
      _ = _ := Finset.sum_const_nat (m := B.card + 5) (fun i hi => by
        simp only [rowSum, hi, ite_true])

private theorem cntBound (B : Finset I) (j : J) : cnt B j ≤ 5 := by
  rw [← colSum j]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ B)

private theorem absCost (B : Finset I) :
    (∑ j : J, cost (cnt B j)) + 4*(6*B.card) + 4*(∑ j : J, emp (cnt B j)) =
      B.card * (B.card+5) + 30*4 := by
  have term (j : J) : cost (cnt B j) + 4*cnt B j + 4*emp (cnt B j) =
      cnt B j * cnt B j + 4 := by
    have h := cntBound B j
    generalize cnt B j = n at *
    interval_cases n <;> decide
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => term j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (sums B).1, (sums B).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at eq
  exact eq

-- Sum the inequality (n-p)(n-p-1) ≥ 0 on occupied lines.
private theorem bound (B : Finset I) (p : ℕ) (hp : p ≤ 4) :
    (2*p+1)*(6*B.card) + (p*(p+1))*(∑ j : J, emp (cnt B j)) ≤
      B.card*(B.card+5) + 30*(p*(p+1)) := by
  have term (j : J) : (2*p+1)*cnt B j + (p*(p+1))*emp (cnt B j) ≤
      cnt B j * cnt B j + p*(p+1) := by
    have h := cntBound B j
    generalize cnt B j = n at *
    interval_cases n <;> interval_cases p <;> decide
  have eq := Finset.sum_le_sum (s := Finset.univ) (fun j _ => term j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (sums B).1, (sums B).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at eq
  rw [show p * (30*p + 30*1) = 30*(p*(p+1)) by ring] at eq
  exact eq

private theorem numeric : ∀ a : Fin 26, ∀ b : Fin 31,
    let k := a.val
    let m := b.val
    let n := 6*k
    let q := k*(k+5)
    3*n+2*m ≤ q+30*2 → 5*n+6*m ≤ q+30*6 →
    7*n+12*m ≤ q+30*12 → 9*n+20*m ≤ q+30*20 →
    54 < k*m → (k=7 ∨ k=8) ∧ q+30*4 ≤ 4 + 4*n + 4*m := by
  decide +kernel

private theorem exceptions (B : Finset I) (h : 54 < B.card * (∑ j : J, emp (cnt B j))) :
    (B.card = 7 ∨ B.card = 8) ∧ (∑ j : J, cost (cnt B j)) ≤ 4 := by
  have hk : B.card ≤ 25 := by simpa [I] using Finset.card_le_univ B
  have hm : (∑ j : J, emp (cnt B j)) ≤ 30 := by
    calc
      _ ≤ ∑ _j : J, (1 : ℕ) := Finset.sum_le_sum (fun j _ => by unfold emp; split <;> decide)
      _ = 30 := by simp [J]
  obtain ⟨size,error⟩ := numeric ⟨B.card,Nat.lt_succ_of_le hk⟩
    ⟨_,Nat.lt_succ_of_le hm⟩ (bound B 1 (by decide)) (bound B 2 (by decide))
      (bound B 3 (by decide)) (bound B 4 (by decide)) h
  refine ⟨size,?_⟩
  have eq := absCost B
  change B.card*(B.card+5)+30*4 ≤ 4+4*(6*B.card)+4*(∑ j : J, emp (cnt B j)) at error
  omega

-- Every outside point sees an odd sum, hence at least one line of
-- positive cost. A line of positive cost contains at most four such points.
private theorem seven (B : Finset I) (hk : B.card = 7)
    (hv : (∑ j : J, cost (cnt B j)) ≤ 4) : False := by
  let C := (Finset.univ : Finset I) \ B
  have size : C.card = 18 := by
    unfold C
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B),
      Finset.card_univ, Fintype.card_fin, hk]
  have lower (i : I) (hi : i ∈ C) :
      1 ≤ ∑ j : J, hit i j * cost (cnt B j) := by
    have outside : i ∉ B := (Finset.mem_sdiff.mp hi).2
    by_contra low
    have even (j : J) :
        hit i j * cnt B j = 2 * (hit i j * (cnt B j / 2)) := by
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun l : J => hit i l * cost (cnt B l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hc : hit i j * cost (cnt B j) = 0 := by omega
      rcases hit01 i j with he | he
      · simp [he]
      rw [he, one_mul] at hc
      rw [he, one_mul, one_mul]
      unfold cost at hc
      split at hc
      · omega
      · have a : (cnt B j - 2) * (cnt B j - 2) = 0 := by omega
        have b : (2 - cnt B j) * (2 - cnt B j) = 0 := by omega
        have ha := mul_eq_zero.mp a
        have hb := mul_eq_zero.mp b
        omega
    have eq : (∑ j : J, hit i j * cnt B j) =
        2 * ∑ j : J, hit i j * (cnt B j / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => even j)
    rw [rowSum, hk, show (if i ∈ B then 5 else 0 : ℕ) = 0 by simp [outside]] at eq
    omega
  have upper (j : J) :
      (∑ i ∈ C, hit i j * cost (cnt B j)) ≤ 4 * cost (cnt B j) := by
    rw [← Finset.sum_mul]
    have count : (∑ i ∈ C, hit i j) + cnt B j = 5 := by
      unfold C cnt
      rw [Finset.sum_sdiff (f := fun i => hit i j) (Finset.subset_univ B), colSum]
    by_cases hz : cnt B j = 0
    · simp [hz, cost]
    · exact Nat.mul_le_mul_right _ (by omega)
  have impossible : (18 : ℕ) ≤ 4 * 4 := by
    calc
      18 = ∑ _i ∈ C, (1 : ℕ) := by simp [size]
      _ ≤ ∑ i ∈ C, ∑ j : J, hit i j * cost (cnt B j) := Finset.sum_le_sum lower
      _ = ∑ j : J, ∑ i ∈ C, hit i j * cost (cnt B j) := Finset.sum_comm
      _ ≤ ∑ j : J, 4 * cost (cnt B j) := Finset.sum_le_sum (fun j _ => upper j)
      _ = 4 * ∑ j : J, cost (cnt B j) := by rw [Finset.mul_sum]
      _ ≤ 4 * 4 := Nat.mul_le_mul_left 4 hv
  omega

-- Four points of a singleton line are outside B. Each must lie on
-- another line with odd occupancy. Each other line reaches at most
-- one of those points and pays at least one unit of cost if odd.
private theorem single (B : Finset I) (hk : B.card = 8)
    (hv : (∑ j : J, cost (cnt B j)) ≤ 4) (j : J) (hj : cnt B j = 1) : False := by
  let K := (Finset.univ : Finset J).erase j
  have remaining : (∑ k ∈ K, cost (cnt B k)) ≤ 3 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => cost (cnt B k))
      (Finset.mem_univ j), hj] at hv
    have one : cost 1 = 1 := by decide
    rw [one] at hv
    change 1 + (∑ k ∈ K, cost (cnt B k)) ≤ 4 at hv
    omega
  have cover (i : I) : hit i j ≤ (if i ∈ B then hit i j else 0) +
      ∑ k ∈ K, hit i j * hit i k * cost (cnt B k) := by
    by_cases inside : i ∈ B
    · rw [ite_eq_left inside]
      exact Nat.le_add_right _ _
    rw [ite_eq_right inside, zero_add]
    rcases hit01 i j with hi | hi
    · rw [hi]
      exact Nat.zero_le _
    by_contra few
    have even : (∑ k ∈ K, hit i k * cnt B k) =
        2 * ∑ k ∈ K, (hit i k * cnt B k) / 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hmem
      have low : hit i j * hit i k * cost (cnt B k) ≤
          ∑ l ∈ K, hit i j * hit i l * cost (cnt B l) :=
        Finset.single_le_sum (fun l _ => Nat.zero_le (hit i j * hit i l * cost (cnt B l))) hmem
      rcases hit01 i k with h | h
      · simp [h]
      have absent := lt_of_le_of_lt low (lt_of_not_ge few)
      rw [hi, h, one_mul, one_mul] at absent
      have hz : cost (cnt B k) = 0 := by omega
      rw [h, one_mul]
      by_cases empty : cnt B k = 0
      · simp [empty]
      unfold cost at hz
      rw [ite_eq_right empty] at hz
      have small : (cnt B k - 2) * (cnt B k - 2) = 0 := by omega
      have large : (2 - cnt B k) * (2 - cnt B k) = 0 := by omega
      rcases Nat.mul_eq_zero.mp small with a | a <;>
        rcases Nat.mul_eq_zero.mp large with b | b <;> omega
    have hr := rowSum B i
    rw [← Finset.add_sum_erase Finset.univ (fun k => hit i k * cnt B k)
      (Finset.mem_univ j), hi, hj, hk, ite_eq_right inside] at hr
    change 1 * 1 + (∑ k ∈ K, hit i k * cnt B k) = 8 + 0 at hr
    rw [even] at hr
    omega
  have paid : (∑ i : I, ∑ k ∈ K, hit i j * hit i k * cost (cnt B k)) ≤ 3 := by
    rw [Finset.sum_comm]
    apply le_trans _ remaining
    apply Finset.sum_le_sum
    intro k hm
    rw [← Finset.sum_mul]
    calc
      _ ≤ 1 * cost (cnt B k) :=
        Nat.mul_le_mul_right _ (meet j k (Finset.mem_erase.mp hm).1.symm)
      _ = _ := one_mul _
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cover i)
  rw [colSum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at total
  unfold cnt at hj
  rw [hj] at total
  omega

-- If each occupied line contains at least two of the eight points,
-- a line through one of them can contain at most three. The two
-- intersection moments then give a nonintegral number of empty lines.
private theorem eight (B : Finset I) (hk : B.card = 8)
    (hv : (∑ j : J, cost (cnt B j)) ≤ 4) : False := by
  have two (j : J) : cnt B j ≠ 1 := single B hk hv j
  have small (j : J) : cnt B j ≤ 3 := by
    by_cases hz : cnt B j = 0
    · omega
    obtain ⟨i,hi,one⟩ : ∃ i ∈ B, hit i j = 1 := by
      apply Classical.byContradiction
      intro neg
      apply hz
      exact Finset.sum_eq_zero (fun i hi => (hit01 i j).resolve_right (fun h => neg ⟨i,hi,h⟩))
    have low (k : J) : 2 * hit i k ≤ hit i k * cnt B k := by
      rcases hit01 i k with h | h
      · simp [h]
      have h0 : cnt B k ≠ 0 := fun q => (by have := zeroHit B i hi k q; omega)
      have := two k
      rw [h, mul_one, one_mul]
      omega
    have a := Finset.sum_le_sum (s := Finset.univ.erase j) (fun k _ => low k)
    rw [← Finset.mul_sum] at a
    have b := rowSum B i
    have c := incDegree i
    rw [← Finset.add_sum_erase Finset.univ (fun k => hit i k * cnt B k)
      (Finset.mem_univ j), one, one_mul, hk, ite_eq_left hi] at b
    rw [← Finset.add_sum_erase Finset.univ (hit i) (Finset.mem_univ j), one] at c
    omega
  have term (j : J) : cnt B j * cnt B j + 6 = 5 * cnt B j + 6 * emp (cnt B j) := by
    have h := small j
    have h' := two j
    generalize cnt B j = n at *
    interval_cases n <;> first | decide | omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => term j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (sums B).1, (sums B).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hk] at eq
  omega

private theorem maxArea (B : Finset I) :
    B.card * (Finset.univ.filter (fun j : J => ∀ i ∈ B,
      (M.getD i.val 0).testBit j.val = false)).card ≤ 54 := by
  have zero (j : J) : (∀ i ∈ B, (M.getD i.val 0).testBit j.val = false) ↔ cnt B j = 0 := by
    constructor
    · intro h
      exact Finset.sum_eq_zero (fun i hi => by unfold hit; rw [h i hi]; rfl)
    · intro h i hi
      have q := zeroHit B i hi j h
      simpa [hit] using q
  simp only [zero]
  have count : (∑ j : J, emp (cnt B j)) =
      (Finset.univ.filter (fun j => cnt B j = 0)).card := by
    unfold emp
    rw [Finset.sum_boole, Nat.cast_id]
  rw [← count]
  by_contra h
  obtain ⟨hk,hv⟩ := exceptions B (lt_of_not_ge h)
  exact hk.elim (fun h => seven B h hv) (fun h => eight B h hv)


end Plane

theorem OG.Seff0d88b953b91570d26ba050b106a6f : let I := Fin 25; let J := Fin 30; let Q := Finset I; let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let z := fun (i : I) (j : J) => (M.getD i.val 0).testBit j.val = false; let col := fun B : Q => Finset.univ.filter fun j => ∀ i ∈ B, z i j; let A : Q := {0,1,5,6,13,23}; ∀ (x : I) (S : List (Q × Finset J)), x ≠ 10 → x ∉ A → S.length = 4 → (∀ r ∈ S, x ∈ r.1 ∧ r.2 = col r.1 ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ 7 ≤ (r.1.erase 10).card ∧ 3 ≤ r.2.card ∧ r.2.card ≤ 7) → (∀ j, z x j → ∃ r ∈ S, j ∈ r.2) → (∀ y : I, y ≠ x → 2 ≤ (S.filter fun r => decide (y ∉ r.1)).length) → (∃ r ∈ S, r.2.card = 7 ∧ r.1.card = 7) → let E := Finset.univ.filter fun p : I × J => p.1 ≠ 10 ∧ p.1 ≠ x ∧ z p.1 p.2 ∧ (p.1 ∈ A → p.2 ∉ col A) ∧ ∀ r ∈ S, p.1 ∈ r.1 → p.2 ∉ r.2; let f := fun B : Q => E.filter fun p => p.1 ∈ B ∧ p.2 ∈ col B; let good := fun B : Q => 10 ∉ B ∧ x ∉ B ∧ ∀ i, i ≠ 10 → i ≠ x → (∀ j ∈ col B, z i j) → i ∈ B; ∀ T : Finset Q, T.card ≤ 8 → (∀ B ∈ T, good B) → E ⊆ T.biUnion f → ∀ B ∈ T, B.card * (col B).card ≤ 54 := by
  intro I J Q masks z col A x S hx hA len shape coverage misses special
    E f good T size closed cover B member
  exact Plane.maxArea B
