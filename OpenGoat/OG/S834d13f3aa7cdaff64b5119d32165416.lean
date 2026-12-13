import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace TwoSeams

private abbrev Slot (m : ℕ) := Fin m × Bool × Bool
private abbrev Lab (m : ℕ) := Slot m → Fin 2

variable {m : ℕ}

private def nextCol (hm : 0 < m) (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, hm⟩

private def strand (t : Bool) (i : Fin m) (b : Bool) : Bool :=
  if i.val + 1 < m then b else if t then !b else b

private theorem next_inj (hm : 0 < m) : Function.Injective (nextCol hm) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  unfold nextCol at e
  split at e <;> split at e <;> simp only at e <;> omega

-- Join the right endpoint of each row to the left endpoint in the next block.
-- Only the last connection can interchange the two rows.
private def wire (hm : 0 < m) (t : Bool) (s : Slot m) : Slot m :=
  if s.2.2 then (nextCol hm s.1, strand t s.1 s.2.1, false)
  else (s.1, s.2.1, true)

private noncomputable def matching (hm : 0 < m) (t : Bool) : Equiv.Perm (Slot m) :=
  Equiv.ofBijective (wire hm t) (Finite.injective_iff_bijective.mp (by
    rintro ⟨i,b,u⟩ ⟨j,c,v⟩ h
    cases u <;> cases v <;> simp [wire] at h ⊢
    · exact h
    obtain ⟨e, s⟩ := h
    have eq := next_inj hm e
    subst j
    cases t <;> by_cases he : i.val + 1 < m <;> simp [strand, he] at s ⊢ <;> assumption))

private def eps (l r : Fin 2) : ℚ := (l.val : ℚ) - r.val

private def inside (x : Fin m → Bool) (a : Lab m) (i : Fin m) : ℚ :=
  ∏ b : Bool, if x i then eps (a (i,false,b)) (a (i,true,b))
    else eps (a (i,b,false)) (a (i,b,true))

private def outside (hm : 0 < m) (t : Bool) (a : Lab m) (i : Fin m) : ℚ :=
  ∏ b : Bool, eps (a (i,b,true)) (a (nextCol hm i, strand t i b,false))

private def score (hm : 0 < m) (t : Bool) (x : Fin m → Bool) (a : Lab m) : ℚ :=
  (∏ i, inside x a i) * ∏ i, outside hm t a i

-- Swap rows after the middle of block j. Exactly one vertical factor changes sign.
private def swapTail (j : Fin m) (a : Lab m) : Lab m :=
  fun s => a (s.1, if (if s.2.2 then j.val ≤ s.1.val else j.val < s.1.val)
                  then !s.2.1 else s.2.1, s.2.2)

private theorem twice (j : Fin m) : Function.Involutive (swapTail j) := by
  intro a
  funext ⟨i,b,c⟩
  unfold swapTail
  by_cases test : (if c then j ≤ i else j < i) <;> simp [test]

private theorem left_swap (hm : 0 < m) (j : Fin m) (a : Lab m) (i : Fin m) (b : Bool) :
    swapTail j a (nextCol hm i, strand true i b, false) =
    a (nextCol hm i, if j.val ≤ i.val then !b else b, false) := by
  by_cases h : i.val + 1 < m
  · simp [swapTail, strand, nextCol, h, Nat.lt_succ_iff]
  · have hj : j.val ≤ i.val := by omega
    simp [swapTail, strand, nextCol, h, hj]

private theorem out_swap (hm : 0 < m) (j : Fin m) (a : Lab m) (i : Fin m) :
    outside hm true (swapTail j a) i = outside hm false a i := by
  unfold outside
  rw [Fintype.prod_bool, Fintype.prod_bool, left_swap, left_swap]
  by_cases h : j.val ≤ i.val <;> simp [swapTail, h, strand, mul_comm]

private theorem in_swap (x : Fin m → Bool) (j : Fin m) (hj : x j = true)
    (a : Lab m) (i : Fin m) :
    inside x (swapTail j a) i = (if i = j then -1 else 1) * inside x a i := by
  unfold inside
  rw [Fintype.prod_bool, Fintype.prod_bool]
  rcases lt_trichotomy i j with lo | rfl | hi
  · have h₁ : ¬ j.val ≤ i.val := by omega
    have h₂ : ¬ j.val < i.val := by omega
    simp [swapTail, h₁, h₂, lo.ne]
  · simp [swapTail, hj, eps]
    ring
  · have h₁ : j.val ≤ i.val := by omega
    have h₂ : j.val < i.val := by omega
    cases hx : x i <;> simp [swapTail, h₁, h₂, hi.ne', eps] <;> ring

private theorem cancellation (hm : 0 < m) (x : Fin m → Bool) (j : Fin m)
    (hj : x j = true) :
    (∑ a, score hm true x a) = - ∑ a, score hm false x a := by
  let e : Equiv.Perm (Lab m) := ⟨swapTail j, swapTail j, twice j, twice j⟩
  rw [← Equiv.sum_comp e (score hm true x), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change score hm true x (swapTail j a) = _
  unfold score
  simp only [in_swap x j hj, out_swap, Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

-- On the all-zero word each strand has a unique compatible continuation.
private def valid (hm : 0 < m) (t : Bool) (a : Lab m) : Prop :=
  ∀ (i : Fin m) (b : Bool), a (i,b,false) ≠ a (i,b,true) ∧
    a (i,b,false) = a (nextCol hm i, strand t i b,false)

private theorem local_zero (l r s : Fin 2) :
    eps l r * eps r s = if l ≠ r ∧ l = s then (-1 : ℚ) else 0 := by
  fin_cases l <;> fin_cases r <;> fin_cases s <;> norm_num [eps]

open scoped Classical in
private theorem zero_score (hm : 0 < m) (t : Bool) (a : Lab m) :
    score hm t (fun _ => false) a = (if valid hm t a then (1 : ℚ) else 0) := by
  classical
  unfold score
  rw [← Finset.prod_mul_distrib]
  by_cases good : valid hm t a
  · rw [ite_eq_left good]
    apply Finset.prod_eq_one
    intro i _
    unfold inside outside
    simp only [Bool.false_eq_true, ite_false, ← Finset.prod_mul_distrib, local_zero]
    rw [Fintype.prod_bool]
    rw [ite_eq_left (good i true), ite_eq_left (good i false)]
    norm_num
  · rw [ite_eq_right good]
    unfold valid at good
    push Not at good
    obtain ⟨i,b,bad⟩ := good
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold inside outside
    simp only [Bool.false_eq_true, ite_false, ← Finset.prod_mul_distrib, local_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    exact ite_eq_right (fun e => bad e.1 e.2)

private def bit (d : Fin 2 × Fin 2) (b : Bool) := if b then d.2 else d.1
private def other (l : Fin 2) : Fin 2 := if l = 0 then 1 else 0

private theorem other_spec (l r : Fin 2) : l ≠ r ↔ r = other l := by
  fin_cases l <;> fin_cases r <;> decide

private def encode (m : ℕ) (d : Fin 2 × Fin 2) : Lab m :=
  fun s => if s.2.2 then other (bit d s.2.1) else bit d s.2.1

private def read (hm : 0 < m) (a : Lab m) : Fin 2 × Fin 2 :=
  (a (⟨0,hm⟩,false,false),a (⟨0,hm⟩,true,false))

private theorem encode_valid (hm : 0 < m) (t : Bool) (d : Fin 2 × Fin 2)
    (seam : t = true → d.1 = d.2) : valid hm t (encode m d) := by
  intro i b
  constructor
  · exact (other_spec _ _).mpr rfl
  · by_cases h : i.val + 1 < m
    · simp [encode, strand, h]
    · cases t <;> cases b <;> simp [encode, strand, h, bit] at seam ⊢ <;> simp [seam]

private theorem reconstruct (hm : 0 < m) (t : Bool) (a : Lab m) (ok : valid hm t a) :
    (t = true → (read hm a).1 = (read hm a).2) ∧ encode m (read hm a) = a := by
  have flat (i : Fin m) (b : Bool) : a (i,b,false) = bit (read hm a) b := by
    obtain ⟨k,hk⟩ := i
    induction k with
    | zero => cases b <;> rfl
    | succ k ih =>
      have lt : k < m := by omega
      have e := (ok ⟨k,lt⟩ b).2
      have link : a (⟨k,lt⟩,b,false) = a (⟨k+1,hk⟩,b,false) := by
        simpa [nextCol, strand, hk] using e
      exact link.symm.trans (ih lt)
  constructor
  · intro ht
    let i : Fin m := ⟨m-1, by omega⟩
    have last : ¬ i.val + 1 < m := by dsimp [i]; omega
    have e := (ok i false).2
    rw [flat, flat] at e
    simpa [strand, last, ht, bit] using e
  · funext ⟨i,b,u⟩
    cases u
    · exact (flat i b).symm
    · have h := (other_spec _ _).mp (ok i b).1
      rw [flat] at h
      exact h.symm

-- The straight seam admits all four first-column colourings. The crossed
-- seam admits only the two colourings in which the strands agree.
private theorem zero_sum (hm : 0 < m) (t : Bool) :
    (∑ a, score hm t (fun _ => false) a) = if t then 2 else 4 := by
  classical
  calc
    _ = ∑ _a ∈ Finset.univ.filter (valid hm t), (1 : ℚ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => zero_score hm t a
    _ = ∑ _d ∈ Finset.univ.filter
          (fun d : Fin 2 × Fin 2 => t = true → d.1 = d.2), (1 : ℚ) := by
      refine Finset.sum_bij' (fun a _ => read hm a) (fun d _ => encode m d) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (reconstruct hm t a (Finset.mem_filter.mp ha).2).1⟩
      · intro d hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          encode_valid hm t d (Finset.mem_filter.mp hd).2⟩
      · intro a ha
        exact (reconstruct hm t a (Finset.mem_filter.mp ha).2).2
      · intro d _
        rfl
      · intros
        rfl
    _ = _ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      cases t <;> norm_num [Fin.sum_univ_two]

end TwoSeams

open TwoSeams in

theorem OG.S834d13f3aa7cdaff64b5119d32165416 : ∀ m : ℕ, let w := fun (x : Fin m → Bool) (p : Equiv.Perm (Fin m × Bool × Bool)) => ∑ a : Fin m × Bool × Bool → Fin 2, (∏ i : Fin m, ∏ b : Bool, if x i then ((a (i,false,b)).val : ℚ) - (a (i,true,b)).val else ((a (i,b,false)).val : ℚ) - (a (i,b,true)).val) * ∏ i : Fin m, ∏ b : Bool, (((a (p (i,b,false))).val : ℚ) - (a (p (i,b,true))).val); 0 < m → ∃ p q : Equiv.Perm (Fin m × Bool × Bool), ∀ x : Fin m → Bool, (1/6 : ℚ) * w x p + (1/6 : ℚ) * w x q = (if x = (fun _ => false) then 1 else 0) := by
  intro m w hm
  refine ⟨matching hm false, matching hm true, ?_⟩
  intro x
  have asScore (t : Bool) : w x (matching hm t) = ∑ a, score hm t x a := by
    rfl
  rw [asScore, asScore]
  by_cases allZero : x = (fun _ => false)
  · subst x
    rw [zero_sum, zero_sum]
    norm_num
  · have one : ∃ j, x j = true := by
      by_contra! h
      exact allZero (funext fun j => by simpa using h j)
    obtain ⟨j, hj⟩ := one
    rw [cancellation hm x j hj, ite_eq_right allZero]
    ring
