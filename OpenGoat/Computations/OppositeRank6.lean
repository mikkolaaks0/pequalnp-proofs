import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

/-!
# A rank obstruction for opposite three-coordinate scans

A marked letter on the left cannot have rank at most one if two
right-hand mark updates share a column or a row. This applies when
each of the three updates shares one of the blank update's factors.
The only words tested are coloured singletons, pairs and mixed
triples. Thus the obstruction applies both to the blank-free triple
test and to the one-or-two-keeps test. No blank tests are needed.

The stronger intermediate conclusion describes the right reader
when a rank-one left flag is postulated. Every right flag is then
scalar, and every right update row sees the other two starts.
-/
namespace OppositeRank

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev W (n : ℕ) := Fin n → ℤ
abbrev V := W 3
abbrev Mat (n : ℕ) := Fin n → W n
abbrev EndW (n : ℕ) := W n →ₗ[ℤ] W n
abbrev Test := V →ₗ[ℤ] ℤ
abbrev Out (n : ℕ) := K → W n →ₗ[ℤ] Test
abbrev D : L := (none,false)
abbrev U : L := (none,true)
abbrev F (i : K) : L := (some i,false)
abbrev G (i : K) : L := (some i,true)

variable {n : ℕ}

-- Two distinguished states and one nonzero state invisible to both
-- tests exhaust the three available coordinates.
theorem span (a b p : V) (f g h : Test)
    (fa : f a ≠ 0) (fb : f b = 0) (fp : f p = 0)
    (ga : g a = 0) (gb : g b ≠ 0) (gp : g p = 0)
    (np : p ≠ 0) (ha : h a = 0) (hb : h b = 0) (hp : h p = 0)
    (x : V) : h x = 0 := by
  by_contra nx
  let v : Fin 4 → V := ![p,a,b,x]
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have rel (l : Test) : w 0 * l p + (w 1 * l a + (w 2 * l b + w 3 * l x)) = 0 := by
      have e := congrArg l hw
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,v] using e
    have h3 : w 3 = 0 := by
      have e := rel h
      rw [hp,ha,hb] at e
      exact (mul_eq_zero.mp (show w 3 * h x = 0 by simpa using e)).resolve_right nx
    have h1 : w 1 = 0 := by
      have e := rel f
      rw [fp,fb,h3] at e
      exact (mul_eq_zero.mp (show w 1 * f a = 0 by simpa using e)).resolve_right fa
    have h2 : w 2 = 0 := by
      have e := rel g
      rw [gp,ga,h3] at e
      exact (mul_eq_zero.mp (show w 2 * g b = 0 by simpa using e)).resolve_right gb
    have h0 : w 0 = 0 := by
      by_contra h0
      apply np
      funext i
      have hp0 : w 0 • p = 0 := by simpa [Fin.sum_univ_succ,v,h1,h2,h3] using hw
      have e : w 0 * p i = 0 := congrFun hp0 i
      exact (mul_eq_zero.mp e).resolve_left h0
    intro j
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have n4 := li.fintype_card_le_finrank
  simp only [V,W,Module.finrank_pi,Fintype.card_fin] at n4
  exact (by decide : ¬ (4 : ℕ) ≤ 3) n4

def go (A : L → EndW n) (x : W n) (w : List L) :=
  w.foldl (fun z e => A e z) x

def good (w : List L) (k : K) := ∀ e ∈ w, e.2 = true ∨ e.1 = some k


-- A triangular table of four independent columns cannot fit.
theorem triangle (a b c d : V) (f g h k : Test)
    (fa : f a ≠ 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ha : h a = 0) (hb : h b = 0) (hc : h c ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c = 0) (kd : k d ≠ 0) : False := by
  let v : Fin 4 → V := ![a,b,c,d]
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have rel (l : Test) : w 0 * l a + (w 1 * l b + (w 2 * l c + w 3 * l d)) = 0 := by
      have e := congrArg l hw
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,v] using e
    have h3 : w 3 = 0 := by
      have e := rel k
      rw [ka,kb,kc] at e
      exact (mul_eq_zero.mp (show w 3 * k d = 0 by simpa using e)).resolve_right kd
    have h2 : w 2 = 0 := by
      have e := rel h
      rw [ha,hb,h3] at e
      exact (mul_eq_zero.mp (show w 2 * h c = 0 by simpa using e)).resolve_right hc
    have h1 : w 1 = 0 := by
      have e := rel g
      rw [ga,h2,h3] at e
      exact (mul_eq_zero.mp (show w 1 * g b = 0 by simpa using e)).resolve_right gb
    have h0 : w 0 = 0 := by
      have e := rel f
      rw [h1,h2,h3] at e
      exact (mul_eq_zero.mp (show w 0 * f a = 0 by simpa using e)).resolve_right fa
    intro j
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have n4 := li.fintype_card_le_finrank
  simp only [V,W,Module.finrank_pi,Fintype.card_fin] at n4
  exact (by decide : ¬ (4 : ℕ) ≤ 3) n4

def right (C : Out 3) (i : K) (z : V) : Test where
  toFun w := C i w z
  map_add' a b := by rw [map_add,LinearMap.add_apply]
  map_smul' a b := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]


theorem rigid (a b c : V) (f g k : Test)
    (fa : f a ≠ 0) (fb : f b = 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c ≠ 0)
    (z : V) (fz : f z = 0) (gz : g z = 0) (kz : k z = 0) : z = 0 := by
  by_contra nz
  exact kc (span a b z f g k fa fb fz ga gb gz nz ka kb kz c)

theorem basis (a b c : V) (f g k : Test)
    (fa : f a ≠ 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c ≠ 0)
    (l : Test) (la : l a = 0) (lb : l b = 0) (lc : l c = 0) (z : V) : l z = 0 := by
  by_contra n
  exact triangle a b c z f g k l fa ga gb ka kb kc la lb lc n

def action (T : Mat n) : EndW n where
  toFun x i := ∑ j, T i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring


-- Cross multiplication lets us use the rational rank hypothesis
-- without changing the state space used for the word tests.
theorem onLine (M : Mat 3)
    (rank : ∃ u : K → ℚ, ∀ z, ∃ a : ℚ,
      ((Matrix.of M).map (Int.castRingHom ℚ)).mulVec z = a • u)
    (x z : V) (i : K) :
    action M x i • action M z = action M z i • action M x := by
  obtain ⟨u,h⟩ := rank
  have move (t : V) : ∃ a : ℚ, ∀ j, (action M t j : ℚ) = a * u j := by
    obtain ⟨a,e⟩ := h (fun j => (t j : ℚ))
    refine ⟨a, fun j => ?_⟩
    have eq := congrFun e j
    change (∑ k : K, (M j k : ℚ) * (t k : ℚ)) = a * u j at eq
    change ((∑ k : K, M j k * t k : ℤ) : ℚ) = _
    rw [Int.cast_sum, ← eq]
    exact Finset.sum_congr rfl fun k _ => Int.cast_mul _ _
  obtain ⟨a,ha⟩ := move x
  obtain ⟨b,hb⟩ := move z
  funext j
  change action M x i * action M z j = action M z i * action M x j
  rw [← Int.cast_inj (α := ℚ),Int.cast_mul,Int.cast_mul,ha,ha,hb,hb]
  ring


def Axis (κ : K → Test) (i : K) (z : V) : Prop :=
  κ i z ≠ 0 ∧ ∀ k, k ≠ i → κ k z = 0

def Full (κ : K → Test) (z : V) : Prop := ∀ i, κ i z ≠ 0

-- A triple of separated starts determines every linear test.
theorem determined (κ : K → Test) (b : K → V) (sep : ∀ i, Axis κ i (b i))
    (f : Test) (h : ∀ i, f (b i) = 0) (z : V) : f z = 0 :=
  basis (b 0) (b 1) (b 2) (κ 0) (κ 1) (κ 2)
    (sep 0).1 ((sep 0).2 1 (by decide)) (sep 1).1
    ((sep 0).2 2 (by decide)) ((sep 1).2 2 (by decide)) (sep 2).1
    f (h 0) (h 1) (h 2) z

theorem noInvisible (κ : K → Test) (b : K → V) (sep : ∀ i, Axis κ i (b i))
    (z : V) (h : ∀ i, κ i z = 0) : z = 0 :=
  rigid (b 0) (b 1) (b 2) (κ 0) (κ 1) (κ 2)
    (sep 0).1 ((sep 1).2 0 (by decide)) ((sep 0).2 1 (by decide))
    (sep 1).1 ((sep 0).2 2 (by decide)) ((sep 1).2 2 (by decide))
    (sep 2).1 z (h 0) (h 1) (h 2)

theorem diagonal (κ : K → Test) (b : K → V) (sep : ∀ i, Axis κ i (b i))
    (H : EndW 3) (hd : ∀ i, Axis κ i (H (b i))) (i : K) (z : V) :
    κ i (H z) * κ i (b i) = κ i z * κ i (H (b i)) := by
  let f : Test := (κ i (b i)) • ((κ i).comp H) - (κ i (H (b i))) • (κ i)
  have blind (j : K) : f (b j) = 0 := by
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    by_cases h : i = j
    · subst j; ring
    · rw [(hd j).2 i h,(sep j).2 i h,mul_zero,mul_zero,sub_self]
  have e := determined κ b sep f blind z
  simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul] at e
  rw [mul_comm,mul_comm (κ i z)]
  exact sub_eq_zero.mp e

-- H consists of the marked transitions and T of the kept ones.
-- For each i, replacing z by H j z before T i leaves an i-output.
-- Two components other than i must therefore change in the same
-- ratio. Using all three choices of i fixes every ratio.
theorem scalarFlags (κ : K → Test) (T H : K → EndW 3)
    (d : K → V) (r : K → Test) (z : V)
    (step : ∀ i t, H i t = T i t + r i t • d i)
    (start : Full κ z) (marked : ∀ j, Full κ (H j z))
    (sep : ∀ i, Axis κ i (T i z))
    (hd : ∀ j i, Axis κ i (H j (T i z)))
    (tail : ∀ i j, Axis κ i (T i (H j z))) :
    ∀ j t, κ 0 z • H j t = κ 0 (H j z) • t := by
  let b := fun i => T i z
  have diag (j i : K) (t : V) := diagonal κ b sep (H j) (hd j) i t
  have off (i k : K) (hi : k ≠ i) : κ k (H i z) = r i z * κ k (d i) := by
    rw [step,map_add,map_smul,smul_eq_mul,(sep i).2 k hi,zero_add]
  have sees (i : K) : r i z ≠ 0 := by
    obtain ⟨k,hk⟩ := (by decide : ∀ i : K, ∃ k : K, k ≠ i) i
    intro e
    exact marked i k (by rw [off i k hk,e,zero_mul])
  have ratio (i j k : K) (hi : k ≠ i) :
      r i z * κ k (H j z) = r i (H j z) * κ k z := by
    let a := r i z • H j z - r i (H j z) • z
    have old : κ k (H i a) = 0 := by
      have off' : κ k (H i (H j z)) = r i (H j z) * κ k (d i) := by
        rw [step i (H j z),map_add,map_smul,smul_eq_mul,(tail i j).2 k hi,zero_add]
      simp only [a,map_sub,map_smul,smul_eq_mul]
      rw [off i k hi,off']
      ring
    have h := diag i k a
    rw [old,zero_mul] at h
    have kill := (mul_eq_zero.mp h.symm).resolve_right (hd i k).1
    simp only [a,map_sub,map_smul,smul_eq_mul] at kill
    exact sub_eq_zero.mp kill
  have same (j k : K) : κ 0 z * κ k (H j z) = κ 0 (H j z) * κ k z := by
    obtain ⟨i,h₁,h₂⟩ :=
      (by decide : ∀ k : K, ∃ i : K, (0 : K) ≠ i ∧ k ≠ i) k
    apply mul_left_cancel₀ (sees i)
    rw [mul_left_comm,ratio i j k h₂,← mul_assoc, mul_comm (κ 0 z),
      ← ratio i j 0 h₁,mul_assoc]
  intro j t
  apply sub_eq_zero.mp
  apply noInvisible κ b sep
  intro k
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero]
  apply mul_right_cancel₀ (start k)
  apply mul_right_cancel₀ (sep k).1
  calc
    _ = κ 0 z * (κ k (H j t) * κ k (b k)) * κ k z := by dsimp [b]; ring
    _ = κ 0 z * (κ k t * κ k (H j (b k))) * κ k z := by rw [diag]
    _ = κ 0 z * (κ k z * κ k (H j (b k))) * κ k t := by ring
    _ = κ 0 z * (κ k (H j z) * κ k (b k)) * κ k t := by rw [← diag]
    _ = (κ 0 z * κ k (H j z)) * κ k (b k) * κ k t := by ring
    _ = _ := by rw [same]; dsimp [b]; ring


-- We only need words with colours, and among triples only those
-- with at least one keep and one flag.
def Probe (w : List L) : Prop :=
  (∀ a ∈ w, a.1 ≠ none) ∧ (w.length ≤ 2 ∨
    (w.length = 3 ∧ (∃ e ∈ w, e.2 = true) ∧ ∃ e ∈ w, e.2 = false))

def Correct (A B : L → EndW 3) (x y : V) (C : Out 3) : Prop :=
  ∀ w : List L, Probe w → ∀ k : K,
    C k (go B y w.reverse) (go A x w) ≠ 0 ↔ good w k

set_option maxHeartbeats 4800000 in
theorem distinctFactors (A B : L → EndW 3) (x y : V) (C : Out 3)
    (d : K → V) (r : K → Test)
    (step : ∀ i t, B (G i) t = B (F i) t + r i t • d i)
    (ok : Correct A B x y C)
    (m : K) (line : ∀ z : V, ∀ i : K,
      A (G m) x i • A (G m) z = A (G m) z i • A (G m) x) :
    ∀ i j, i ≠ j → d i ≠ d j ∧ r i ≠ r j := by
  let J := A (G m)
  let p := J x
  let T := fun i => B (F i)
  let H := fun i => B (G i)
  let z := H m y
  let κ := fun i => right C i p
  let b := fun i => T i z
  have move (i : K) (w : V) : H i w = T i w + r i w • d i := step i w
  have live (w : List L) (c : K) (h : Probe w) (g : good w c) :
      C c (go B y w.reverse) (go A x w) ≠ 0 := (ok w h c).2 g
  have dead (w : List L) (c : K) (h : Probe w) (g : ¬good w c) :
      C c (go B y w.reverse) (go A x w) = 0 :=
    not_ne_iff.mp fun e => g ((ok w h c).1 e)
  have init : Full κ z := fun i =>
    live [G m] i (by simp [Probe,G]) (by simp [good,G])
  have pn : p ≠ 0 := by
    intro e
    exact init 0 (show C 0 z p = 0 by rw [e,map_zero])
  have see (a t : V) (k : K) (hit : C k t (J a) ≠ 0) : κ k t ≠ 0 := by
    intro miss
    apply pn
    funext i
    have eq : p i • J a = J a i • p := line a i
    have e := congrArg (C k t) eq
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,show C k t p = 0 from miss,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hit
  have isolate (a t : V) (i : K) (hit : C i t (J a) ≠ 0)
      (miss : ∀ k, k ≠ i → C k t (J a) = 0) : Axis κ i t := by
    refine ⟨see a t i hit, ?_⟩
    intro k hk
    by_contra active
    apply hit
    have ne : J a = 0 := by
      funext j
      have eq : p j • J a = J a j • p := line a j
      have e := congrArg (C k t) eq
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,miss k hk,mul_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_right active
    rw [ne,map_zero]
  -- Postfix the same flag G m. All remaining dependence on the
  -- colour is now visible in the three rows κ on the right.
  have mark (j : K) : Full κ (H j z) := fun k =>
    see (A (G j) x) _ k (live [G j,G m] k (by simp [Probe,G]) (by simp [good,G]))
  have sep (i : K) : Axis κ i (b i) := by
    apply isolate (A (F i) x)
    · exact live [F i,G m] i (by simp [Probe,F,G]) (by simp [good,F,G])
    · intro k hk
      exact dead [F i,G m] k (by simp [Probe,F,G]) (by simp [good,F,G,Ne.symm hk])
  have diag (j i : K) : Axis κ i (H j (b i)) := by
    apply isolate (A (F i) (A (G j) x))
    · exact live [G j,F i,G m] i (by simp [Probe,F,G]) (by simp [good,F,G])
    · intro k hk
      exact dead [G j,F i,G m] k (by simp [Probe,F,G]) (by simp [good,F,G,Ne.symm hk])
  have tail (i j : K) : Axis κ i (T i (H j z)) := by
    apply isolate (A (G j) (A (F i) x))
    · exact live [F i,G j,G m] i (by simp [Probe,F,G]) (by simp [good,F,G])
    · intro k hk
      exact dead [F i,G j,G m] k (by simp [Probe,F,G]) (by simp [good,F,G,Ne.symm hk])
  have rep (i : K) : Axis κ i (T i (b i)) := by
    apply isolate (A (F i) (A (F i) x))
    · exact live [F i,F i,G m] i (by simp [Probe,F,G]) (by simp [good,F,G])
    · intro k hk
      exact dead [F i,F i,G m] k (by simp [Probe,F,G]) (by simp [good,F,G,Ne.symm hk])
  have scalar := scalarFlags κ T H d r z move init mark sep diag tail
  have comm (j : K) : H m (T j y) = b j := by
    have e : κ 0 z • H m (T j y) = κ 0 z • T j (H m y) := by
      symm
      rw [← map_smul,scalar,map_smul,scalar]
    funext k
    exact mul_left_cancel₀ (init 0) (show κ 0 z * H m (T j y) k =
      κ 0 z * b j k from congrFun e k)
  have transport (i : K) (a : V) (f : Test) : f (H i a) = 0 ↔ f a = 0 := by
    have e := congrArg f (scalar i a)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
    constructor
    · intro lost
      rw [lost,mul_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (mark i 0)
    · intro lost
      rw [lost,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (init 0)
  intro i j ij
  obtain ⟨k,ki,kj⟩ :=
    (by decide : ∀ i j : K, ∃ k : K, k ≠ i ∧ k ≠ j) i j
  have vd : r j z * κ k (d j) ≠ 0 := by
    have e := mark j k
    rw [move,map_add,map_smul,smul_eq_mul,show κ k (T j z) = 0 from (sep j).2 k kj,
      zero_add] at e
    exact e
  constructor
  · -- The functional f kills z and the j-axis, but not the i-axis.
    intro same
    let f : Test := (κ k z) • (κ i) - (κ i z) • (κ k)
    have fz : f z = 0 := by
      simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    have fj : f (T j z) = 0 := by
      change f (b j) = 0
      simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
        (sep j).2 i ij,(sep j).2 k kj,mul_zero,sub_self]
    have fi : f (T i z) ≠ 0 := by
      change f (b i) ≠ 0
      simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
        (sep i).2 k ki,mul_zero,sub_zero]
      exact mul_ne_zero (init k) (sep i).1
    have ej := (transport j z f).2 fz
    rw [move,map_add,map_smul,smul_eq_mul,fj,zero_add] at ej
    have fd := (mul_eq_zero.mp ej).resolve_left (fun h => vd (by rw [h,zero_mul]))
    have ei := (transport i z f).2 fz
    rw [move,map_add,map_smul,smul_eq_mul,same,fd,mul_zero,add_zero] at ei
    exact fi ei
  · -- A shared row would give identical right directions for
    -- [G m, F j] and [F i, G m, F j]. The left directions already
    -- agree by the rank hypothesis. Only the first word is clean.
    intro same
    have e : κ k (H j (b j)) = 0 := (diag j j).2 k kj
    rw [move,map_add,map_smul,smul_eq_mul,(rep j).2 k kj,zero_add] at e
    have zb := (mul_eq_zero.mp e).resolve_right (fun h => vd (by rw [h,mul_zero]))
    have eq : H i (b j) = T i (b j) := by
      rw [move,same,zb,zero_smul,add_zero]
    have hit : C j (H m (T j y)) (A (F j) p) ≠ 0 :=
      live [G m,F j] j (by simp [Probe,F,G]) (by simp [good,F,G])
    have miss : C j (T i (H m (T j y))) (A (F j) (J (A (F i) x))) = 0 :=
      dead [F i,G m,F j] j (by simp [Probe,F,G]) (by simp [good,F,G,ij])
    rw [comm] at hit miss
    rw [← eq] at miss
    have lost : C j (b j) (A (F j) (J (A (F i) x))) = 0 :=
      (transport i (b j) (right C j (A (F j) (J (A (F i) x))))).1 miss
    have li : C i (b i) (J (A (F i) x)) ≠ 0 :=
      live [F i,G m] i (by simp [Probe,F,G]) (by simp [good,F,G])
    apply li
    have stop : J (A (F i) x) = 0 := by
      funext h
      have e' : p h • J (A (F i) x) = J (A (F i) x) h • p := line _ h
      have l := congrArg ((C j (b j)).comp (A (F j))) e'
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,LinearMap.comp_apply,LinearMap.comp_apply,
        lost,mul_zero] at l
      exact (mul_eq_zero.mp l.symm).resolve_right hit
    rw [stop,map_zero]


-- In particular, if every right colour has either the common
-- column or the common row, one of those factors occurs twice.
theorem repeated (d : K → V) (r : K → Test) (u : V) (v : Test)
    (share : ∀ i, d i = u ∨ r i = v) :
    ∃ i j : K, i ≠ j ∧ (d i = d j ∨ r i = r j) := by
  rcases share 0 with a|a <;> rcases share 1 with b|b
  · exact ⟨0,1,by decide,Or.inl (a.trans b.symm)⟩
  · rcases share 2 with c|c
    · exact ⟨0,2,by decide,Or.inl (a.trans c.symm)⟩
    · exact ⟨1,2,by decide,Or.inr (b.trans c.symm)⟩
  · rcases share 2 with c|c
    · exact ⟨1,2,by decide,Or.inl (b.trans c.symm)⟩
    · exact ⟨0,2,by decide,Or.inr (a.trans c.symm)⟩
  · exact ⟨0,1,by decide,Or.inr (a.trans b.symm)⟩

-- Coordinate form over integers, with rank tested over the rationals.
-- In a fitted reader a cut at zero gives the shared row, while a
-- cut after all the colour reads gives the shared column.
theorem flagRank (A : L → Mat 3) (B : L → EndW 3) (x y : V) (C : Out 3)
    (d : K → V) (r : K → Test)
    (step : ∀ i t, B (G i) t = B (F i) t + r i t • d i)
    (twice : ∃ i j : K, i ≠ j ∧ (d i = d j ∨ r i = r j))
    (ok : Correct (fun l => action (A l)) B x y C)
    (m : K) :
    ¬ ∃ u : K → ℚ, ∀ z, ∃ a : ℚ,
      ((Matrix.of (A (G m))).map (Int.castRingHom ℚ)).mulVec z = a • u := by
  intro small
  obtain ⟨i,j,ij,same⟩ := twice
  have pair := distinctFactors (fun l => action (A l)) B x y C d r
    step ok m (onLine (A (G m)) small x) i j ij
  exact same.elim pair.1 pair.2

end OppositeRank
