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
No two three-coordinate forward readers can pass the blank-free
triple tests if the right reader has the same transitions for
red, blue and blank (for each flag). No cut positions are used. The coordinate definitions follow SharpThree.
-/
namespace TwoMisses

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

theorem separate (P M : EndW 3) (u : V) (v : Test)
    (step : ∀ z, M z = P z + v z • u) (a b : V) (f g : Test)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0) (gb : g (M b) ≠ 0)
    (za : f (P a) = 0) (zb : f (P b) = 0) (zg : g (P b) = 0) : False := by
  rw [step,map_add,map_smul,smul_eq_mul,za,zero_add] at fa
  rw [step,map_add,map_smul,smul_eq_mul,zb,zero_add] at fb
  rw [step,map_add,map_smul,smul_eq_mul,zg,zero_add] at gb
  have fu : f u ≠ 0 := fun h => fa (by rw [h,mul_zero])
  have vb := (mul_eq_zero.mp fb).resolve_right fu
  exact gb (by rw [vb,zero_mul])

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

theorem dependent (a b c d : V) (f g : Test)
    (fa : f a = 0) (fb : f b = 0) (fc : f c ≠ 0)
    (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) (gd : g d ≠ 0) :
    ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r • a + s • b = 0 := by
  by_contra n
  let v : Fin 4 → V := ![a,b,c,d]
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have rel (l : Test) : w 0 * l a + (w 1 * l b + (w 2 * l c + w 3 * l d)) = 0 := by
      have e := congrArg l hw
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,v] using e
    have h3 : w 3 = 0 := by
      have e := rel g
      rw [ga,gb,gc] at e
      exact (mul_eq_zero.mp (show w 3 * g d = 0 by simpa using e)).resolve_right gd
    have h2 : w 2 = 0 := by
      have e := rel f
      rw [fa,fb,h3] at e
      exact (mul_eq_zero.mp (show w 2 * f c = 0 by simpa using e)).resolve_right fc
    have h01 : w 0 • a + w 1 • b = 0 := by
      simpa [Fin.sum_univ_succ,v,h2,h3] using hw
    have h0 : w 0 = 0 := by
      by_contra u
      exact n ⟨_,_,Or.inl u,h01⟩
    have h1 : w 1 = 0 := by
      by_contra u
      exact n ⟨_,_,Or.inr u,h01⟩
    intro j
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have n4 := li.fintype_card_le_finrank
  simp only [V,W,Module.finrank_pi,Fintype.card_fin] at n4
  exact (by decide : ¬ (4 : ℕ) ≤ 3) n4

theorem along (a b c d : V) (f g h k : Test)
    (fa : f a = 0) (fb : f b = 0) (fc : f c ≠ 0)
    (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) (gd : g d ≠ 0)
    (ka : k a ≠ 0) (ha : h a = 0) : h b = 0 := by
  by_contra hb
  exact triangle a b c d k h f g ka ha hb fa fb fc ga gb gc gd

def right (C : Out 3) (i : K) (z : V) : Test where
  toFun w := C i w z
  map_add' a b := by rw [map_add,LinearMap.add_apply]
  map_smul' a b := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]


abbrev Form := V →ₗ[ℤ] Test

def atState (f : Form) (z : V) : Test where
  toFun w := f w z
  map_add' a b := by rw [map_add,LinearMap.add_apply]
  map_smul' a b := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]

-- Every test killing the two displayed states kills the whole
-- plane on which the third functional vanishes.
theorem onPlane (a b c : V) (f g k : Test)
    (fa : f a ≠ 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c ≠ 0)
    (l : Test) (la : l a = 0) (lb : l b = 0) (z : V) (kz : k z = 0) : l z = 0 := by
  by_contra n
  exact triangle a b z c f g l k fa ga gb la lb n ka kb kz kc

theorem block (a b : V) (f g : Test) (e : f a ≠ 0) (z : f b = 0)
    (h : g a = 0) (k : g b ≠ 0) (p q : ℤ)
    (i : p • a + q • b = 0) : p = 0 ∧ q = 0 := by
  constructor
  · have l := congrArg f i
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,z,mul_zero,
      add_zero,map_zero] at l
    exact (mul_eq_zero.mp l).resolve_right e
  · have l := congrArg g i
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h,mul_zero,
      zero_add,map_zero] at l
    exact (mul_eq_zero.mp l).resolve_right k

theorem reach (P M : EndW 3) (u a b : V) (v f g : Test)
    (step : ∀ z, M z = P z + v z • u)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0)
    (ga : g (M a) = 0) (gb : g (M b) ≠ 0)
    (dep : ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r • P a + s • P b = 0)
    (l : Test) (la : l (M a) = 0) (lb : l (M b) = 0) : l u = 0 := by
  obtain ⟨r,s,n,e⟩ := dep
  let k := r * v a + s * v b
  have eq : r • M a + s • M b = k • u := by
    rw [step,step,smul_add,smul_add,add_add_add_comm,e,zero_add,smul_smul,smul_smul,
      ← add_smul]
  have nk : k ≠ 0 := by
    intro z
    rw [z,zero_smul] at eq
    obtain ⟨r0,s0⟩ := block _ _ f g fa fb ga gb r s eq
    exact n.elim (fun h => h r0) (fun h => h s0)
  have h := congrArg l eq
  rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,la,lb,
    mul_zero,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left nk


-- Either red or blue plays the role of the second colour in this
-- argument. A nonzero third test on its doubleton gives an obstruction.
set_option maxHeartbeats 5000000 in
theorem adverse (P Q J L' : EndW 3) (a b o t s h r w u d : V)
    (f g k : Form) (p q : Test)
    (up : ∀ z, J z = P z + p z • u) (uq : ∀ z, L' z = Q z + q z • d)
    (blank : ∀ z, k s z = 0)
    (cut : ∀ z, f s z = 0 → g s z = 0 → k h z = 0)
    (fa : f t a ≠ 0) (ga : g t a = 0) (ka : k t a = 0)
    (gb : g t b ≠ 0) (kb : k t b = 0)
    (fpa : f s (P a) ≠ 0) (gpa : g s (P a) = 0)
    (fpb : f s (P b) = 0) (gpb : g s (P b) = 0)
    (fqa : f s (Q a) = 0) (gqa : g s (Q a) = 0)
    (gqb : g s (Q b) ≠ 0)
    (kja : k h (J a) = 0) (gjb : g h (J b) ≠ 0) (kjb : k h (J b) = 0)
    (fla : f h (L' a) ≠ 0) (gla : g h (L' a) = 0) (kla : k h (L' a) = 0)
    (klb : k h (L' b) = 0)
    (oh : k h o = 0) (ot : k t o ≠ 0)
    (fjp : f r (J (P a)) ≠ 0) (gjp : g r (J (P a)) = 0) (kjp : k r (J (P a)) = 0)
    (fjq : f r (J (Q b)) = 0) (gjq : g r (J (Q b)) ≠ 0) (kjq : k r (J (Q b)) = 0)
    (fjx : f r (J (Q a)) = 0) (gjx : g r (J (Q a)) = 0) (kjx : k r (J (Q a)) = 0)
    (cross : f w (J (L' a)) ≠ 0)
    (bias : k h (Q b) ≠ 0) : False := by
  have kd : k h d ≠ 0 := by
    intro bad
    rw [uq,map_add,map_smul,smul_eq_mul,bad,mul_zero,add_zero] at klb
    exact bias klb
  have qe : q a = 0 := by
    rw [uq,map_add,map_smul,smul_eq_mul,cut _ fqa gqa,zero_add] at kla
    exact (mul_eq_zero.mp kla).resolve_right kd
  have eqq : L' a = Q a := by rw [uq,qe,zero_smul,add_zero]
  rw [eqq] at fla gla cross
  have quiet : g h (P b) = 0 :=
    along (Q a) (P b) (P a) (Q b) (f s) (g s) (g h) (f h)
      fqa fpb fpa gqa gpb gpa gqb fla gla
  have pb : p b ≠ 0 := by
    intro z
    rw [up,z,zero_smul,add_zero] at gjb
    exact gjb quiet
  have ku : k h u = 0 := by
    rw [up,map_add,map_smul,smul_eq_mul,cut _ fpb gpb,zero_add] at kjb
    exact (mul_eq_zero.mp kjb).resolve_left pb
  have kpa : k h (P a) = 0 := by
    have e := kja
    rw [up,map_add,map_smul,smul_eq_mul,ku,mul_zero,add_zero] at e
    exact e
  have n : J (Q a) ≠ 0 := fun lost => cross (by rw [lost,map_zero])
  have dark : ∀ i, k r i = 0 :=
    span (J (P a)) (J (Q b)) (J (Q a)) (f r) (g r) (k r)
      fjp fjq fjx gjp gjq gjx n kjp kjq kjx
  have atRight (i : V) (ki : k h i = 0) : g r i = 0 := by
    have gs : g s i = 0 := by
      by_contra ng
      exact triangle (Q a) (P a) i (Q b) (f h) (f s) (g s) (k h)
        fla fqa fpa gqa gpa ng (cut _ fqa gqa) kpa ki bias
    exact along s r h t (atState k (Q b)) (atState k o) (atState g i) (atState f (P a))
      (blank _) (dark _) bias (blank _) (dark _) oh ot fpa gs
  have push (i : V) (ki : k h (J i) = 0) : k h i = 0 := by
    by_contra ni
    exact triangle (Q a) (P a) i (Q b) (f h) (f s) (k h) ((g r).comp J)
      fla fqa fpa (cut _ fqa gqa) kpa ni gjx gjp (atRight _ ki) gjq
  exact triangle a b o (Q b) (f t) (g t) (k t) (k h)
    fa ga gb ka kb ot (push _ kja) (push _ kjb) oh bias

set_option maxHeartbeats 10000000 in
theorem noBare (A B : L → EndW 3) (x u y d u0 u1 : V)
    (C : Out 3) (v v0 v1 r : Test)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D)
    (hd : B (G 0) = B U) (he : B (G 1) = B U)
    (lm : ∀ z, A U z = A D z + v z • u)
    (l0 : ∀ z, A (G 0) z = A (F 0) z + v0 z • u0)
    (l1 : ∀ z, A (G 1) z = A (F 1) z + v1 z • u1)
    (rm : ∀ z, B U z = B D z + r z • d)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) →
      ∀ k : K, C k (go B y w) (go A x w) ≠ 0 ↔ good w k) : False := by
  have live (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : good w k) : C k (go B y w) (go A x w) ≠ 0 :=
    (ok w h l k).2 e
  have dead (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : ¬ good w k) : C k (go B y w) (go A x w) = 0 :=
    not_ne_iff.mp (fun h' => e ((ok w h l k).1 h'))
  let p := A D x
  let a := A (F 0) x
  let b := A (F 1) x
  let t := B D y
  let s := B D t
  let h := B U t
  have p0 : C 0 (B D y) (A D x) = 0 := by
    simpa [go] using dead [D] 0 (by decide) (by decide) (by unfold good; decide)
  have p1 : C 1 (B D y) (A D x) = 0 := by
    simpa [go] using dead [D] 1 (by decide) (by decide) (by unfold good; decide)
  have p2 : C 2 (B D y) (A D x) = 0 := by
    simpa [go] using dead [D] 2 (by decide) (by decide) (by unfold good; decide)
  have a0 : C 0 (B D y) (A (F 0) x) ≠ 0 := by
    simpa [go,hb] using live [F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have a1 : C 1 (B D y) (A (F 0) x) = 0 := by
    simpa [go,hb] using dead [F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have a2 : C 2 (B D y) (A (F 0) x) = 0 := by
    simpa [go,hb] using dead [F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have b0 : C 0 (B D y) (A (F 1) x) = 0 := by
    simpa [go,hc] using dead [F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have b1 : C 1 (B D y) (A (F 1) x) ≠ 0 := by
    simpa [go,hc] using live [F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have b2 : C 2 (B D y) (A (F 1) x) = 0 := by
    simpa [go,hc] using dead [F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have aa0 : C 0 (B D (B D y)) (A (F 0) (A (F 0) x)) ≠ 0 := by
    simpa [go,hb] using live [F 0,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have aa1 : C 1 (B D (B D y)) (A (F 0) (A (F 0) x)) = 0 := by
    simpa [go,hb] using dead [F 0,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have aa2 : C 2 (B D (B D y)) (A (F 0) (A (F 0) x)) = 0 := by
    simpa [go,hb] using dead [F 0,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have bb0 : C 0 (B D (B D y)) (A (F 1) (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have bb1 : C 1 (B D (B D y)) (A (F 1) (A (F 1) x)) ≠ 0 := by
    simpa [go,hc] using live [F 1,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have bb2 : C 2 (B D (B D y)) (A (F 1) (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have za0 : C 0 (B D (B D y)) (A D (A (F 0) x)) = 0 := by
    simpa [go,hb] using dead [F 0,D] 0 (by decide) (by decide) (by unfold good; decide)
  have za1 : C 1 (B D (B D y)) (A D (A (F 0) x)) = 0 := by
    simpa [go,hb] using dead [F 0,D] 1 (by decide) (by decide) (by unfold good; decide)
  have za2 : C 2 (B D (B D y)) (A D (A (F 0) x)) = 0 := by
    simpa [go,hb] using dead [F 0,D] 2 (by decide) (by decide) (by unfold good; decide)
  have zb0 : C 0 (B D (B D y)) (A D (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,D] 0 (by decide) (by decide) (by unfold good; decide)
  have zb1 : C 1 (B D (B D y)) (A D (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,D] 1 (by decide) (by decide) (by unfold good; decide)
  have zb2 : C 2 (B D (B D y)) (A D (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,D] 2 (by decide) (by decide) (by unfold good; decide)
  have ma0 : C 0 (B U (B D y)) (A U (A (F 0) x)) ≠ 0 := by
    simpa [go,hb] using live [F 0,U] 0 (by decide) (by decide) (by unfold good; decide)
  have ma1 : C 1 (B U (B D y)) (A U (A (F 0) x)) = 0 := by
    simpa [go,hb] using dead [F 0,U] 1 (by decide) (by decide) (by unfold good; decide)
  have ma2 : C 2 (B U (B D y)) (A U (A (F 0) x)) = 0 := by
    simpa [go,hb] using dead [F 0,U] 2 (by decide) (by decide) (by unfold good; decide)
  have mb0 : C 0 (B U (B D y)) (A U (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,U] 0 (by decide) (by decide) (by unfold good; decide)
  have mb1 : C 1 (B U (B D y)) (A U (A (F 1) x)) ≠ 0 := by
    simpa [go,hc] using live [F 1,U] 1 (by decide) (by decide) (by unfold good; decide)
  have mb2 : C 2 (B U (B D y)) (A U (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,U] 2 (by decide) (by decide) (by unfold good; decide)
  have ka2 : C 2 (B U (B D y)) (A (G 0) (A (F 0) x)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have kb0 : C 0 (B U (B D y)) (A (G 0) (A (F 1) x)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have kb1 : C 1 (B U (B D y)) (A (G 0) (A (F 1) x)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have kb2 : C 2 (B U (B D y)) (A (G 0) (A (F 1) x)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have kp2 : C 2 (B U (B D y)) (A (G 0) (A D x)) = 0 := by
    simpa [go,hd] using dead [D,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have kx2 : C 2 (B U y) (A (G 0) x) ≠ 0 := by
    simpa [go,hd] using live [G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have la2 : C 2 (B U (B D y)) (A (G 1) (A (F 0) x)) = 0 := by
    simpa [go,hb,he] using dead [F 0,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have lb2 : C 2 (B U (B D y)) (A (G 1) (A (F 1) x)) = 0 := by
    simpa [go,hc,he] using dead [F 1,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have ux2 : C 2 (B U y) (A U x) ≠ 0 := by
    simpa [go] using live [U] 2 (by decide) (by decide) (by unfold good; decide)
  have ab0 : C 0 (B D (B D y)) (A (F 1) (A (F 0) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have ab1 : C 1 (B D (B D y)) (A (F 1) (A (F 0) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have ba0 : C 0 (B D (B D y)) (A (F 0) (A (F 1) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have ba1 : C 1 (B D (B D y)) (A (F 0) (A (F 1) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 1 (by decide) (by decide) (by unfold good; decide)

  let m := A U a
  let n := A U b
  let o := A U x
  let P := A (F 0)
  let Q := A (F 1)
  let J := A (G 0)
  let L' := A (G 1)
  let T := B D
  let H := B U
  let f := C 0
  let g := C 1
  let k := C 2
  have i0u0 : f (H h) (J (L' a)) ≠ 0 := by
    simpa [go,hb,hd,he] using live [F 0,G 1,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have t000c0 : f (H s) (J (P a)) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,F 0,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have t000c1 : g (H s) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,F 0,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have t000c2 : k (H s) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,F 0,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have t011c0 : f (H s) (J (Q b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,F 1,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have t011c1 : g (H s) (J (Q b)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,F 1,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have t011c2 : k (H s) (J (Q b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,F 1,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have t001c0 : f (H s) (J (Q a)) = 0 := by
    simpa [go,hb,hc,hd] using dead [F 0,F 1,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have t001c1 : g (H s) (J (Q a)) = 0 := by
    simpa [go,hb,hc,hd] using dead [F 0,F 1,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have t001c2 : k (H s) (J (Q a)) = 0 := by
    simpa [go,hb,hc,hd] using dead [F 0,F 1,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have i1u1 : g (H h) (L' (J b)) ≠ 0 := by
    simpa [go,hc,hd,he] using live [F 1,G 0,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have t111c0 : f (H s) (L' (Q b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,F 1,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have t111c1 : g (H s) (L' (Q b)) ≠ 0 := by
    simpa [go,hc,he] using live [F 1,F 1,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have t111c2 : k (H s) (L' (Q b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,F 1,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have t100c0 : f (H s) (L' (P a)) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have t100c1 : g (H s) (L' (P a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,F 0,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have t100c2 : k (H s) (L' (P a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,F 0,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have t110c0 : f (H s) (L' (P b)) = 0 := by
    simpa [go,hb,hc,he] using dead [F 1,F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have t110c1 : g (H s) (L' (P b)) = 0 := by
    simpa [go,hb,hc,he] using dead [F 1,F 0,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have t110c2 : k (H s) (L' (P b)) = 0 := by
    simpa [go,hb,hc,he] using dead [F 1,F 0,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have ja0 : f h (L' a) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have ja1 : g h (L' a) = 0 := by
    simpa [go,hb,he] using dead [F 0,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have op2 : k (T (H y)) (P o) = 0 := by
    simpa [go,hb] using dead [U,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have oq2 : k (T (H y)) (Q o) = 0 := by
    simpa [go,hc] using dead [U,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have oj2 : k (H (H y)) (J o) ≠ 0 := by
    simpa [go,hd] using live [U,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have ol2 : k (H (H y)) (L' o) ≠ 0 := by
    simpa [go,he] using live [U,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have p00 : f (T s) (P (P a)) ≠ 0 := by
    simpa [go,hb] using live [F 0,F 0,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have p02 : k (T s) (P (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,F 0,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have q00 : f (T s) (Q (P a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 0,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have q02 : k (T s) (Q (P a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 0,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have p10 : f (T h) (P (J a)) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,G 0,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have p12 : k (T h) (P (J a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have q10 : f (T h) (Q (J a)) = 0 := by
    simpa [go,hb,hc,hd] using dead [F 0,G 0,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have q12 : k (T h) (Q (J a)) = 0 := by
    simpa [go,hb,hc,hd] using dead [F 0,G 0,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have j11 : g (H h) (J (J a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have j12 : k (H h) (J (J a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have l10 : f (H h) (L' (J a)) ≠ 0 := by
    simpa [go,hb,hd,he] using live [F 0,G 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have l11 : g (H h) (L' (J a)) = 0 := by
    simpa [go,hb,hd,he] using dead [F 0,G 0,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have l12 : k (H h) (L' (J a)) = 0 := by
    simpa [go,hb,hd,he] using dead [F 0,G 0,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have d11 : g (H h) (J (J b)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,G 0,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have d12 : k (H h) (J (J b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  -- Some kept-blank image is nonzero, or the update alone would
  -- need to separate the two colours.
  have split := separate (A D) (A U) u v lm a b (C 0 h) (C 1 h) ma0 mb0 mb1
  obtain ⟨old,nz,ez0,ez1,ez2⟩ :
      ∃ old, old ≠ 0 ∧ C 0 s old = 0 ∧ C 1 s old = 0 ∧ C 2 s old = 0 := by
    by_cases na : A D a = 0
    · have nb : A D b ≠ 0 := by
        intro he
        exact split (by rw [na,map_zero]) (by rw [he,map_zero]) (by rw [he,map_zero])
      exact ⟨_,nb,zb0,zb1,zb2⟩
    · exact ⟨_,na,za0,za1,za2⟩
  have blind' : ∀ q, C 2 s q = 0 :=
    span (A (F 0) a) (A (F 1) b) old (C 0 s) (C 1 s) (C 2 s)
      aa0 bb0 ez0 aa1 bb1 ez1 nz aa2 bb2 ez2
  have nr : r t ≠ 0 := by
    intro zt
    have eq : h = s := by
      dsimp only [h,s]
      rw [rm,zt,zero_smul,add_zero]
    rw [eq] at split
    exact split za0 zb0 zb1
  have px : p = 0 := by
    by_contra np
    -- At t, the red and blue starting images together with p span V.
    have base := span a b p (C 0 t) (C 1 t)
    have blind : ∀ old, C 2 t old = 0 :=
      base (C 2 t) a0 b0 p0 a1 b1 p1 np a2 b2 p2
    have kill : C 2 h (A (G 0) x) = 0 :=
      base ((C 2 h).comp (A (G 0))) a0 b0 p0 a1 b1 p1 np ka2 kb2 kp2 x
    -- The only remaining green signal comes from the right update.
    have hd' : C 2 d (A (G 0) x) = 0 := by
      dsimp only [h] at kill
      rw [rm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at kill
      have hs : C 2 (B D t) (A (G 0) x) = 0 := blind' _
      rw [hs,zero_add] at kill
      exact (mul_eq_zero.mp kill).resolve_left nr
    apply kx2
    rw [rm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hd']
    have ht : C 2 (B D y) (A (G 0) x) = 0 := blind _
    rw [ht,mul_zero,add_zero]

  have dep := dependent (A D a) (A D b) (P a) (Q b) (f s) (g s) za0 zb0 aa0 za1 zb1 aa1 bb1
  have reachU := reach (A D) (A U) u a b v (f h) (g h) lm ma0 mb0 ma1 mb1 dep
  have ox : o = v x • u := by
    change A U x = _
    rw [lm,show A D x = 0 from px,zero_add]
  have move (l : Test) (la : l m = 0) (lb : l n = 0) : l o = 0 := by
    rw [ox,map_smul,smul_eq_mul,reachU l la lb,mul_zero]
  have oh : k h o = 0 := move (k h) ma2 mb2
  have shift (l : Test) (ls : l s = 0) (lh : l h = 0) (i : V) : l (H i) = l (T i) := by
    change l (B D t) = 0 at ls
    change l (B U t) = 0 at lh
    rw [rm,map_add,map_smul,smul_eq_mul,ls,zero_add] at lh
    have nd := (mul_eq_zero.mp lh).resolve_left nr
    change l (B U i) = l (B D i)
    rw [rm,map_add,map_smul,smul_eq_mul,nd,mul_zero,add_zero]
  have ot : k t o ≠ 0 := by
    have e : k (H y) o = k (T y) o := shift (atState k o) (blind' _) oh y
    rw [← show k (H y) o = k t o from e]
    exact ux2
  have base (l : Test) (ls : l s = 0) (lh : l h = 0) (lt : l t = 0) (i : V) : l i = 0 := by
    by_contra li
    have collapse (q : Test) (qs : q s = 0) : q h = 0 := by
      by_contra qh
      exact triangle s h t i (atState f (P a)) q (atState k o) l
        aa0 qs qh (blind' _) oh ot ls lh lt li
    exact split (collapse (atState f (A D a)) za0) (collapse (atState f (A D b)) zb0)
      (collapse (atState g (A D b)) zb1)
  have hidden (l : Test) (la : l (A D a) = 0) (lb : l (A D b) = 0)
      (i : V) (fi : f s i = 0) (gi : g s i = 0) : l i = 0 := by
    by_contra li
    have collapse (j : V) (fj : f s j = 0) (gj : g s j = 0) (lj : l j = 0)
        (q : Test) : q j = 0 := by
      by_contra qj
      exact triangle j i (P a) (Q b) q l (f s) (g s) qj lj li fj fi aa0 gj gi aa1 bb1
    exact split (collapse _ za0 za1 la (f h)) (collapse _ zb0 zb1 lb (f h))
      (collapse _ zb0 zb1 lb (g h))
  have ku : k h u = 0 := reachU (k h) ma2 mb2
  have cut : ∀ i, f s i = 0 → g s i = 0 → k h i = 0 := by
    apply hidden (k h)
    · have e : k h (A U a) = 0 := ma2
      rw [lm,map_add,map_smul,smul_eq_mul,ku,mul_zero,add_zero] at e
      exact e
    · have e : k h (A U b) = 0 := mb2
      rw [lm,map_add,map_smul,smul_eq_mul,ku,mul_zero,add_zero] at e
      exact e

  have off : ∀ i, k h i = 0 := by
    have qb : k h (Q b) = 0 := by
      by_contra bias
      exact adverse P Q J L' a b o t s h (H s) (H h) u0 u1 f g k v0 v1
        l0 l1 blind' cut a0 a1 a2 b1 b2 aa0 aa1 ba0 ba1 ab0 ab1 bb1
        ka2 kb1 kb2 ja0 ja1 la2 lb2 oh ot
        t000c0 t000c1 t000c2 t011c0 t011c1 t011c2
        t001c0 t001c1 t001c2 i0u0 bias
    have pa : k h (P a) = 0 := by
      by_contra bias
      exact adverse Q P L' J b a o t s h (H s) (H h) u1 u0 g f k v1 v0
        l1 l0 blind' (fun i l e => cut i e l) b1 b0 b2 a0 a2 bb1 bb0 ab1 ab0 ba1 ba0 aa0
        lb2 ja0 la2 kb1 kb0 kb2 ka2 oh ot
        t111c1 t111c0 t111c2 t100c1 t100c0 t100c2
        t110c1 t110c0 t110c2 i1u1 bias
    exact span (P a) (Q b) old (f s) (g s) (k h)
      aa0 bb0 ez0 aa1 bb1 ez1 nz pa qb (cut _ ez0 ez1)

  -- Green now factors into one scalar on each side.
  have product_rule (i j : V) : k t o * k i j = k t j * k i o := by
    let l : Test := k t o • atState k j - k t j • atState k o
    have ls : l s = 0 := by
      change k t o * k s j - k t j * k s o = 0
      rw [show k s j = 0 from blind' _,show k s o = 0 from blind' _,mul_zero,mul_zero,sub_zero]
    have lh : l h = 0 := by
      change k t o * k h j - k t j * k h o = 0
      rw [off,off,mul_zero,mul_zero,sub_zero]
    have lt : l t = 0 := by
      change k t o * k t j - k t j * k t o = 0
      ring
    exact sub_eq_zero.mp (base l ls lh lt i)
  have both (i j : V) (nw : k i j ≠ 0) : k t j ≠ 0 ∧ k i o ≠ 0 := by
    have e := mul_ne_zero ot nw
    rw [product_rule] at e
    exact ⟨fun z => e (by rw [z,zero_mul]),fun z => e (by rw [z,mul_zero])⟩
  have noneL (i j : V) (e : k i j = 0) (n : k i o ≠ 0) : k t j = 0 := by
    have l := product_rule i j
    rw [e,mul_zero] at l
    exact (mul_eq_zero.mp l.symm).resolve_right n
  have changeR (i : V) : k (H i) o = k (T i) o := shift (atState k o) (blind' _) oh i
  obtain ⟨jo,yy⟩ := both _ _ oj2
  have lo := (both _ _ ol2).1
  rw [changeR] at yy
  have po := noneL _ _ op2 yy
  have qo := noneL _ _ oq2 yy

  -- At either possible middle right state, a live green response
  -- forces the two left flag toggles to vanish on the red state.
  have impossible (i j r : V)
      (fp : f (T r) (P i) ≠ 0) (kp : k (T r) (P i) = 0)
      (fq : f (T r) (Q i) = 0) (kq : k (T r) (Q i) = 0)
      (gj : g (H r) (J i) = 0) (kj : k (H r) (J i) = 0)
      (fl : f (H r) (L' i) ≠ 0) (gl : g (H r) (L' i) = 0) (kl : k (H r) (L' i) = 0)
      (ge : g (H r) (J j) ≠ 0) (ke : k (H r) (J j) = 0) :
      k (T r) o = 0 := by
    by_contra active
    have marked : k (H r) o ≠ 0 := by rwa [changeR]
    have pi := noneL _ _ kp active
    have qi := noneL _ _ kq active
    have ji := noneL _ _ kj marked
    have li := noneL _ _ kl marked
    have jj := noneL _ _ ke marked
    have same (X Y : EndW 3) (z : V) (l : Test)
        (upd : ∀ a, Y a = X a + l a • z) (live : k t (Y o) ≠ 0) (zero : k t (X o) = 0)
        (e : k t (X i) = 0) (e' : k t (Y i) = 0) : Y i = X i := by
      have nz : k t z ≠ 0 := by
        intro lost
        exact live (by rw [upd,map_add,map_smul,smul_eq_mul,zero,lost,mul_zero,zero_add])
      rw [upd,map_add,map_smul,smul_eq_mul,e,zero_add] at e'
      rw [upd,(mul_eq_zero.mp e').resolve_right nz,zero_smul,add_zero]
    have lj : f (T r) (L' i) = 0 := by rw [same Q L' u1 v1 l1 lo qo qi li]; exact fq
    have pj : f (T r) (J i) ≠ 0 := by rw [same P J u0 v0 l0 jo po pi ji]; exact fp
    exact triangle (L' i) (J i) (J j) o (f (H r)) (f (T r)) (g (H r)) (k t)
      fl lj pj gl gj ge li ji jj ot
  have ts := impossible (P a) (Q b) s p00 p02 q00 q02 t000c1 t000c2
    t100c0 t100c1 t100c2 t011c1 t011c2
  have th := impossible (J a) (J b) h p10 p12 q10 q12 j11 j12
    l10 l11 l12 d11 d12
  exact yy (base ((atState k o).comp T) ts th (blind' _) (H y))
def action (T : Mat n) : EndW n where
  toFun x i := ∑ j, T i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def dot (b : W n) : W n →ₗ[ℤ] ℤ where
  toFun x := ∑ j, b j * x j
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def form (C : K → Fin 3 → W n) (k : K) (y : W n) : Test where
  toFun x := ∑ i, ∑ j, C k i j * x i * y j
  map_add' x z := by
    simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def output (C : K → Fin 3 → W n) : Out n := fun k =>
  { toFun := form C k
    map_add' := by
      intro y z
      apply LinearMap.ext
      intro x
      simp only [LinearMap.add_apply,form,LinearMap.coe_mk,AddHom.coe_mk,
        Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro b y
      apply LinearMap.ext
      intro x
      simp only [LinearMap.smul_apply,form,LinearMap.coe_mk,AddHom.coe_mk,
        Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }

theorem update {R T : Mat n} {u b : W n}
    (h : ∀ i j, T i j = R i j + u i * b j) (z : W n) :
    action T z = action R z + dot b z • u := by
  funext i
  change (∑ j, T i j * z j) = (∑ j, R i j * z j) + (∑ j, b j * z j) * u i
  simp only [h,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring


end TwoMisses

set_option maxHeartbeats 2600000 in
open TwoMisses in
theorem OG.S8a3115d07aab4125babb24607b8b8090 : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),
  fit A ![2,2,1] ![1,1,0] ∧
  fit B ![0,0,1] ![0,0,1] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run
  rintro ⟨A,B,x,y,C,⟨u,v,lu,lc⟩,⟨d,r,ru,rc⟩,ok⟩
  have hb : B (F 0) = B D := by
    obtain ⟨a,b,h,e⟩ := rc 0
    funext i j
    simpa [F,D,Fin.sum_univ_succ] using (e i j).1
  have hc : B (F 1) = B D := by
    obtain ⟨a,b,h,e⟩ := rc 1
    funext i j
    simpa [F,D,Fin.sum_univ_succ] using (e i j).1
  have hd : B (G 0) = B U := by
    obtain ⟨a,b,h,e⟩ := rc 0
    funext i j
    have f : B (some 0,false) i j = B (none,false) i j := congrFun (congrFun hb i) j
    simpa [G,U,Fin.sum_univ_succ,f,ru] using (e i j).2
  have he : B (G 1) = B U := by
    obtain ⟨a,b,h,e⟩ := rc 1
    funext i j
    have f : B (some 1,false) i j = B (none,false) i j := congrFun (congrFun hc i) j
    simpa [G,U,Fin.sum_univ_succ,f,ru] using (e i j).2
  obtain ⟨a,b,h,e⟩ := lc 0
  obtain ⟨a',b',h',e'⟩ := lc 1
  let u0 : V := fun i => u i + h 1 * a 1 i
  let v0 : V := fun i => v i + h 0 * b 0 i
  let u1 : V := fun i => u i + h' 1 * a' 1 i
  let v1 : V := fun i => v i + h' 0 * b' 0 i
  have f0 : ∀ i j, A (G 0) i j = A (F 0) i j + u0 i * v0 j := by
    intro i j
    simpa [G,F,u0,v0,Fin.sum_univ_succ] using (e i j).2
  have f1 : ∀ i j, A (G 1) i j = A (F 1) i j + u1 i * v1 j := by
    intro i j
    simpa [G,F,u1,v1,Fin.sum_univ_succ] using (e' i j).2

  apply noBare (fun l => action (A l)) (fun l => action (B l))
    x u y d u0 u1 (output C) (dot v) (dot v0) (dot v1) (dot r)
  · exact congrArg action hb
  · exact congrArg action hc
  · exact congrArg action hd
  · exact congrArg action he
  · exact update lu
  · exact update f0
  · exact update f1
  · exact update ru
  · exact ok
