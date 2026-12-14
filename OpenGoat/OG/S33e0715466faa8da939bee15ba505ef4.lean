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
A middle blank cannot be accommodated by two three-coordinate
forward readers if the right reader has the same transitions for
red, blue and blank (for each flag). No cuts are needed in this
argument. The coordinate definitions follow SharpThree.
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

-- The two asymmetric cases are handled together by swapping the two colours.
-- Here m and n are the two states after the marked blank, and o is its
-- image of the starting state. On the right t, s, h are the images at
-- an unmarked blank, two unmarked blanks, and the two different blanks.
set_option maxHeartbeats 6000000 in
theorem tilt (P Q J L' T H : EndW 3) (a b m n o t s h y u d : V)
    (f g k : Form) (p q : Test)
    (ty : T y = t) (tt : T t = s)
    (up : ∀ z, J z = P z + p z • u) (uq : ∀ z, L' z = Q z + q z • d)
    (base : ∀ l : Test, l s = 0 → l h = 0 → l t = 0 → ∀ i, l i = 0)
    (blank : ∀ z, k s z = 0)
    (cut : ∀ z, f s z = 0 → g s z = 0 → k h z = 0)
    (hide : f s m = 0 → g s m = 0 →
      f (T s) (P m) = 0 ∧ g (T s) (P m) = 0 ∧ k (T s) (P m) = 0)
    (fa : f t a ≠ 0) (ga : g t a = 0) (ka : k t a = 0)
    (fb : f t b = 0) (gb : g t b ≠ 0) (kb : k t b = 0)
    (fpa : f s (P a) ≠ 0) (gpa : g s (P a) = 0)
    (fpb : f s (P b) = 0) (gpb : g s (P b) = 0)
    (fqa : f s (Q a) = 0) (gqa : g s (Q a) = 0)
    (fqb : f s (Q b) = 0) (gqb : g s (Q b) ≠ 0)
    (fm : f h m ≠ 0) (gm : g h m = 0) (km : k h m = 0)
    (gn : g h n ≠ 0) (kn : k h n = 0)
    (fja : f h (J a) ≠ 0) (gja : g h (J a) = 0) (kja : k h (J a) = 0)
    (gjb : g h (J b) ≠ 0) (kjb : k h (J b) = 0)
    (fla : f h (L' a) ≠ 0) (gla : g h (L' a) = 0) (kla : k h (L' a) = 0)
    (klb : k h (L' b) = 0)
    (oh : k h o = 0) (ot : k t o ≠ 0)
    (fpm : f (T h) (P m) ≠ 0) (gpm : g (T h) (P m) = 0) (kpm : k (T h) (P m) = 0)
    (gpn : g (T h) (P n) = 0) (kpn : k (T h) (P n) = 0)
    (fqm : f (T h) (Q m) = 0) (kqm : k (T h) (Q m) = 0)
    (fqn : f (T h) (Q n) = 0) (kqn : k (T h) (Q n) = 0)
    (fjm : f (H h) (J m) ≠ 0) (gjm : g (H h) (J m) = 0) (kjm : k (H h) (J m) = 0)
    (gjn : g (H h) (J n) ≠ 0) (kjn : k (H h) (J n) = 0)
    (bias : k h (Q b) ≠ 0) : False := by
  have kd : k h d ≠ 0 := by
    intro bad
    rw [uq,map_add,map_smul,smul_eq_mul,bad,mul_zero,add_zero] at klb
    exact bias klb
  have qe : q a = 0 := by
    rw [uq,map_add,map_smul,smul_eq_mul,cut _ fqa gqa,zero_add] at kla
    exact (mul_eq_zero.mp kla).resolve_right kd
  have eqq : L' a = Q a := by rw [uq,qe,zero_smul,add_zero]
  rw [eqq] at fla gla kla
  have eqm := along (Q a) m n (Q b) (g h) (k h)
  have ms : f s m = 0 := eqm (f s) (f h) gla gm gn kla km kn bias fla fqa
  have mt : g s m = 0 := eqm (g s) (f h) gla gm gn kla km kn bias fla gqa
  have quiet : g h (P b) = 0 :=
    along m (P b) (P a) (Q b) (f s) (g s) (g h) (f h)
      ms fpb fpa mt gpb gpa gqb fm gm
  have pb : p b ≠ 0 := by
    intro z
    rw [up,z,zero_smul,add_zero] at gjb
    exact gjb quiet
  have ku : k h u = 0 := by
    rw [up,map_add,map_smul,smul_eq_mul,cut _ fpb gpb,zero_add] at kjb
    exact (mul_eq_zero.mp kjb).resolve_left pb
  have kpa : k h (P a) = 0 := by
    rw [up,map_add,map_smul,smul_eq_mul,ku,mul_zero,add_zero] at kja
    exact kja
  have forget (i : V) (ki : k h i = 0) : g s i = 0 := by
    by_contra ni
    exact triangle m (P a) i (Q b) (f h) (f s) (g s) (k h)
      fm ms fpa mt gpa ni km kpa ki bias
  have pull := onPlane m n (Q b) (f h) (g h) (k h) fm gm gn km kn bias
  obtain ⟨dpm,epm,rpm⟩ := hide ms mt
  have pm : k t (P m) = 0 := by
    have e := base ((atState k (P m)).comp T) rpm kpm
      (show k (T t) (P m) = 0 by rw [tt]; exact blank _) y
    change k (T y) (P m) = 0 at e
    rwa [ty] at e
  by_cases zero : k h (P m) = 0
  · have jzero : k h (J m) = 0 := by
      rw [up,map_add,map_smul,smul_eq_mul,zero,ku,mul_zero,zero_add]
    have gp : g t (P m) = 0 := by
      have e := base ((atState g (P m)).comp T) epm gpm
        (show g (T t) (P m) = 0 by rw [tt]; exact forget _ zero) y
      change g (T y) (P m) = 0 at e
      rwa [ty] at e
    have move := along (P m) a b o (g t) (k t)
    have ca : k h a = 0 := move (k h) (f (T h)) gp ga gb pm ka kb ot fpm zero
    have nz : k t m ≠ 0 := by
      intro ez
      have fs : f s a = 0 := along m a o (Q b) (k t) (k h) (f s) (f h)
        ez ka ot km ca oh bias fm ms
      have fp : f s (P m) = 0 :=
        along a (P m) b o (g t) (k t) (f s) (f t) ga gp gb ka pm kb ot fa fs
      exact fpa (along m a o (Q b) (k t) (k h) ((f s).comp P) (f h)
        ez ka ot km ca oh bias fm fp)
    have active : g (H h) (J a) ≠ 0 := by
      intro lost
      exact nz (along a m n (Q b) ((g (H h)).comp J) (k h) (k t) (f t)
        lost gjm gjn ca km kn bias fa ka)
    have sig : g h (J m) ≠ 0 := by
      intro bad
      exact active (along (J m) (J a) n (Q b) (g h) (k h) (g (H h)) (f (H h))
        bad gja gn jzero kja kn bias fjm gjm)
    have test : k t (J a) ≠ 0 := by
      intro killed
      exact nz (along (J a) m n (Q b) (g h) (k h) (k t) (f h)
        gja gm gn kja km kn bias fja killed)
    exact triangle s (H h) h t (atState f (P a)) (atState g (J a))
      (atState g (J m)) (atState k (J a)) fpa (forget _ kja) active
      (forget _ jzero) gjm sig (blank _) (pull ((k (H h)).comp J) kjm kjn a ca) kja test
  · have ind : g s (P m) ≠ 0 := by
      intro lost
      exact triangle m (P a) (P m) (Q b) (f h) (f s) (k h) (g s)
        fm ms fpa km kpa zero mt gpa lost gqb
    have ts : T s = 0 := by
      funext i
      change T s i = 0
      by_contra bad
      exact triangle (T s) (T h) s h (LinearMap.proj i) (atState f (P m))
        (atState g (P m)) (atState k (P m)) bad dpm fpm epm gpm ind rpm kpm (blank _) zero
    have transfer (l : Test) (ls : l s = 0) (lh : l (T h) = 0) : l t = 0 := by
      have e := base (l.comp T)
        (by rw [LinearMap.comp_apply,ts,map_zero]) lh
        (by rw [LinearMap.comp_apply,tt,ls]) y
      rwa [LinearMap.comp_apply,ty] at e
    have nz : k t m ≠ 0 := by
      intro ez
      exact triangle a b m o (f t) (g t) ((k h).comp P) (k t)
        fa ga gb kpa (cut _ fpb gpb) zero ka kb ez ot
    have ca : k h a ≠ 0 := by
      intro za
      have atq : k t (Q a) = 0 := transfer (atState k (Q a)) (blank _)
        (pull ((k (T h)).comp Q) kqm kqn a za)
      exact nz (eqm (k t) (f h) gla gm gn kla km kn bias fla atq)
    let w := k t m • n - k t n • m
    have fw : g h w ≠ 0 := by
      simpa only [w,map_sub,map_smul,smul_eq_mul,gm,mul_zero,sub_zero] using mul_ne_zero nz gn
    have kw : k h w = 0 := by
      simp only [w,map_sub,map_smul,smul_eq_mul,km,kn,mul_zero,sub_zero]
    have wt : k t w = 0 := by
      simp only [w,map_sub,map_smul,smul_eq_mul]
      ring
    have pw : k h (P w) = 0 :=
      onPlane a b o (f t) (g t) (k t) fa ga gb ka kb ot ((k h).comp P)
        kpa (cut _ fpb gpb) w wt
    have w1 : g t (P w) = 0 := transfer (atState g (P w)) (forget _ pw)
      (pull ((g (T h)).comp P) gpm gpn w kw)
    have w2 : k t (P w) = 0 := transfer (atState k (P w)) (blank _)
      (pull ((k (T h)).comp P) kpm kpn w kw)
    have w0 : f s (P w) = 0 := by
      by_contra good
      exact triangle (P w) a b o (f s) (k h) (g t) (k t)
        good pw ca w1 ga gb w2 ka kb ot
    have cb : k h b = 0 := by
      by_contra bad
      exact triangle w b a o (g h) (k h) ((f s).comp P) (k t)
        fw kw bad w0 fpb fpa wt kb ka ot
    have b0 : f t (Q b) = 0 := transfer (atState f (Q b)) fqb
      (pull ((f (T h)).comp Q) fqm fqn b cb)
    have b2 : k t (Q b) = 0 := transfer (atState k (Q b)) (blank _)
      (pull ((k (T h)).comp Q) kqm kqn b cb)
    exact triangle b (Q b) a o (g t) (g s) (f t) (k t)
      gb (forget _ cb) gqb fb b0 fa kb b2 ka ot

set_option maxHeartbeats 16000000 in
theorem noMiddle (A B : L → EndW 3) (x u y d u0 u1 dL dR : V)
    (C : Out 3) (v v0 v1 r qL qR : Test) (eL : ℤ)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D)
    (hd : B (G 0) = B U) (he : B (G 1) = B U)
    (lm : ∀ z, A U z = A D z + v z • u)
    (l0 : ∀ z, A (G 0) z = A (F 0) z + v0 z • u0)
    (l1 : ∀ z, A (G 1) z = A (F 1) z + v1 z • u1)
    (link : v1 = v)
    (l2 : ∀ z, A (F 2) z = A D z + qL z • dL)
    (l3 : ∀ z, A (G 2) z = A (F 2) z + v z • (u + eL • dL))
    (r2 : ∀ z, B (F 2) z = B D z + qR z • dR)
    (rm : ∀ z, B U z = B D z + r z • d)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      (w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ (w.drop 1).take 1, a.1 = none)) →
      ∀ k : K, C k (go B y w) (go A x w) ≠ 0 ↔ good w k) : False := by
  have live (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ (w.drop 1).take 1, a.1 = none))
      (e : good w k) : C k (go B y w) (go A x w) ≠ 0 :=
    (ok w h l k).2 e
  have dead (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ (w.drop 1).take 1, a.1 = none))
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
  have ka0 : C 0 (B U (B D y)) (A (G 0) (A (F 0) x)) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have ka1 : C 1 (B U (B D y)) (A (G 0) (A (F 0) x)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0] 1 (by decide) (by decide) (by unfold good; decide)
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
  have lb0 : C 0 (B U (B D y)) (A (G 1) (A (F 1) x)) = 0 := by
    simpa [go,hc,he] using dead [F 1,G 1] 0 (by decide) (by decide) (by unfold good; decide)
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
  let N := A (F 2)
  let R := B (F 2)
  let c := N x
  let w := R y
  have p00m0 : f (T h) (P m) ≠ 0 := by
    simpa [go,hb] using live [F 0,U,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have p00m1 : g (T h) (P m) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have p00m2 : k (T h) (P m) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have p00d0 : f (T s) (P (A D a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have p00d1 : g (T s) (P (A D a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have p00d2 : k (T s) (P (A D a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have j00m0 : f (H h) (J m) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,U,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have j00m1 : g (H h) (J m) = 0 := by
    simpa [go,hb,hd] using dead [F 0,U,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have j00m2 : k (H h) (J m) = 0 := by
    simpa [go,hb,hd] using dead [F 0,U,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have j00d0 : f (H s) (J (A D a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have j00d1 : g (H s) (J (A D a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have j00d2 : k (H s) (J (A D a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have p01m0 : f (T h) (Q m) = 0 := by
    simpa [go,hb,hc] using dead [F 0,U,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have p01m1 : g (T h) (Q m) = 0 := by
    simpa [go,hb,hc] using dead [F 0,U,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have p01m2 : k (T h) (Q m) = 0 := by
    simpa [go,hb,hc] using dead [F 0,U,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have p01d0 : f (T s) (Q (A D a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,D,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have p01d1 : g (T s) (Q (A D a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,D,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have p01d2 : k (T s) (Q (A D a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,D,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have j01m0 : f (H h) (L' m) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,U,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have j01m1 : g (H h) (L' m) = 0 := by
    simpa [go,hb,he] using dead [F 0,U,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have j01m2 : k (H h) (L' m) = 0 := by
    simpa [go,hb,he] using dead [F 0,U,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have j01d0 : f (H s) (L' (A D a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,D,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have j01d1 : g (H s) (L' (A D a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,D,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have j01d2 : k (H s) (L' (A D a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,D,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have gg00 : f (B (G 2) t) (A (G 2) a) ≠ 0 := by
    simpa [go,hb] using live [F 0,G 2] 0 (by decide) (by decide) (by unfold good; decide)
  have ng00 : f (B (G 2) h) (A (G 2) m) ≠ 0 := by
    simpa [go,hb] using live [F 0,U,G 2] 0 (by decide) (by decide) (by unfold good; decide)
  have nr00 : f (R h) (N m) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 2] 0 (by decide) (by decide) (by unfold good; decide)
  have nr01 : g (R h) (N m) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 2] 1 (by decide) (by decide) (by unfold good; decide)
  have nr02 : k (R h) (N m) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have nd02 : k (R s) (N (A D a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have nt02 : k (R t) (N a) = 0 := by
    simpa [go,hb] using dead [F 0,F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have xc00 : f (T w) (P c) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have xc01 : g (T w) (P c) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have xc02 : k (T w) (P c) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have xg01 : g (H w) (J c) = 0 := by
    simpa [go,hd] using dead [F 2,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have xg02 : k (H w) (J c) ≠ 0 := by
    simpa [go,hd] using live [F 2,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have p10m0 : f (T h) (P n) = 0 := by
    simpa [go,hb,hc] using dead [F 1,U,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have p10m1 : g (T h) (P n) = 0 := by
    simpa [go,hb,hc] using dead [F 1,U,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have p10m2 : k (T h) (P n) = 0 := by
    simpa [go,hb,hc] using dead [F 1,U,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have p10d0 : f (T s) (P (A D b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,D,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have p10d1 : g (T s) (P (A D b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,D,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have p10d2 : k (T s) (P (A D b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,D,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have j10m0 : f (H h) (J n) = 0 := by
    simpa [go,hc,hd] using dead [F 1,U,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have j10m1 : g (H h) (J n) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,U,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have j10m2 : k (H h) (J n) = 0 := by
    simpa [go,hc,hd] using dead [F 1,U,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have j10d0 : f (H s) (J (A D b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 0 (by decide) (by decide) (by unfold good; decide)
  have j10d1 : g (H s) (J (A D b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 1 (by decide) (by decide) (by unfold good; decide)
  have j10d2 : k (H s) (J (A D b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have p11m0 : f (T h) (Q n) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have p11m1 : g (T h) (Q n) ≠ 0 := by
    simpa [go,hc] using live [F 1,U,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have p11m2 : k (T h) (Q n) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have p11d0 : f (T s) (Q (A D b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have p11d1 : g (T s) (Q (A D b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have p11d2 : k (T s) (Q (A D b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have j11m0 : f (H h) (L' n) = 0 := by
    simpa [go,hc,he] using dead [F 1,U,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have j11m1 : g (H h) (L' n) ≠ 0 := by
    simpa [go,hc,he] using live [F 1,U,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have j11m2 : k (H h) (L' n) = 0 := by
    simpa [go,hc,he] using dead [F 1,U,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have j11d0 : f (H s) (L' (A D b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,D,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have j11d1 : g (H s) (L' (A D b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,D,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have j11d2 : k (H s) (L' (A D b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,D,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have gg10 : f (B (G 2) t) (A (G 2) b) = 0 := by
    simpa [go,hc] using dead [F 1,G 2] 0 (by decide) (by decide) (by unfold good; decide)
  have gg11 : g (B (G 2) t) (A (G 2) b) ≠ 0 := by
    simpa [go,hc] using live [F 1,G 2] 1 (by decide) (by decide) (by unfold good; decide)
  have ng10 : f (B (G 2) h) (A (G 2) n) = 0 := by
    simpa [go,hc] using dead [F 1,U,G 2] 0 (by decide) (by decide) (by unfold good; decide)
  have nr10 : f (R h) (N n) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 2] 0 (by decide) (by decide) (by unfold good; decide)
  have nr11 : g (R h) (N n) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 2] 1 (by decide) (by decide) (by unfold good; decide)
  have nr12 : k (R h) (N n) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have nd12 : k (R s) (N (A D b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have nt12 : k (R t) (N b) = 0 := by
    simpa [go,hc] using dead [F 1,F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have xc10 : f (T w) (Q c) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have xc11 : g (T w) (Q c) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have xc12 : k (T w) (Q c) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have xg10 : f (H w) (L' c) = 0 := by
    simpa [go,he] using dead [F 2,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have xg11 : g (H w) (L' c) = 0 := by
    simpa [go,he] using dead [F 2,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have xg12 : k (H w) (L' c) ≠ 0 := by
    simpa [go,he] using live [F 2,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have ja0 : f h (L' a) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  have ja1 : g h (L' a) = 0 := by
    simpa [go,hb,he] using dead [F 0,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have jb1 : g h (L' b) ≠ 0 := by
    simpa [go,hc,he] using live [F 1,G 1] 1 (by decide) (by decide) (by unfold good; decide)
  have op0 : f (T (H y)) (P o) ≠ 0 := by
    simpa [go,hb] using live [U,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have op1 : g (T (H y)) (P o) = 0 := by
    simpa [go,hb] using dead [U,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have op2 : k (T (H y)) (P o) = 0 := by
    simpa [go,hb] using dead [U,F 0] 2 (by decide) (by decide) (by unfold good; decide)
  have oq2 : k (T (H y)) (Q o) = 0 := by
    simpa [go,hc] using dead [U,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have oj2 : k (H (H y)) (J o) ≠ 0 := by
    simpa [go,hd] using live [U,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have ol2 : k (H (H y)) (L' o) ≠ 0 := by
    simpa [go,he] using live [U,G 1] 2 (by decide) (by decide) (by unfold good; decide)
  have oc2 : k (R (H y)) (N o) ≠ 0 := by
    simpa [go] using live [U,F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have cx2 : k w c ≠ 0 := by
    simpa [go] using live [F 2] 2 (by decide) (by decide) (by unfold good; decide)
  have cd2 : k (T w) (A D c) = 0 := by
    simpa [go] using dead [F 2,D] 2 (by decide) (by decide) (by unfold good; decide)
  have ud2 : k (T (B (G 2) y)) (A D (A (G 2) x)) = 0 := by
    simpa [go] using dead [G 2,D] 2 (by decide) (by decide) (by unfold good; decide)
  have ug2 : k (H (B (G 2) y)) (J (A (G 2) x)) ≠ 0 := by
    simpa [go,hd] using live [G 2,G 0] 2 (by decide) (by decide) (by unfold good; decide)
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
  -- Apply the preceding asymmetric argument in both colour orders.
  have off : ∀ i, k h i = 0 := by
    have qb : k h (Q b) = 0 := by
      by_contra bias
      have quiet (e : f s m = 0) (l : g s m = 0) :
          f (T s) (P m) = 0 ∧ g (T s) (P m) = 0 ∧ k (T s) (P m) = 0 :=
        ⟨hidden ((f (T s)).comp P) p00d0 p10d0 m e l,
         hidden ((g (T s)).comp P) p00d1 p10d1 m e l,
         hidden ((k (T s)).comp P) p00d2 p10d2 m e l⟩
      exact tilt P Q J L' T H a b m n o t s h y u0 u1 f g k v0 v1 rfl rfl
        l0 l1 base blind' cut quiet a0 a1 a2 b0 b1 b2
        aa0 aa1 ba0 ba1 ab0 ab1 bb0 bb1 ma0 ma1 ma2 mb1 mb2
        ka0 ka1 ka2 kb1 kb2 ja0 ja1 la2 lb2 oh ot
        p00m0 p00m1 p00m2 p10m1 p10m2 p01m0 p01m2 p11m0 p11m2
        j00m0 j00m1 j00m2 j10m1 j10m2 bias
    have pa : k h (P a) = 0 := by
      by_contra bias
      have quiet (l : g s n = 0) (e : f s n = 0) :
          g (T s) (Q n) = 0 ∧ f (T s) (Q n) = 0 ∧ k (T s) (Q n) = 0 :=
        ⟨hidden ((g (T s)).comp Q) p01d1 p11d1 n e l,
         hidden ((f (T s)).comp Q) p01d0 p11d0 n e l,
         hidden ((k (T s)).comp Q) p01d2 p11d2 n e l⟩
      exact tilt Q P L' J T H b a n m o t s h y u1 u0 g f k v1 v0 rfl rfl
        l1 l0 base blind' (fun i l e => cut i e l) quiet b1 b0 b2 a1 a0 a2
        bb1 bb0 ab1 ab0 ba1 ba0 aa1 aa0 mb1 mb0 mb2 ma0 ma2
        jb1 lb0 lb2 ja0 la2 kb1 kb0 kb2 ka2 oh ot
        p11m1 p11m0 p11m2 p01m0 p01m2 p10m1 p10m2 p00m1 p00m2
        j11m1 j11m0 j11m2 j01m0 j01m2 bias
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
  have noneR (i j : V) (e : k i j = 0) (n : k t j ≠ 0) : k i o = 0 := by
    have l := product_rule i j
    rw [e,mul_zero] at l
    exact (mul_eq_zero.mp l.symm).resolve_left n
  have changeR (i : V) : k (H i) o = k (T i) o := shift (atState k o) (blind' _) oh i
  obtain ⟨jo,yy⟩ := both _ _ oj2
  have lo := (both _ _ ol2).1
  rw [changeR] at yy
  have po := noneL _ _ op2 yy
  have qo := noneL _ _ oq2 yy
  have ho : k (H h) o = 0 :=
    noneR _ (J o) (move ((k (H h)).comp J) j00m2 j10m2) jo
  have tho : k (T h) o = 0 := by rw [← changeR]; exact ho
  have tso : k (T s) o ≠ 0 := by
    intro gone
    exact yy (base ((atState k o).comp T) gone tho (blind' _) (H y))
  have hso : k (H s) o ≠ 0 := by rw [changeR]; exact tso
  -- Cancel the marked update between its two colour inputs.
  let α := v b
  let β := -v a
  let z := α • m + β • n
  have weight (l : Test) : l z = α * l m + β * l n := by
    dsimp only [z]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have drop (l : Test) (e : l (A D a) = 0) (e' : l (A D b) = 0) : l z = 0 := by
    rw [weight]
    dsimp only [m,n,α,β]
    rw [lm,lm,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,e,e']
    ring
  have special : α ≠ 0 ∨ β ≠ 0 := by
    by_contra! e
    have va : v a = 0 := neg_eq_zero.mp e.2
    have vb : v b = 0 := e.1
    have ea : m = A D a := by dsimp only [m]; rw [lm,va,zero_smul,add_zero]
    have eb : n = A D b := by dsimp only [n]; rw [lm,vb,zero_smul,add_zero]
    exact triangle m n (P a) (Q b) (f h) (g h) (f s) (g s)
      ma0 ma1 mb1 (ea.symm ▸ show f s (A D a) = 0 from za0)
      (eb.symm ▸ show f s (A D b) = 0 from zb0) aa0
      (ea.symm ▸ show g s (A D a) = 0 from za1) (eb.symm ▸ show g s (A D b) = 0 from zb1) aa1 bb1
  have fz := drop (f s) za0 zb0
  have gz := drop (g s) za1 zb1
  have ps0 : f (T s) (P z) = 0 := drop ((f (T s)).comp P) p00d0 p10d0
  have ps1 : g (T s) (P z) = 0 := drop ((g (T s)).comp P) p00d1 p10d1
  have qs0 : f (T s) (Q z) = 0 := drop ((f (T s)).comp Q) p01d0 p11d0
  have qs1 : g (T s) (Q z) = 0 := drop ((g (T s)).comp Q) p01d1 p11d1
  have tpz : k t (P z) = 0 :=
    noneL _ _ (show k (T s) (P z) = 0 from drop ((k (T s)).comp P) p00d2 p10d2) tso
  have tqz : k t (Q z) = 0 :=
    noneL _ _ (show k (T s) (Q z) = 0 from drop ((k (T s)).comp Q) p01d2 p11d2) tso
  have tjz : k t (J z) = 0 :=
    noneL _ _ (show k (H s) (J z) = 0 from drop ((k (H s)).comp J) j00d2 j10d2) hso
  have tlz : k t (L' z) = 0 :=
    noneL _ _ (show k (H s) (L' z) = 0 from drop ((k (H s)).comp L') j01d2 j11d2) hso
  have same (X Y : EndW 3) (i : V) (l : Test)
      (upd : ∀ a, Y a = X a + l a • i) (live : k t (Y o) ≠ 0) (zero : k t (X o) = 0)
      (e : k t (X z) = 0) (e' : k t (Y z) = 0) : l z = 0 := by
    have ni : k t i ≠ 0 := by
      intro lost
      apply live
      rw [upd,map_add,map_smul,smul_eq_mul,zero,lost,mul_zero,zero_add]
    rw [upd,map_add,map_smul,smul_eq_mul,e,zero_add] at e'
    exact (mul_eq_zero.mp e').resolve_right ni
  have qz0 := same P J u0 v0 l0 jo po tpz tjz
  have qz1 := same Q L' u1 v1 l1 lo qo tqz tlz
  have jp : J z = P z := by
    change A (G 0) z = A (F 0) z
    rw [l0,qz0,zero_smul,add_zero]
  have lq : L' z = Q z := by
    change A (G 1) z = A (F 1) z
    rw [l1,qz1,zero_smul,add_zero]
  have left (l : Test) (e : l n = 0) : l z = α * l m := by rw [weight,e,mul_zero,add_zero]
  have right' (l : Test) (e : l m = 0) : l z = β * l n := by rw [weight,e,mul_zero,zero_add]
  have empty (l : Test) (e : l m = 0) (d : l n = 0) : l z = 0 := by rw [left l d,e,mul_zero]
  have pzt : f (T h) (P z) = α * f (T h) (P m) := left ((f (T h)).comp P) p10m0
  have pz1 : g (T h) (P z) = 0 := empty ((g (T h)).comp P) p00m1 p10m1
  have qzt : g (T h) (Q z) = β * g (T h) (Q n) := right' ((g (T h)).comp Q) p01m1
  have qz0' : f (T h) (Q z) = 0 := empty ((f (T h)).comp Q) p01m0 p11m0
  have pzh : f (H h) (P z) = α * f (H h) (J m) := by
    rw [← jp]; exact left ((f (H h)).comp J) j10m0
  have pzg : g (H h) (P z) = β * g (H h) (J n) := by
    rw [← jp]; exact right' ((g (H h)).comp J) j00m1
  have qzh : f (H h) (Q z) = α * f (H h) (L' m) := by
    rw [← lq]; exact left ((f (H h)).comp L') j11m0
  have qzg : g (H h) (Q z) = β * g (H h) (L' n) := by
    rw [← lq]; exact right' ((g (H h)).comp L') j01m1
  have tri (l : Test) (e : l (T s) = 0) (p : l (T h) = 0) (q : l (H h) = 0) (i : V) :
      l i = 0 := by
    by_contra bad
    rcases special with active|active
    · have cross : f (H h) (Q z) ≠ 0 := by rw [qzh]; exact mul_ne_zero active j01m0
      exact triangle (T h) (H h) (T s) i (atState f (P m)) (atState f (Q z)) (atState k o) l
        p00m0 qz0' cross tho ho tso p q e bad
    · have cross : g (H h) (P z) ≠ 0 := by rw [pzg]; exact mul_ne_zero active j10m1
      exact triangle (T h) (H h) (T s) i (atState g (Q n)) (atState g (P z)) (atState k o) l
        p11m1 pz1 cross tho ho tso p q e bad
  have na : α ≠ 0 := by
    intro dead
    have act := special.resolve_left (by simp [dead])
    have pi : f t (P z) = 0 := tri (atState f (P z)) ps0
      (show f (T h) (P z) = 0 by rw [pzt,dead,zero_mul])
      (show f (H h) (P z) = 0 by rw [pzh,dead,zero_mul]) t
    have qi : f t (Q z) = 0 := tri (atState f (Q z)) qs0 qz0'
      (show f (H h) (Q z) = 0 by rw [qzh,dead,zero_mul]) t
    have pl : g (H h) (P z) ≠ 0 := by rw [pzg]; exact mul_ne_zero act j10m1
    have ql : g (T h) (Q z) ≠ 0 := by rw [qzt]; exact mul_ne_zero act p11m1
    exact triangle (P z) (Q z) a o (g (H h)) (g (T h)) (f t) (k t)
      pl pz1 ql pi qi a0 tpz tqz a2 ot
  have nb : β ≠ 0 := by
    intro dead
    have pi : g t (P z) = 0 := tri (atState g (P z)) ps1 pz1
      (show g (H h) (P z) = 0 by rw [pzg,dead,zero_mul]) t
    have qi : g t (Q z) = 0 := tri (atState g (Q z)) qs1
      (show g (T h) (Q z) = 0 by rw [qzt,dead,zero_mul])
      (show g (H h) (Q z) = 0 by rw [qzg,dead,zero_mul]) t
    have ql : f (H h) (Q z) ≠ 0 := by rw [qzh]; exact mul_ne_zero na j01m0
    have pl : f (T h) (P z) ≠ 0 := by rw [pzt]; exact mul_ne_zero na p00m0
    exact triangle (Q z) (P z) b o (f (H h)) (f (T h)) (g t) (k t)
      ql qz0' pl qi pi b1 tqz tpz b2 ot
  have pz0 : f (T h) (P z) ≠ 0 := by rw [pzt]; exact mul_ne_zero na p00m0
  have qz1' : g (T h) (Q z) ≠ 0 := by rw [qzt]; exact mul_ne_zero nb p11m1
  have ph1 : g (H h) (P z) ≠ 0 := by rw [pzg]; exact mul_ne_zero nb j10m1
  have planeX := onPlane (P z) (Q z) o (f (T h)) (g (T h)) (k t) pz0 pz1 qz1' tpz tqz ot
  have gpo : g (T h) (P o) = 0 := move ((g (T h)).comp P) p00m1 p10m1
  have gpz : g (T (H y)) (P z) = 0 :=
    along (P o) (P z) (Q z) o (g (T h)) (k t) (g (T (H y))) (f (T (H y)))
      gpo pz1 qz1' po tpz tqz ot op0 op1
  have ps : g s (P z) = 0 := by
    have eq : g (T (H y)) (P z) = g s (P z) :=
      shift ((atState g (P z)).comp T) ps1 pz1 y
    rw [← eq]; exact gpz
  -- The unmarked right transition sends h back to the line of s.
  have parallel (l : Test) (e : l (T h) = 0) : l s = 0 :=
    along (T h) s (H h) (T s) (atState g (P z)) (atState k o) l (atState f (P z))
      pz1 ps ph1 tho (blind' _) ho tso pz0 e
  have parallel' (l : Test) (e : l s = 0) : l (T h) = 0 :=
    along s (T h) (H h) (T s) (atState g (P z)) (atState k o) l (atState f (P a))
      ps pz1 ph1 (blind' _) tho ho tso aa0 e
  have pS : f s (P z) ≠ 0 := fun bad => pz0 (parallel' (atState f (P z)) bad)
  have qS : g s (Q z) ≠ 0 := fun bad => qz1' (parallel' (atState g (Q z)) bad)
  have zf : f h z ≠ 0 := by
    have eq : f h z = α * f h m := left (f h) mb0
    rw [eq]; exact mul_ne_zero na ma0
  have zt : k t z ≠ 0 := by
    intro lost
    exact triangle z (P z) (Q z) o (f h) (f s) (g s) (k t)
      zf fz pS gz ps qS lost tpz tqz ot
  have atZero (i : V) (fi : f s i = 0) (gi : g s i = 0) (ki : k t i = 0) : i = 0 := by
    funext j
    change i j = 0
    by_contra bad
    exact triangle i (P z) (Q z) z (LinearMap.proj j) (f s) (g s) (k t)
      bad fi pS gi ps qS ki tpz tqz zt
  have xL : k t x ≠ 0 := by
    have ex : k y x ≠ 0 := by
      simpa [go] using live [] 2 (by decide) (by decide) (by unfold good; decide)
    exact (both _ _ ex).1
  have blindL (i : V) (l : Test) (la : l (A D a) = 0) (lb : l (A D b) = 0) : l (A D i) = 0 := by
      by_contra li
      exact triangle a b x i (f t) (g t) (k t) (l.comp (A D))
        a0 a1 b1 a2 b2 xL la lb (by rw [LinearMap.comp_apply,show A D x = 0 from px,map_zero]) li
  have leftD (i : V) (ki : k t (A D i) = 0) : A D i = 0 :=
    atZero _ (blindL i (f s) za0 zb0) (blindL i (g s) za1 zb1) ki

  -- Green's two letters supply two further independent tests.
  have plus (i : V) (e : k (H i) o ≠ 0) : k (T i) o ≠ 0 := by
    rwa [← changeR]
  have tw := plus _ (both _ _ xg02).2
  have pc := leftD c (noneL _ _ cd2 tw)
  have pd := leftD (A (G 2) x) (noneL _ _ ud2 (plus _ (both _ _ ug2).2))
  have cx : c = qL x • dL := by
    change A (F 2) x = _
    rw [l2,show A D x = 0 from px,zero_add]
  have ct := (both _ _ cx2).1
  have dl : k t dL ≠ 0 := by
    intro lost
    exact ct (by rw [cx,map_smul,smul_eq_mul,lost,mul_zero])
  have qx : qL x ≠ 0 := by
    intro lost
    exact ct (by rw [cx,lost,zero_smul,map_zero])
  have pl : A D dL = 0 := by
    rw [cx,map_smul] at pc
    funext j
    have e : qL x * A D dL j = 0 := congrFun pc j
    exact (mul_eq_zero.mp e).resolve_left qx
  have pd' : A D o = 0 := by
    change A D (A (G 2) x) = 0 at pd
    rw [l3,show A (F 2) x = c from rfl,map_add,pc,zero_add,map_smul,
      map_add,map_smul,pl,smul_zero,add_zero] at pd
    rw [ox,map_smul]; exact pd
  have no : N o = qL o • dL := by
    change A (F 2) o = _
    rw [l2,pd',zero_add]
  have ko := (both _ _ oc2).1
  have qo' : qL o ≠ 0 := by
    intro lost
    exact ko (by rw [no,lost,zero_smul,map_zero])
  have silent (l : Test) (e : l (N m) = 0) (e' : l (N n) = 0) : l dL = 0 := by
    have lost : l (N o) = 0 := move (l.comp N) e e'
    rw [no,map_smul,smul_eq_mul] at lost
    exact (mul_eq_zero.mp lost).resolve_left qo'
  have kg : k (R h) o = 0 := noneR _ (N o) (move ((k (R h)).comp N) nr02 nr12) ko
  have dl0 := silent (f (R h)) nr00 nr10
  have dl1 := silent (g (R h)) nr01 nr11
  have ng : N z ≠ 0 := by
    have vz : v z = 0 := by rw [← link]; exact qz1
    have eq : A (G 2) z = N z := by rw [l3,vz,zero_smul,add_zero]
    have e : f (B (G 2) h) (A (G 2) z) = α * f (B (G 2) h) (A (G 2) m) :=
      left ((f (B (G 2) h)).comp (A (G 2))) ng10
    intro lost
    rw [eq,lost,map_zero] at e
    exact mul_ne_zero na ng00 e.symm
  have nzr : k (R s) (N z) = 0 := drop ((k (R s)).comp N) nd02 nd12
  have openC : ¬ (f s c = 0 ∧ g s c = 0) := by
    rintro ⟨cf,cg⟩
    rw [cx,map_smul,smul_eq_mul] at cf cg
    have nf (i : V) : f s (N i) = 0 := by
      change f s (A (F 2) i) = 0
      rw [l2,map_add,map_smul,smul_eq_mul,blindL i (f s) za0 zb0,
        (mul_eq_zero.mp cf).resolve_left qx,mul_zero,zero_add]
    have ns (i : V) : g s (N i) = 0 := by
      change g s (A (F 2) i) = 0
      rw [l2,map_add,map_smul,smul_eq_mul,blindL i (g s) za1 zb1,
        (mul_eq_zero.mp cg).resolve_left qx,mul_zero,zero_add]
    have zn : k t (N z) ≠ 0 := fun lost => ng (atZero _ (nf z) (ns z) lost)
    have ns0 := noneR _ _ nzr zn
    have nr0 : k (R t) o ≠ 0 := by
      intro lost
      exact (both _ _ cx2).2 (base ((atState k o).comp R) ns0 kg lost y)
    have ea : N a = 0 := atZero _ (nf a) (ns a) (noneL _ _ nt02 nr0)
    have eb : N b = 0 := atZero _ (nf b) (ns b) (noneL _ _ nt12 nr0)
    exact separate N (A (G 2)) (u + eL • dL) v l3 a b
      (f (B (G 2) t)) (g (B (G 2) t)) gg00 gg10 gg11
      (by rw [ea,map_zero]) (by rw [eb,map_zero]) (by rw [eb,map_zero])
  have qr : qR h ≠ 0 := by
    intro lost
    have eq : R h = T h := by
      change B (F 2) h = B D h
      rw [r2,lost,zero_smul,add_zero]
    rw [eq] at dl0 dl1
    apply openC
    constructor
    · exact parallel (atState f c)
        (show f (T h) c = 0 by rw [cx,map_smul,smul_eq_mul,dl0,mul_zero])
    · exact parallel (atState g c)
        (show g (T h) c = 0 by rw [cx,map_smul,smul_eq_mul,dl1,mul_zero])
  have line (l : Test) (e : l (T h) = 0) (j : l (R h) = 0) (i : V) :
      l (R i) = l (T i) := by
    change l (B (F 2) h) = 0 at j
    change l (B D h) = 0 at e
    rw [r2,map_add,map_smul,smul_eq_mul,e,zero_add] at j
    change l (B (F 2) i) = l (B D i)
    rw [r2,map_add,map_smul,smul_eq_mul,(mul_eq_zero.mp j).resolve_left qr,mul_zero,add_zero]
  have rs : k (R s) o ≠ 0 := by
    have eq : k (R s) o = k (T s) o := line (atState k o) tho kg s
    rw [eq]; exact tso
  have zrr := noneL _ _ nzr rs
  have dz : A D z ≠ 0 := by
    intro lost
    change k t (A (F 2) z) = 0 at zrr
    rw [l2,lost,zero_add,map_smul,smul_eq_mul] at zrr
    apply ng
    change A (F 2) z = 0
    rw [l2,lost,(mul_eq_zero.mp zrr).resolve_right dl,zero_smul,zero_add]
  have dzf : f h (A D z) ≠ 0 := by
    intro lost
    apply dz
    funext i
    change A D z i = 0
    by_contra bad
    exact triangle (A D z) z (P z) (Q z) (LinearMap.proj i) (f h) (f s) (g s)
      bad lost zf (blindL z (f s) za0 zb0) fz pS
      (blindL z (g s) za1 zb1) gz ps qS
  have az : f (R h) (A D z) = 0 := by
    have e : f (R h) (A (F 2) z) = 0 := empty ((f (R h)).comp N) nr00 nr10
    rw [l2,map_add,map_smul,smul_eq_mul,dl0,mul_zero,add_zero] at e
    exact e
  have cross (l : Test) (e : l s = 0) : l w = l t := by
    have en : l (R h) = 0 :=
      along s (R h) h t (atState f (A D z)) (atState k o) l (atState f (P a))
        (blindL z (f s) za0 zb0) az dzf (blind' _) kg oh ot aa0 e
    exact line l (parallel' l e) en y
  have pc' : P c = 0 := by
    have e := noneL _ _ xc02 tw
    have eq0 : f (T w) (P c) = f s (P c) := cross ((atState f (P c)).comp T)
      (planeX (f (T s)) ps0 qs0 (P c) e)
    have eq1 : g (T w) (P c) = g s (P c) := cross ((atState g (P c)).comp T)
      (planeX (g (T s)) ps1 qs1 (P c) e)
    exact atZero _ (eq0.symm.trans xc00) (eq1.symm.trans xc01) e
  have qc' : Q c = 0 := by
    have e := noneL _ _ xc12 tw
    have eq0 : f (T w) (Q c) = f s (Q c) := cross ((atState f (Q c)).comp T)
      (planeX (f (T s)) ps0 qs0 (Q c) e)
    have eq1 : g (T w) (Q c) = g s (Q c) := cross ((atState g (Q c)).comp T)
      (planeX (g (T s)) ps1 qs1 (Q c) e)
    exact atZero _ (eq0.symm.trans xc10) (eq1.symm.trans xc11) e
  -- The left green start completes a basis with m and n.
  have cn : c ≠ 0 := fun lost => ct (by rw [lost,map_zero])
  have vx : v x ≠ 0 := by
    intro lost
    exact ot (by rw [ox,lost,zero_smul,map_zero])
  have back (l : Test) (e : l o = 0) (i : V) (b : l (A D i) = 0) : l (A U i) = 0 := by
    rw [ox,map_smul,smul_eq_mul] at e
    rw [lm,map_add,map_smul,smul_eq_mul,b,(mul_eq_zero.mp e).resolve_left vx,mul_zero,zero_add]
  have spread := span m n c ((f (T h)).comp P) ((g (T h)).comp Q)
  have wipeP : P b = 0 := by
    apply atZero _ ba0 ba1
    exact spread ((k t).comp P) p00m0 p10m0 (by rw [LinearMap.comp_apply,pc',map_zero])
      p01m1 p11m1 (by rw [LinearMap.comp_apply,qc',map_zero]) cn
      (back ((k t).comp P) po a (noneL _ _ p00d2 tso))
      (back ((k t).comp P) po b (noneL _ _ p10d2 tso))
      (by rw [LinearMap.comp_apply,pc',map_zero]) b
  have wipeQ : Q a = 0 := by
    apply atZero _ ab0 ab1
    exact spread ((k t).comp Q) p00m0 p10m0 (by rw [LinearMap.comp_apply,pc',map_zero])
      p01m1 p11m1 (by rw [LinearMap.comp_apply,qc',map_zero]) cn
      (back ((k t).comp Q) qo a (noneL _ _ p01d2 tso))
      (back ((k t).comp Q) qo b (noneL _ _ p11d2 tso))
      (by rw [LinearMap.comp_apply,qc',map_zero]) a
  have pass (X Y : EndW 3) (i v : V) (l : Test) (up : ∀ a, Y a = X a + l a • v)
      (xc : X c = 0) (xi : X i = 0) (live : k (H w) (Y c) ≠ 0)
      (u : Test) (gone : u (Y c) = 0) : u (Y i) = 0 := by
    have lk : l c ≠ 0 := by
      intro lost
      exact live (by rw [up,xc,lost,zero_smul,zero_add,map_zero])
    rw [up,xc,zero_add,map_smul,smul_eq_mul] at gone
    rw [up,xi,zero_add,map_smul,smul_eq_mul,(mul_eq_zero.mp gone).resolve_left lk,mul_zero]
  have jp0 : f (H s) (P z) = 0 := by
    rw [← jp]; exact drop ((f (H s)).comp J) j00d0 j10d0
  have jp1 : g (H s) (P z) = 0 := by
    rw [← jp]; exact drop ((g (H s)).comp J) j00d1 j10d1
  have lq0 : f (H s) (Q z) = 0 := by
    rw [← lq]; exact drop ((f (H s)).comp L') j01d0 j11d0
  have lq1 : g (H s) (Q z) = 0 := by
    rw [← lq]; exact drop ((g (H s)).comp L') j01d1 j11d1
  let r0 := f h - f (H w)
  let r1 := g h - g (H w)
  have r0z (i : V) (e : k t i = 0) : r0 i = 0 := by
    have eq : f (H w) i = f h i :=
      cross ((atState f i).comp H) (planeX (f (H s)) jp0 lq0 i e)
    exact sub_eq_zero.mpr eq.symm
  have r1z (i : V) (e : k t i = 0) : r1 i = 0 := by
    have eq : g (H w) i = g h i :=
      cross ((atState g i).comp H) (planeX (g (H s)) jp1 lq1 i e)
    exact sub_eq_zero.mpr eq.symm
  have r0a : r0 (L' a) ≠ 0 := by
    have eq := pass Q L' a u1 v1 l1 qc' wipeQ xg12 (f (H w)) xg10
    change f h (L' a) - f (H w) (L' a) ≠ 0
    rw [eq,sub_zero]; exact ja0
  have r1a : r1 (L' a) = 0 := by
    have eq := pass Q L' a u1 v1 l1 qc' wipeQ xg12 (g (H w)) xg11
    change g h (L' a) - g (H w) (L' a) = 0
    rw [eq,sub_zero]; exact ja1
  have r1b : r1 (J b) ≠ 0 := by
    have eq := pass P J b u0 v0 l0 pc' wipeP xg02 (g (H w)) xg01
    change g h (J b) - g (H w) (J b) ≠ 0
    rw [eq,sub_zero]; exact kb1
  exact triangle a b (L' a) (J b) (f t) (g t) r0 r1
    a0 a1 b1 (r0z a a2) (r0z b b2) r0a (r1z a a2) (r1z b b2) r1a r1b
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
theorem OG.S33e0715466faa8da939bee15ba505ef4 : let I := Fin 3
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
  fit A ![2,2,1] ![1,0,0] ∧
  fit B ![0,0,1] ![0,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ (w.drop 1).take 1, a.1 = none)) → ∀ c : Fin 3,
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
  let u1 : V := fun i => u i + (h' 0 * a' 0 i + h' 1 * a' 1 i)
  have f0 : ∀ i j, A (G 0) i j = A (F 0) i j + u0 i * v0 j := by
    intro i j
    simpa [G,F,u0,v0,Fin.sum_univ_succ] using (e i j).2
  have f1 : ∀ i j, A (G 1) i j = A (F 1) i j + u1 i * v j := by
    intro i j
    simpa [G,F,u1,Fin.sum_univ_succ] using (e' i j).2

  obtain ⟨av,bv,hv,ev⟩ := lc 2
  obtain ⟨ar,br,hr,er⟩ := rc 2
  have f2 : ∀ i j, A (F 2) i j = A D i j + av 0 i * bv 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (ev i j).1
  have g2 : ∀ i j, A (G 2) i j = A (F 2) i j + (u i + hv 0 * av 0 i) * v j := by
    intro i j
    simpa [G,F,Fin.sum_univ_succ] using (ev i j).2
  have fr : ∀ i j, B (F 2) i j = B D i j + ar 0 i * br 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (er i j).1
  apply noMiddle (fun l => action (A l)) (fun l => action (B l))
    x u y d u0 u1 (av 0) (ar 0) (output C) (dot v) (dot v0) (dot v)
    (dot r) (dot (bv 0)) (dot (br 0)) (hv 0)
  · exact congrArg action hb
  · exact congrArg action hc
  · exact congrArg action hd
  · exact congrArg action he
  · exact update lu
  · exact update f0
  · exact update f1
  · rfl
  · exact update f2
  · exact update (u := u + hv 0 • av 0) g2
  · exact update fr
  · exact update ru
  · exact ok
