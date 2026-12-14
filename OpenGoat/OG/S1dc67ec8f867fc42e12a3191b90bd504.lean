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
Two forward readers of width three cannot handle the end-blank tests
if the right reader does not distinguish red and blue from a blank
and the left changes for blue and blank use a common input functional.
The coordinate definitions follow SharpThree.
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

theorem plane (P M : EndW 3) (x u a b : V) (v f g : Test)
    (step : ∀ z, M z = P z + v z • u) (px : P x = 0)
    (inj : ∀ z, M z = 0 → z = 0)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0)
    (ga : g (M a) = 0) (gb : g (M b) ≠ 0)
    (dep : ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r • P a + s • P b = 0)
    (l : Test) (la : l a = 0) (lb : l b = 0) : l x = 0 := by
  obtain ⟨r,s,n,e⟩ := dep
  let k := r * v a + s * v b
  have eq : M (r • a + s • b) = k • u := by
    rw [map_add,map_smul,map_smul,step,step,smul_add,smul_add,
      add_add_add_comm,e,zero_add,smul_smul,smul_smul,← add_smul]
  have nk : k ≠ 0 := by
    intro z
    rw [z,zero_smul,map_add,map_smul,map_smul] at eq
    rcases n with n|n
    · have h := congrArg f eq
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fb,mul_zero,
        add_zero,map_zero] at h
      exact n ((mul_eq_zero.mp h).resolve_right fa)
    · have h := congrArg g eq
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ga,mul_zero,
        zero_add,map_zero] at h
      exact n ((mul_eq_zero.mp h).resolve_right gb)
  have hz : k • x - v x • (r • a + s • b) = 0 := by
    apply inj
    rw [map_sub,map_smul,map_smul,eq,step,px,zero_add,smul_comm,sub_self]
  have h := congrArg l hz
  simp only [map_sub,map_smul,map_add,la,lb,map_zero,add_zero,sub_zero,
    smul_eq_mul,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left nk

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


set_option maxHeartbeats 6000000 in
theorem noEnd (A B : L → EndW 3) (x u y d u0 u1 : V)
    (C : Out 3) (v v0 r : Test)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D)
    (hd : B (G 0) = B U) (he : B (G 1) = B U)
    (lm : ∀ z, A U z = A D z + v z • u)
    (l0 : ∀ z, A (G 0) z = A (F 0) z + v0 z • u0)
    (l1 : ∀ z, A (G 1) z = A (F 1) z + v z • u1)
    (rm : ∀ z, B U z = B D z + r z • d)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      (w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ w.drop 2, a.1 = none)) →
      ∀ k : K, C k (go B y w) (go A x w) ≠ 0 ↔ good w k) : False := by
  have live (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ w.drop 2, a.1 = none))
      (e : good w k) : C k (go B y w) (go A x w) ≠ 0 :=
    (ok w h l k).2 e
  have dead (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ w.drop 2, a.1 = none))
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
  have sa0 : C 0 (B U (B D (B D y))) (A U (A (F 0) (A (F 0) x))) ≠ 0 := by
    simpa [go,hb] using live [F 0,F 0,U] 0 (by decide) (by decide) (by unfold good; decide)
  have sa1 : C 1 (B U (B D (B D y))) (A U (A (F 0) (A (F 0) x))) = 0 := by
    simpa [go,hb] using dead [F 0,F 0,U] 1 (by decide) (by decide) (by unfold good; decide)
  have sa2 : C 2 (B U (B D (B D y))) (A U (A (F 0) (A (F 0) x))) = 0 := by
    simpa [go,hb] using dead [F 0,F 0,U] 2 (by decide) (by decide) (by unfold good; decide)
  have sb0 : C 0 (B U (B D (B D y))) (A U (A (F 1) (A (F 1) x))) = 0 := by
    simpa [go,hc] using dead [F 1,F 1,U] 0 (by decide) (by decide) (by unfold good; decide)
  have sb1 : C 1 (B U (B D (B D y))) (A U (A (F 1) (A (F 1) x))) ≠ 0 := by
    simpa [go,hc] using live [F 1,F 1,U] 1 (by decide) (by decide) (by unfold good; decide)
  have sb2 : C 2 (B U (B D (B D y))) (A U (A (F 1) (A (F 1) x))) = 0 := by
    simpa [go,hc] using dead [F 1,F 1,U] 2 (by decide) (by decide) (by unfold good; decide)
  have ha0 : C 0 (B U (B U (B D y))) (A U (A (G 0) (A (F 0) x))) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,G 0,U] 0 (by decide) (by decide) (by unfold good; decide)
  have ha1 : C 1 (B U (B U (B D y))) (A U (A (G 0) (A (F 0) x))) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,U] 1 (by decide) (by decide) (by unfold good; decide)
  have ha2 : C 2 (B U (B U (B D y))) (A U (A (G 0) (A (F 0) x))) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,U] 2 (by decide) (by decide) (by unfold good; decide)
  have hb0 : C 0 (B U (B U (B D y))) (A U (A (G 0) (A (F 1) x))) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0,U] 0 (by decide) (by decide) (by unfold good; decide)
  have hb1 : C 1 (B U (B U (B D y))) (A U (A (G 0) (A (F 1) x))) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,G 0,U] 1 (by decide) (by decide) (by unfold good; decide)
  have hb2 : C 2 (B U (B U (B D y))) (A U (A (G 0) (A (F 1) x))) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0,U] 2 (by decide) (by decide) (by unfold good; decide)
  have ke2 : C 2 (B U (B U y)) (A U (A (G 0) x)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U] 2 (by decide) (by decide) (by unfold good; decide)
  have ux2 : C 2 (B U y) (A U x) ≠ 0 := by
    simpa [go] using live [U] 2 (by decide) (by decide) (by unfold good; decide)
  have xx2 : C 2 y x ≠ 0 := by
    simpa [go] using live [] 2 (by decide) (by decide) (by unfold good; decide)
  have ab0 : C 0 (B D (B D y)) (A (F 1) (A (F 0) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have ab1 : C 1 (B D (B D y)) (A (F 1) (A (F 0) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 1 (by decide) (by decide) (by unfold good; decide)
  have ba0 : C 0 (B D (B D y)) (A (F 0) (A (F 1) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 0 (by decide) (by decide) (by unfold good; decide)
  have ba1 : C 1 (B D (B D y)) (A (F 0) (A (F 1) x)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 1 (by decide) (by decide) (by unfold good; decide)
  have ca0 : C 0 (B U (B D (B D y))) (A U (A (F 1) (A (F 0) x))) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1,U] 0 (by decide) (by decide) (by unfold good; decide)
  have ca1 : C 1 (B U (B D (B D y))) (A U (A (F 1) (A (F 0) x))) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1,U] 1 (by decide) (by decide) (by unfold good; decide)
  have ca2 : C 2 (B U (B D (B D y))) (A U (A (F 1) (A (F 0) x))) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1,U] 2 (by decide) (by decide) (by unfold good; decide)
  have cb2 : C 2 (B U (B D (B D y))) (A U (A (F 0) (A (F 1) x))) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0,U] 2 (by decide) (by decide) (by unfold good; decide)
  have qa0 : C 0 (B U (B D y)) (A (G 1) (A (F 0) x)) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)
  -- Some kept-blank image is nonzero, or the update alone would
  -- need to separate the two colours.
  have split := separate (A D) (A U) u v lm a b (C 0 h) (C 1 h) ma0 mb0 mb1
  obtain ⟨z,nz,ez0,ez1,ez2⟩ :
      ∃ z, z ≠ 0 ∧ C 0 s z = 0 ∧ C 1 s z = 0 ∧ C 2 s z = 0 := by
    by_cases na : A D a = 0
    · have nb : A D b ≠ 0 := by
        intro he
        exact split (by rw [na,map_zero]) (by rw [he,map_zero]) (by rw [he,map_zero])
      exact ⟨_,nb,zb0,zb1,zb2⟩
    · exact ⟨_,na,za0,za1,za2⟩
  have blind' : ∀ q, C 2 s q = 0 :=
    span (A (F 0) a) (A (F 1) b) z (C 0 s) (C 1 s) (C 2 s)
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
    have blind : ∀ z, C 2 t z = 0 :=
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

  -- A kernel vector for the marked blank would force green to vanish
  -- at each of the three right states needed for the final blank.
  have inj : ∀ z, A U z = 0 → z = 0 := by
    intro z ez
    by_contra nz
    have killed (i j q : V)
        (fi : C 0 q (A U i) ≠ 0) (fj : C 0 q (A U j) = 0)
        (gi : C 1 q (A U i) = 0) (gj : C 1 q (A U j) ≠ 0)
        (ki : C 2 q (A U i) = 0) (kj : C 2 q (A U j) = 0) (l : V) :
        C 2 q (A U l) = 0 :=
      span i j z ((C 0 q).comp (A U)) ((C 1 q).comp (A U)) ((C 2 q).comp (A U))
        fi fj (by rw [LinearMap.comp_apply,ez,map_zero])
        gi gj (by rw [LinearMap.comp_apply,ez,map_zero]) nz
        ki kj (by rw [LinearMap.comp_apply,ez,map_zero]) l
    let j := A (G 0) x
    have n0 := killed a b h ma0 mb0 ma1 mb1 ma2 mb2 j
    have n1 := killed (A (F 0) a) (A (F 1) b) (B U s) sa0 sb0 sa1 sb1 sa2 sb2 j
    have n2 := killed (A (G 0) a) (A (G 0) b) (B U h) ha0 hb0 ha1 hb1 ha2 hb2 j
    have nd : C 2 (B U d) (A U j) = 0 := by
      dsimp only [h] at n2
      rw [rm t,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
        LinearMap.smul_apply,smul_eq_mul] at n2
      have n1' : C 2 (B U (B D t)) (A U j) = 0 := n1
      rw [n1',zero_add] at n2
      exact (mul_eq_zero.mp n2).resolve_left nr
    apply ke2
    change C 2 (B U (B U y)) (A U j) = 0
    rw [rm y,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,nd,mul_zero,add_zero]
    exact n0
  -- Hence the left start lies in the span of the two singletons.
  have dep := dependent (A D a) (A D b) (A (F 0) a) (A (F 1) b)
    (C 0 s) (C 1 s) za0 zb0 aa0 za1 zb1 aa1 bb1
  have inside := plane (A D) (A U) x u a b v (C 0 h) (C 1 h)
    lm px inj ma0 mb0 ma1 mb1 dep
  have xt : C 2 t x = 0 := inside (C 2 t) a2 b2
  have xh : C 2 h (A U x) = 0 := inside ((C 2 h).comp (A U)) ma2 mb2
  have green (z : V) (hz : C 2 h z = 0) : C 2 d z = 0 := by
    dsimp only [h] at hz
    rw [rm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hz
    have hs : C 2 (B D t) z = 0 := blind' _
    rw [hs,zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left nr
  have ut : C 2 t (A U x) ≠ 0 := by
    intro hu
    apply ux2
    rw [rm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      green _ xh,mul_zero,add_zero]
    exact hu
  -- A nonzero third test at h would force the blue update coefficient
  -- to be nonzero. The two crossed words lead to a contradiction.
  have vanish : ∀ z, C 2 h z = 0 := by
    intro q
    by_contra nq
    have vb : v b ≠ 0 := by
      intro zb
      have z1 : C 1 s (A U b) = 0 := by
        rw [lm,zb,zero_smul,add_zero]
        exact zb1
      have L := along (A U b) (A (G 1) b) (A U a) q (C 0 h) (C 2 h) (C 1 s) (C 1 h)
        mb0 lb0 ma0 mb2 lb2 ma2 nq mb1 z1
      rw [l1,zb,zero_smul,add_zero] at L
      exact bb1 L
    let z := v b • A U a - v a • A U b
    have fz : C 0 s z = 0 := by
      have i : C 0 s (A D a) = 0 := za0
      have j : C 0 s (A D b) = 0 := zb0
      simp only [z,lm,map_sub,map_smul,map_add,smul_eq_mul,i,j,zero_add]
      ring
    have gz : C 1 s z = 0 := by
      have i : C 1 s (A D a) = 0 := za1
      have j : C 1 s (A D b) = 0 := zb1
      simp only [z,lm,map_sub,map_smul,map_add,smul_eq_mul,i,j,zero_add]
      ring
    have hz : C 2 h z = 0 := by
      have i : C 2 h (A U a) = 0 := ma2
      have j : C 2 h (A U b) = 0 := mb2
      simp only [z,map_sub,map_smul,smul_eq_mul,i,j,mul_zero,sub_zero]
    have nz' : C 0 h z ≠ 0 := by
      have i : C 0 h (A U a) ≠ 0 := ma0
      have j : C 0 h (A U b) = 0 := mb0
      simpa only [z,map_sub,map_smul,smul_eq_mul,j,mul_zero,sub_zero] using mul_ne_zero vb i
    have cut (w : V) (w0 : C 0 s w = 0) (w1 : C 1 s w = 0) : C 2 h w = 0 :=
      along z w (A (F 0) a) (A (F 1) b) (C 0 s) (C 1 s) (C 2 h) (C 0 h)
        fz w0 aa0 gz w1 aa1 bb1 nz' hz
    have ab := cut (A (F 1) a) ab0 ab1
    have ba := cut (A (F 0) b) ba0 ba1
    have kk : C 2 h (A (G 0) x) = 0 := inside ((C 2 h).comp (A (G 0))) ka2 kb2
    have ll : C 2 h (A (G 1) x) = 0 := inside ((C 2 h).comp (A (G 1))) la2 lb2

    have rv : v0 b ≠ 0 := by
      intro bad
      have j : C 0 s (A (G 0) b) = 0 := by
        rw [l0,bad,zero_smul,add_zero]
        exact ba0
      have k : C 1 s (A (G 0) b) = 0 := by
        rw [l0,bad,zero_smul,add_zero]
        exact ba1
      exact triangle (A (G 0) b) z (A (F 0) a) (A (F 1) b)
        (C 1 h) (C 0 h) (C 0 s) (C 1 s)
        kb1 kb0 nz' j fz aa0 k gz aa1 bb1
    have d0 : C 2 h u0 = 0 := by
      have i : C 2 h (A (G 0) b) = 0 := kb2
      rw [l0,map_add,map_smul,smul_eq_mul,ba,zero_add] at i
      exact (mul_eq_zero.mp i).resolve_left rv
    have ah : C 2 h a = 0 := by
      rw [l0,map_add,map_smul,smul_eq_mul,d0,mul_zero,add_zero] at kk
      exact kk
    have bh : C 2 h b ≠ 0 := by
      intro no
      exact triangle a b (A U x) q (C 0 t) (C 1 t) (C 2 t) (C 2 h)
        a0 a1 b1 a2 b2 ut ah no xh nq
    have va : v a = 0 := by
      by_contra va
      have d1 : C 2 h u1 = 0 := by
        have i : C 2 h (A (G 1) a) = 0 := la2
        rw [l1,map_add,map_smul,smul_eq_mul,ab,zero_add] at i
        exact (mul_eq_zero.mp i).resolve_left va
      rw [l1,map_add,map_smul,smul_eq_mul,d1,mul_zero,add_zero] at ll
      exact bh ll
    have eq1 : A (G 1) a = A (F 1) a := by rw [l1,va,zero_smul,add_zero]
    have eqU : A U a = A D a := by rw [lm,va,zero_smul,add_zero]
    have live1 : C 0 h (A (F 1) a) ≠ 0 := by rw [← eq1]; exact qa0
    have first : C 2 h (A (F 0) a) = 0 := by
      have i : C 2 h (A (G 0) a) = 0 := ka2
      rw [l0,map_add,map_smul,smul_eq_mul,d0,mul_zero,add_zero] at i
      exact i
    -- All green tests after a repeated unmarked right transition
    -- vanish, even after the final marked blank.
    have bh0 : C 0 (B U s) (A U b) = 0 :=
      inside (((C 0 (B U s)).comp (A U)).comp (A (F 1))) ca0 sb0
    let l : Test := (C 2 (B U s)).comp (A U)
    have nl : ∀ i, l i = 0 := by
      have la : l a = 0 := inside (l.comp (A (F 0))) sa2 cb2
      have lb : l b = 0 := inside (l.comp (A (F 1))) ca2 sb2
      intro i
      by_contra li
      have lift (z : V) (lz : l z = 0) : C 2 t z = 0 := by
        by_contra zt
        exact triangle a b z i (C 0 t) (C 1 t) (C 2 t) l a0 a1 b1 a2 b2 zt la lb lz li
      exact triangle (A (F 1) a) (A (F 0) a) b (A U x)
        (C 0 h) (C 0 s) (C 2 h) (C 2 t)
        live1 ab0 aa0 ab first bh (lift _ ca2) (lift _ sa2) b2 ut
    let j := A (G 0) x
    have nj : C 2 h (A U j) ≠ 0 := by
      intro e
      have ns : C 2 (B U (B D t)) (A U j) = 0 := nl j
      have nw : C 2 (B U h) (A U j) = 0 :=
        inside (((C 2 (B U h)).comp (A U)).comp (A (G 0))) ha2 hb2
      have nd : C 2 (B U d) (A U j) = 0 := by
        dsimp only [h] at nw
        rw [rm t,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
          LinearMap.smul_apply,smul_eq_mul,ns,zero_add] at nw
        exact (mul_eq_zero.mp nw).resolve_left nr
      apply ke2
      change C 2 (B U (B U y)) (A U j) = 0
      rw [rm y,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
        LinearMap.smul_apply,smul_eq_mul,nd,mul_zero,add_zero]
      exact e
    -- The two right states s and (B U) s must be on the same line.
    have transfer (f : Test) (e : f (B U s) = 0) : f s = 0 :=
      along (B U s) s h t (right C 2 (A U j)) (right C 2 (A U x)) f
        (right C 0 (A U (A (F 0) a))) (nl j) (blind' _) nj (nl x) (blind' _) xh ut sa0 e
    have su0 : C 0 s (A U (A (F 1) a)) = 0 :=
      transfer (right C 0 (A U (A (F 1) a))) ca0
    have su1 : C 1 s (A U (A (F 1) a)) = 0 :=
      transfer (right C 1 (A U (A (F 1) a))) ca1
    have sb0' : C 0 s (A U b) = 0 := transfer (right C 0 (A U b)) bh0
    have sa0' : C 0 s (A U a) = 0 := by rw [eqU]; exact za0
    have sa1' : C 1 s (A U a) = 0 := by rw [eqU]; exact za1
    have sx : C 0 s (A U x) = 0 := inside ((C 0 s).comp (A U)) sa0' sb0'
    have sb : C 0 s b = 0 := inside ((C 0 s).comp (A (F 1))) ab0 bb0
    have sa : C 0 s a = 0 := by
      obtain ⟨m,n,nn,eq⟩ := dependent (A U (A (F 1) a)) (A U a)
        (A (F 0) a) (A (F 1) b) (C 0 s) (C 1 s) su0 sa0' aa0 su1 sa1' aa1 bb1
      have e : m • A (F 1) a + n • a = 0 := by
        apply inj
        rw [map_add,map_smul,map_smul,eq]
      have nn' : n ≠ 0 := by
        intro n0
        have i := congrArg (C 0 h) e
        simp only [map_add,map_smul,smul_eq_mul,n0,zero_mul,add_zero,map_zero] at i
        exact (nn.resolve_right (fun k => k n0)) ((mul_eq_zero.mp i).resolve_right live1)
      have i := congrArg (C 0 s) e
      have ab' : C 0 s (A (F 1) a) = 0 := ab0
      simp only [map_add,map_smul,smul_eq_mul,ab',mul_zero,zero_add,map_zero] at i
      exact (mul_eq_zero.mp i).resolve_left nn'
    exact triangle a (A U x) b (A (F 0) a) (C 0 t) (C 2 t) (C 2 h) (C 0 s)
      a0 a2 ut ah xh bh sa sx sb aa0
  -- Finally t, h, the marked singleton and the right start would
  -- give a triangular table of size four on the right.
  have sig : C 2 (B U y) x = 0 := by
    rw [rm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      green _ (vanish x),mul_zero,add_zero]
    exact xt
  have cross : C 2 (B U h) (A U (A (G 0) x)) = 0 :=
    inside (((C 2 (B U h)).comp (A U)).comp (A (G 0))) ha2 hb2
  exact triangle h t (B U y) y (right C 0 (A U a)) (right C 2 (A U x))
    ((right C 2 (A U (A (G 0) x))).comp (B U)) (right C 2 x)
    ma0 xh ut cross (vanish _) ke2 (vanish _) xt sig xx2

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
theorem OG.S1dc67ec8f867fc42e12a3191b90bd504 : let I := Fin 3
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
  fit B ![0,0,1] ![0,0,1] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ w.drop 2, a.1 = none)) → ∀ c : Fin 3,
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
  apply noEnd (fun l => action (A l)) (fun l => action (B l))
    x u y d u0 u1 (output C) (dot v) (dot v0) (dot r)
  · exact congrArg action hb
  · exact congrArg action hc
  · exact congrArg action hd
  · exact congrArg action he
  · exact update lu
  · exact update f0
  · exact update f1
  · exact update ru
  · exact ok
