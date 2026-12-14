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
A forward pair with a three-coordinate left reader is impossible already
at length two when the left does not read green and the right does not
read red or blue. The right width is arbitrary. No assumption on cut
positions is needed. The coordinate definitions follow SharpThree.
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

set_option maxHeartbeats 2500000 in
theorem impossible (A : L → EndW 3) (B : L → EndW n) (x u : V) (y d : W n)
    (C : Out n) (v : Test) (r : W n →ₗ[ℤ] ℤ)
    (ha : A (F 2) = A D)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D) (hd : B (G 0) = B U)
    (lm : ∀ z, A U z = A D z + v z • u)
    (rm : ∀ z, B U z = B D z + r z • d)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 →
      ∀ k : K, C k (go B y w) (go A x w) ≠ 0 ↔ good w k) : False := by
  have live (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2) (e : good w k) : C k (go B y w) (go A x w) ≠ 0 :=
    (ok w h l k).2 e
  have dead (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2) (e : ¬ good w k) : C k (go B y w) (go A x w) = 0 :=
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
  have z2 : C 2 (B (F 2) y) (A D x) ≠ 0 := by
    simpa [go,ha] using live [F 2] 2 (by decide) (by decide) (by unfold good; decide)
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
  have mb0 : C 0 (B U (B D y)) (A U (A (F 1) x)) = 0 := by
    simpa [go,hc] using dead [F 1,U] 0 (by decide) (by decide) (by unfold good; decide)
  have mb1 : C 1 (B U (B D y)) (A U (A (F 1) x)) ≠ 0 := by
    simpa [go,hc] using live [F 1,U] 1 (by decide) (by decide) (by unfold good; decide)
  have ka2 : C 2 (B U (B D y)) (A (G 0) (A (F 0) x)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have kb2 : C 2 (B U (B D y)) (A (G 0) (A (F 1) x)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have kp2 : C 2 (B U (B D y)) (A (G 0) (A D x)) = 0 := by
    simpa [go,hd] using dead [D,G 0] 2 (by decide) (by decide) (by unfold good; decide)
  have kx2 : C 2 (B U y) (A (G 0) x) ≠ 0 := by
    simpa [go,hd] using live [G 0] 2 (by decide) (by decide) (by unfold good; decide)

  have np : p ≠ 0 := by
    intro he
    apply z2
    exact (show C 2 (B (F 2) y) p = 0 by rw [he,map_zero])
  -- At t, the red and blue starting images together with p span V.
  have base := span a b p (C 0 t) (C 1 t)
  have blind : ∀ z, C 2 t z = 0 :=
    base (C 2 t) a0 b0 p0 a1 b1 p1 np a2 b2 p2
  have kill : C 2 h (A (G 0) x) = 0 :=
    base ((C 2 h).comp (A (G 0))) a0 b0 p0 a1 b1 p1 np ka2 kb2 kp2 x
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

set_option maxHeartbeats 2400000 in
open TwoMisses in
theorem OG.S1f9d5700a03ce6607c2e1abb4a38cd91 : let I := Fin 3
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
  fit A ![2,2,0] ![1,0,0] ∧
  fit B ![0,0,2] ![0,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ a ∈ w.drop 2, a.1 = none)) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run
  rintro ⟨A,B,x,y,C,⟨u,v,lu,lc⟩,⟨d,r,ru,rc⟩,ok⟩
  have ha : A (F 2) = A D := by
    obtain ⟨a,b,h,e⟩ := lc 2
    funext i j
    simpa [F,D,Fin.sum_univ_succ] using (e i j).1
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
  apply impossible (n := 3) (fun l => action (A l)) (fun l => action (B l))
    x u y d (output C) (dot v) (dot r)
  · exact congrArg action ha
  · exact congrArg action hb
  · exact congrArg action hc
  · exact congrArg action hd
  · exact update lu
  · exact update ru
  · exact fun w h l k => ok w h (Or.inl l) k
