import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases


-- The integral plane lemmas below are shared with MixedTwo.lean.
namespace ForwardPlane

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

def act {n : ℕ} (T : Mat n) (x : Vec n) : Vec n :=
  fun i => ∑ j, T i j * x j

def score {n : ℕ} (C : Fin 2 → Fin n → ℤ) (x : Vec 2) (y : Vec n) :=
  ∑ i, ∑ j, C i j * x i * y j

def linear (f : Vec 2 → ℤ) :=
  ∀ (a b : ℤ) (x y : Vec 2), f (a • x + b • y) = a * f x + b * f y

lemma score_linear {n : ℕ} (C : Fin 2 → Fin n → ℤ) (y : Vec n) :
    linear (fun x => score C x y) := by
  intro a b x z
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma span_two (p q : Vec 2) (f g : Vec 2 → ℤ) (hf : linear f) (hg : linear g)
    (fp : f p ≠ 0) (fq : f q = 0) (nq : q ≠ 0)
    (gp : g p = 0) (gq : g q = 0) (z : Vec 2) : g z = 0 := by
  let D := p 0*q 1 - p 1*q 0
  have nz : D ≠ 0 := by
    intro he
    have pair : p 0*q 1 = p 1*q 0 := sub_eq_zero.mp he
    apply nq
    funext i
    have e : q i • p + (0:ℤ) • q = p i • q + (0:ℤ) • q := by
      simp only [zero_smul,add_zero]
      funext j
      fin_cases i <;> fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul] <;>
        first | ring1 | exact (mul_comm _ _).trans pair | exact (mul_comm _ _).trans pair.symm
    have a := congrArg f e
    rw [hf,hf,fq] at a
    have h : q i * f p = 0 := by simpa using a
    exact (mul_eq_zero.mp h).resolve_right fp
  have comb : D • z + (0:ℤ) • q =
      (z 0*q 1-z 1*q 0) • p + (p 0*z 1-p 1*z 0) • q := by
    funext i
    fin_cases i <;> simp [D] <;> ring
  have h := congrArg g comb
  rw [hg,hg,gp,gq] at h
  have t : D * g z = 0 := by simpa using h
  exact (mul_eq_zero.mp t).resolve_left nz

abbrev V := Vec 2
abbrev M := Mat 2
abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev D : L := (none,false)
abbrev F (i : K) : L := (some i,false)

lemma act_linear {n : ℕ} (C : Fin 2 → Fin n → ℤ) (y : Vec n) (Q : Mat 2) :
    linear (fun x => score C (act Q x) y) := by
  intro a b x z
  have eq : act Q (a • x + b • z) = a • act Q x + b • act Q z := by
    funext i
    simp only [act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [eq]
  exact score_linear C y a b _ _

lemma rank_change {n : ℕ} (R T : Mat n) (u v : Vec n)
    (e : ∀ i j, T i j = R i j + u i*v j)
    (C : Fin 2 → Fin n → ℤ) (z : Vec 2) (y : Vec n) :
    score C z (act T y) = score C z (act R y) + score C z u * (∑ j, v j*y j) := by
  have update (i : Fin n) : act T y i = act R y i + u i * (∑ j, v j*y j) := by
    simp only [act,e,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [score,update,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

abbrev U : L := (none,true)
/- Directions in the integral plane, characterized by their
   vanishing linear forms. -/
def along (x y : V) := ∀ f, linear f → f x = 0 → f y = 0

theorem along.trans {x y z : V} (h : along x y) (k : along y z) : along x z :=
  fun f hf e => k f hf (h f hf e)

theorem along.rev {x y : V} (h : along x y) (ny : y ≠ 0) : along y x := by
  intro f hf hy
  by_contra nx
  apply ny
  funext i
  let g : V → ℤ := fun t => f x * t i - x i * f t
  have lg : linear g := by
    intro a b p q
    dsimp only [g]
    rw [hf a b p q]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hz := h g lg (by dsimp only [g]; ring)
  dsimp only [g] at hz
  rw [hy,mul_zero,sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left nx

theorem coordLin (i : Fin 2) : linear (fun z => z i) := by
  intro a b x y
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem linAct (R : M) (f : V → ℤ) (hf : linear f) :
    linear (fun z => f (act R z)) := by
  intro a b p q
  have add : act R (a • p + b • q) = a • act R p + b • act R q := by
    funext j
    simp only [act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [add, hf]

theorem along.map {x y : V} (h : along x y) (R : M) : along (act R x) (act R y) :=
  fun f hf => h _ (linAct R f hf)

theorem along.vanish {x y : V} (h : along x y) (hx : x = 0) : y = 0 := by
  funext i
  exact h _ (coordLin i) (by rw [hx]; rfl)

theorem along.nonzero {x y : V} (h : along x y) (hy : y ≠ 0) : x ≠ 0 :=
  fun hx => hy (h.vanish hx)

theorem span {x y : V} (nx : x ≠ 0) (hy : ¬ along x y)
    (g : V → ℤ) (hg : linear g) (gx : g x = 0) (gy : g y = 0) (z : V) : g z = 0 := by
  have witness : ∃ f, linear f ∧ f x = 0 ∧ f y ≠ 0 := by
    by_contra n
    apply hy
    intro f hf fx
    by_contra fy
    exact n ⟨f,hf,fx,fy⟩
  obtain ⟨f, hf, fx, fy⟩ := witness
  exact span_two y x f g hf hg fy fx nx gy gx z

theorem common {x y z : V} {f : V → ℤ} (hf : linear f) (nx : x ≠ 0)
    (fx : f x = 0) (fy : f y = 0) (nz : f z ≠ 0) : along x y := by
  by_contra h
  exact nz (span nx h _ hf fx fy z)


abbrev Test := Fin 2 → Fin 4 → ℤ
abbrev Forms := K → Test
abbrev W := Vec 4
abbrev R4 := Mat 4
abbrev G (i : K) : L := (some i,true)
def dot {n : ℕ} (a b : Vec n) := ∑ i, a i * b i
def pure (C : Forms) (i : K) (z : V) (w : W) :=
  ∀ k, score (C k) z w ≠ 0 ↔ i = k
def dead (C : Forms) (z : V) (w : W) := ∀ k, score (C k) z w = 0

theorem pure.live {C : Forms} {i : K} {z : V} {w : W} (h : pure C i z w) :
    score (C i) z w ≠ 0 := (h i).mpr rfl
theorem pure.off {C : Forms} {i j : K} {z : V} {w : W} (h : pure C i z w)
    (ne : i ≠ j) : score (C j) z w = 0 := by
  by_contra hn
  exact ne ((h j).mp hn)
theorem pure.left {C : Forms} {i : K} {z : V} {w : W} (h : pure C i z w) :
    z ≠ 0 := by
  intro e
  apply h.live
  simp [e,score]

def eval (C : Test) (z : V) : W →ₗ[ℤ] ℤ where
  toFun w := score C z w
  map_add' a b := by
    simp only [score, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [score, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def applyR (Q : R4) : W →ₗ[ℤ] W where
  toFun w := act Q w
  map_add' a b := by
    funext j
    simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t a := by
    funext j
    simp only [act, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem updateLeft (P T : M) (u v z : V) (h : ∀ i j, T i j = P i j + u i*v j)
    (C : Test) (w : W) :
    score C (act T z) w = score C (act P z) w + score C u w * dot v z := by
  have e : act T z = (1:ℤ) • act P z + dot v z • u := by
    funext i
    simp only [act,h,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,dot]
    rw [mul_comm (∑ j, v j*z j)]
  rw [e]
  have h' := score_linear C w 1 (dot v z) (act P z) u
  simpa only [one_mul,mul_comm (dot v z)] using h'

theorem scoreAlong {C : Forms} {i : K} {x y : V} {z : W}
    (h : pure C i x z) (a : along x y) (ny : y ≠ 0) : pure C i y z := by
  intro k
  rw [← h k]
  exact ⟨fun n e => n (a _ (score_linear (C k) z) e),
    fun n e => n (a.rev ny _ (score_linear (C k) z) e)⟩


theorem updateQ (Q N S : R4) (d r : W) (h : ∀ i j, S i j = N i j + d i*r j)
    (C : Test) (z : V) (w : W) :
    score C z (act Q (act S w)) =
    score C z (act Q (act N w)) + score C z (act Q d) * dot r w := by
  let f := (eval C z).comp (applyR Q)
  have e : act S w = act N w + dot r w • d := by
    funext j
    simp only [act,h,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,dot]
    rw [mul_comm (∑ i, r i*w i)]
  change f (act S w) = f (act N w) + f d * dot r w
  rw [e,map_add,map_smul,smul_eq_mul,mul_comm (dot r w)]

/- In forward order, the two nonzero colours are both blanks in the
   left reader.  Their flagged updates in the right reader have the
   same image as the update from the unflagged to the flagged blank. -/
theorem obstruction (C : Forms) (P T E H : M) (Q R N S B Z : R4)
    (x : V) (y : W) (u v v' : V) (d r ρ σ : W)
    (delA : ∀ i j, T i j = P i j + u i*v j)
    (flagA : ∀ i j, H i j = E i j + u i*v' j)
    (delB : ∀ i j, R i j = Q i j + d i*r j)
    (flagB : ∀ i j, S i j = N i j + d i*ρ j)
    (flagC : ∀ i j, Z i j = B i j + d i*σ j)
    (bD : dead C (act P x) (act Q y))
    (b0 : pure C 0 (act E x) (act Q y))
    (b2 : pure C 2 (act P x) (act B y))
    (oo : pure C 0 (act E (act E x)) (act Q (act Q y)))
    (do' : dead C (act E (act P x)) (act Q (act Q y)))
    (od : dead C (act P (act E x)) (act Q (act Q y)))
    (bb : pure C 2 (act P (act P x)) (act B (act B y)))
    (id' : dead C (act P (act P x)) (act Q (act N y)))
    (bd : dead C (act P (act P x)) (act Q (act B y)))
    (io : dead C (act E (act P x)) (act Q (act N y)))
    (bo : dead C (act E (act P x)) (act Q (act B y)))
    (iu : pure C 1 (act T (act P x)) (act R (act N y)))
    (bu : pure C 2 (act T (act P x)) (act R (act B y)))
    (il : pure C 1 (act H (act P x)) (act R (act N y)))
    (uo : pure C 0 (act E (act T x)) (act Q (act R y)))
    (ub : pure C 2 (act P (act T x)) (act B (act R y)))
    (db : dead C (act P (act P x)) (act B (act Q y)))
    (ob : dead C (act P (act E x)) (act B (act Q y)))
    (gd : dead C (act P (act T x)) (act Q (act S y)))
    (zd : dead C (act P (act T x)) (act Q (act Z y)))
    (go' : pure C 0 (act E (act T x)) (act Q (act S y)))
    (zo : pure C 0 (act E (act T x)) (act Q (act Z y)))
    (ou : pure C 0 (act T (act E x)) (act R (act Q y)))
    (dl : dead C (act H (act P x)) (act R (act Q y))) : False := by
  let p := act P x
  let a := act E x
  let t := act T x
  let q := act Q y
  let b := act N y
  let c := act B y
  have np : p ≠ 0 := b2.left
  have pp : act P p ≠ 0 := bb.left
  -- If both colours vanish at two independent left states after Q,
  -- the rank-one change R - Q cannot distinguish the two colours.
  have force (z : V)
      (hb : ∀ k, (0:K) ≠ k → score (C k) z (act Q b) = 0)
      (hc : ∀ k, (0:K) ≠ k → score (C k) z (act Q c) = 0) :
      along (act P p) z := by
    by_contra hn
    have e (k : K) (hk : (0:K) ≠ k) :
        score (C k) (act T p) (act R b) = score (C k) (act T p) d * dot r b := by
      have h := span pp hn _ (score_linear (C k) (act Q b)) (id' k) (hb k hk) (act T p)
      rw [rank_change Q R d r delB,h,zero_add]
      rfl
    have g (k : K) (hk : (0:K) ≠ k) :
        score (C k) (act T p) (act R c) = score (C k) (act T p) d * dot r c := by
      have h := span pp hn _ (score_linear (C k) (act Q c)) (bd k) (hc k hk) (act T p)
      rw [rank_change Q R d r delB,h,zero_add]
      rfl
    have h1 : score (C 1) (act T p) d * dot r b ≠ 0 := by
      rw [← e 1 (by decide)]
      exact iu.live
    have h2 : score (C 2) (act T p) d * dot r c ≠ 0 := by
      rw [← g 2 (by decide)]
      exact bu.live
    have bad : score (C 1) (act T p) (act R c) = 0 := bu.off (by decide)
    rw [g 1 (by decide)] at bad
    exact mul_ne_zero (mul_ne_zero_iff.mp h1).1 (mul_ne_zero_iff.mp h2).2 bad
  have ep := force (act E p) (fun k _ => io k) (fun k _ => bo k)
  have ry : dot r y ≠ 0 := by
    intro hy
    have e : act R y = q := by
      funext i
      change act R y i = act Q y i
      simp only [act,delB,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
        show (∑ j, r j*y j) = 0 from hy,mul_zero,add_zero]
    have h : score (C 2) (act P t) (act B (act R y)) ≠ 0 := ub.live
    rw [e] at h
    exact h (span_two a p _ _ (score_linear (C 0) q) (act_linear (C 2) (act B q) P)
      b0.live (bD 0) np (ob 2) (db 2) t)
  have qd (k : K) (hk : (0:K) ≠ k) : score (C k) (act E t) (act Q d) = 0 := by
    have z := span_two a p _ _ (score_linear (C 0) q) (act_linear (C k) (act Q q) E)
       b0.live (bD 0) np (oo.off hk) (do' k) t
    have h : score (C k) (act E t) (act Q (act R y)) = 0 := uo.off hk
    rw [updateQ Q Q R d r delB] at h
    change score (C k) (act E t) (act Q (act Q y)) = 0 at z
    rw [z,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right ry
  have et : along (act P p) (act E t) := by
    apply force
    · intro k hk
      have h : score (C k) (act E t) (act Q (act S y)) = 0 := go'.off hk
      rw [updateQ Q N S d ρ flagB,qd k hk,zero_mul,add_zero] at h
      exact h
    · intro k hk
      have h : score (C k) (act E t) (act Q (act Z y)) = 0 := zo.off hk
      rw [updateQ Q B Z d σ flagC,qd k hk,zero_mul,add_zero] at h
      exact h
  have pt : ¬ along (act P p) (act P t) := by
    intro e
    exact go'.live (et _ (score_linear (C 0) (act Q (act S y)))
      (e.rev ub.left _ (score_linear (C 0) (act Q (act S y))) (gd 0)))
  have pa : ¬ along (act P p) (act P a) := by
    intro e
    apply pt
    intro f hf hp
    exact span_two a p _ _ (score_linear (C 0) q) (linAct P f hf)
       b0.live (bD 0) np (e _ hf hp) hp t
  have na : act P a ≠ 0 := by
    intro e
    apply pa
    intro f hf _
    rw [e]
    have l := hf 0 0 p p
    simpa using l
  have dep : act E p = 0 := by
    by_contra hn
    exact pa (ep.trans (common (score_linear (C 0) (act Q q)) hn (do' 0) (od 0) oo.live))
  -- The only change from E to H is in the image of the update
  -- T - P.  Its contribution vanishes on R q, but T a scores there.
  have rq : dot r q ≠ 0 := by
    have t1 : score (C 1) (act H p) (act R b) ≠ 0 := il.live
    have z (k : K) (w : W) : score (C k) (act E p) w = 0 := by simp [dep,score]
    rw [updateLeft E H u v' p flagA,z,zero_add] at t1
    have t2 : score (C 0) (act H p) (act R q) = 0 := dl 0
    rw [updateLeft E H u v' p flagA,z,zero_add] at t2
    have no := (mul_eq_zero.mp t2).resolve_right (mul_ne_zero_iff.mp t1).2
    have t3 : score (C 0) (act T a) (act R q) ≠ 0 := ou.live
    rw [updateLeft P T u v a delA,no,zero_mul,add_zero,rank_change Q R d r delB] at t3
    have hh : score (C 0) (act P a) (act Q q) = 0 := od 0
    rw [hh,zero_add] at t3
    exact (mul_ne_zero_iff.mp t3).2
  have delta (k : K) (hk : (0:K) ≠ k) : score (C k) (act T p) d = 0 := by
    have z := span_two (act E a) (act P a) _ _ (score_linear (C 0) (act Q q))
      (score_linear (C k) (act Q q)) oo.live (od 0) na (oo.off hk) (od k) (act T p)
    have h := span_two (act T a) (act H p) _ _ (score_linear (C 0) (act R q))
      (score_linear (C k) (act R q)) ou.live (dl 0) il.left (ou.off hk) (dl k) (act T p)
    change score (C k) (act T p) (act R q) = 0 at h
    rw [rank_change Q R d r delB,z,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right rq
  have lift (k : K) (hk : (0:K) ≠ k) (w : W) (kill : dead C (act P p) (act Q w)) :
      score (C k) (act T p) (act R w) ≠ 0 → score (C k) (act P t) (act Q w) ≠ 0 := by
    intro h e
    rw [rank_change Q R d r delB,delta k hk,zero_mul,add_zero] at h
    exact h (span pp pt _ (score_linear (C k) (act Q w)) (kill k) e (act T p))
  have one := lift 1 (by decide) b id' iu.live
  have two := lift 2 (by decide) c bd bu.live
  have tp : ¬ along (act P p) (act T p) := by
    intro e
    have h : score (C 1) (act T p) (act R b) ≠ 0 := iu.live
    rw [rank_change Q R d r delB,delta 1 (by decide),zero_mul,add_zero] at h
    exact h (e _ (score_linear (C 1) (act Q b)) (id' 1))
  have off : score (C 1) (act P t) (act Q (act B y)) = 0 := by
    have h : score (C 1) (act T p) (act R c) = 0 := bu.off (by decide)
    rw [rank_change Q R d r delB,delta 1 (by decide),zero_mul,add_zero] at h
    exact span pp tp _ (score_linear (C 1) (act Q c)) (bd 1) h (act P t)
  have h1 : score (C 1) (act P t) (act Q (act S y)) = 0 := gd 1
  have h2 : score (C 2) (act P t) (act Q (act Z y)) = 0 := zd 2
  have h3 : score (C 1) (act P t) (act Q (act Z y)) = 0 := zd 1
  rw [updateQ Q N S d ρ flagB] at h1
  rw [updateQ Q B Z d σ flagC] at h2
  rw [updateQ Q B Z d σ flagC,off,zero_add] at h3
  rcases mul_eq_zero.mp h3 with h | h
  · rw [h,zero_mul,add_zero] at h1
    exact one h1
  · rw [h,mul_zero,add_zero] at h2
    exact two h2


end ForwardPlane
open ForwardPlane

theorem OG.S47b1093d08e5ad2ce43ab25f47ad9397 : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (A : L → M 2) (B : L → M 4) (x : V 2) (y : V 4) (C : Fin 3 → Fin 2 → Fin 4 → ℤ),
  fit 2 A ![2,0,0] ![2,0,0] ∧
  fit 4 B ![0,2,2] ![0,2,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M Letters fit run
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  obtain ⟨u,v,delA,ac⟩ := hA
  obtain ⟨d,r,delB,bc⟩ := hB
  have a1 : A (F 1) = A D := by
    obtain ⟨a,b,h,e⟩ := ac 1
    funext j k
    simpa [F,D] using (e j k).1
  have a1g : A (G 1) = A U := by
    obtain ⟨a,b,h,e⟩ := ac 1
    funext j k
    rw [show A U j k = _ from delA j k]
    have h' := (e j k).2
    change A (G 1) j k = A (F 1) j k + _ at h'
    rw [a1] at h'
    simpa [D] using h'
  have a2 : A (F 2) = A D := by
    obtain ⟨a,b,h,e⟩ := ac 2
    funext j k
    simpa [F,D] using (e j k).1
  have a2g : A (G 2) = A U := by
    obtain ⟨a,b,h,e⟩ := ac 2
    funext j k
    rw [show A U j k = _ from delA j k]
    have h' := (e j k).2
    change A (G 2) j k = A (F 2) j k + _ at h'
    rw [a2] at h'
    simpa [D] using h'
  have b0 : B (F 0) = B D := by
    obtain ⟨a,b,h,e⟩ := bc 0
    funext j k
    simpa [F,D] using (e j k).1
  have b0g : B (G 0) = B U := by
    obtain ⟨a,b,h,e⟩ := bc 0
    funext j k
    rw [show B U j k = _ from delB j k]
    have h' := (e j k).2
    change B (G 0) j k = B (F 0) j k + _ at h'
    rw [b0] at h'
    simpa [D] using h'
  obtain ⟨a0a,a0b,a0h,a0e⟩ := ac 0
  let v' : Fin 2 → ℤ := fun j => v j + (a0h 0 * a0b 0 j + a0h 1 * a0b 1 j)
  have flagA : ∀ i j, A (G 0) i j = A (F 0) i j + u i * v' j := by
    intro i j
    simpa [v',G,F,Fin.sum_univ_succ] using (a0e i j).2
  obtain ⟨b1a,b1b,b1h,b1e⟩ := bc 1
  let ρ : Fin 4 → ℤ := fun j => r j + (b1h 0 * b1b 0 j + b1h 1 * b1b 1 j)
  have flagB : ∀ i j, B (G 1) i j = B (F 1) i j + d i * ρ j := by
    intro i j
    simpa [ρ,G,F,Fin.sum_univ_succ] using (b1e i j).2
  obtain ⟨b2a,b2b,b2h,b2e⟩ := bc 2
  let σ : Fin 4 → ℤ := fun j => r j + (b2h 0 * b2b 0 j + b2h 1 * b2b 1 j)
  have flagC : ∀ i j, B (G 2) i j = B (F 2) i j + d i * σ j := by
    intro i j
    simpa [σ,G,F,Fin.sum_univ_succ] using (b2e i j).2
  have one (l : L) (hl : ([(l : L)].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A l) x) (act (B l) y) ≠ 0 ↔ l.2 = true ∨ l.1 = some k :=
    (ok [l] hl (by simp) k).trans (by simp)
  have pair (l j : L) (hl : ([l,j].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A j) (act (A l) x)) (act (B j) (act (B l) y)) ≠ 0 ↔
      (l.2 = true ∨ l.1 = some k) ∧ (j.2 = true ∨ j.1 = some k) :=
    (ok [l,j] hl (by simp) k).trans (by simp)
  refine obstruction C (A D) (A U) (A (F 0)) (A (G 0))
    (B D) (B U) (B (F 1)) (B (G 1)) (B (F 2)) (B (G 2)) x y u v v' d r ρ σ
    delA flagA delB flagB flagC
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    have h := one D (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := one (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := one (F 2) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (F 0) (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) D (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (F 2) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) D (by decide) k
    rw [a1] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) D (by decide) k
    rw [a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (F 0) (by decide) k
    rw [a1,b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (F 0) (by decide) k
    rw [a2,b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) U (by decide) k
    rw [a1] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) U (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (G 0) (by decide) k
    rw [a1,b0g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair U (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair U (F 2) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (F 2) (by decide) k
    rw [a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (F 2) (by decide) k
    rw [b0,a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) D (by decide) k
    rw [a1g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 2) D (by decide) k
    rw [a2g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) (F 0) (by decide) k
    rw [a1g,b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 2) (F 0) (by decide) k
    rw [a2g,b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) U (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (G 0) (by decide) k
    rw [b0g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
