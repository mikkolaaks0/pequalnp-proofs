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
namespace ReversePlane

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

/- Three independent singleton states leave at most one direction.
If f vanishes on all three, and so does f after applying Q,
then ker f is preserved by Q (including the case f = 0). -/
theorem transfer4 (C : Forms) (p a : V) (Q : R4) (q b c : W)
    (zero : pure C 0 a q) (blank : dead C p q)
    (first : pure C 1 p b) (second : pure C 2 p c)
    (h0 : score (C 0) p (act Q q) = 0) (h1 : score (C 0) p (act Q b) = 0)
    (h2 : score (C 0) p (act Q c) = 0)
    (d : W) (hd : score (C 0) p d = 0) : score (C 0) p (act Q d) = 0 := by
  by_contra hn
  let L : Fin 5 → W := ![q,b,c,d,act Q d]
  have li : LinearIndependent ℤ L := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have rel (f : W →ₗ[ℤ] ℤ) : g 0 * f q + (g 1 * f b + (g 2 * f c +
        (g 3 * f d + g 4 * f (act Q d)))) = 0 := by
      have e := congrArg f hg
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,L] using e
    have four : g 4 = 0 := by
      have h := rel (eval (C 0) p)
      change g 0 * score (C 0) p q + (g 1 * score (C 0) p b +
        (g 2 * score (C 0) p c + (g 3 * score (C 0) p d +
        g 4 * score (C 0) p (act Q d)))) = 0 at h
      rw [blank,first.off (by decide : (1:K) ≠ 0),second.off (by decide : (2:K) ≠ 0),hd] at h
      exact (mul_eq_zero.mp (show g 4 * score (C 0) p (act Q d) = 0 by simpa using h)).resolve_right hn
    have three : g 3 = 0 := by
      have h := rel ((eval (C 0) p).comp (applyR Q))
      simp only [four,zero_mul,add_zero] at h
      change g 0 * score (C 0) p (act Q q) + (g 1 * score (C 0) p (act Q b) +
        (g 2 * score (C 0) p (act Q c) + g 3 * score (C 0) p (act Q d))) = 0 at h
      rw [h0,h1,h2] at h
      exact (mul_eq_zero.mp (show g 3 * score (C 0) p (act Q d) = 0 by simpa using h)).resolve_right hn
    have two : g 2 = 0 := by
      have h := rel (eval (C 2) p)
      simp only [four,three,zero_mul,add_zero] at h
      change g 0 * score (C 2) p q + (g 1 * score (C 2) p b + g 2 * score (C 2) p c) = 0 at h
      rw [blank,first.off (by decide : (1:K) ≠ 2)] at h
      exact (mul_eq_zero.mp (show g 2 * score (C 2) p c = 0 by simpa using h)).resolve_right second.live
    have one : g 1 = 0 := by
      have h := rel (eval (C 1) p)
      simp only [four,three,two,zero_mul,add_zero] at h
      change g 0 * score (C 1) p q + g 1 * score (C 1) p b = 0 at h
      rw [blank] at h
      exact (mul_eq_zero.mp (show g 1 * score (C 1) p b = 0 by simpa using h)).resolve_right first.live
    have none : g 0 = 0 := by
      have h := rel (eval (C 0) a)
      simp only [four,three,two,one,zero_mul,add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right zero.live
    intro i
    fin_cases i <;> first | exact none | exact one | exact two | exact three | exact four
  have n := li.fintype_card_le_finrank
  simp only [W,Vec,Module.finrank_pi,Fintype.card_fin] at n
  exact (by decide : ¬ (5 : ℕ) ≤ 4) n


theorem finish4 (C : Forms) (p a t : V) (q b c d z : W)
    (zero : pure C 0 a q) (blank : dead C p q)
    (first : pure C 1 p b) (second : pure C 2 p c)
    (hd : score (C 0) p d = 0)
    (pd : score (C 1) p d = 0)
    (td : score (C 1) t d ≠ 0)
    (tq : score (C 1) t q = 0)
    (tc : score (C 1) t c = 0)
    (ac : score (C 0) a c = 0)
    (ad : score (C 0) a d = 0) : score (C 0) p z = 0 := by
  by_contra hn
  let L : Fin 5 → W := ![q,b,c,d,z]
  have li : LinearIndependent ℤ L := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have rel (f : W →ₗ[ℤ] ℤ) : g 0 * f q + (g 1 * f b + (g 2 * f c +
        (g 3 * f d + g 4 * f (z)))) = 0 := by
      have e := congrArg f hg
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,L] using e
    have four : g 4 = 0 := by
      have h := rel (eval (C 0) p)
      change g 0 * score (C 0) p q + (g 1 * score (C 0) p b +
        (g 2 * score (C 0) p c + (g 3 * score (C 0) p d +
        g 4 * score (C 0) p (z)))) = 0 at h
      rw [blank,first.off (by decide : (1:K) ≠ 0),second.off (by decide : (2:K) ≠ 0),hd] at h
      exact (mul_eq_zero.mp (show g 4 * score (C 0) p (z) = 0 by simpa using h)).resolve_right hn
    have one : g 1 = 0 := by
      have h := rel (eval (C 1) p)
      simp only [four,zero_mul,add_zero] at h
      change g 0 * score (C 1) p q + (g 1 * score (C 1) p b +
        (g 2 * score (C 1) p c + g 3 * score (C 1) p d)) = 0 at h
      rw [blank,second.off (by decide : (2:K) ≠ 1),pd] at h
      exact (mul_eq_zero.mp (show g 1 * score (C 1) p b = 0 by simpa using h)).resolve_right first.live
    have none : g 0 = 0 := by
      have h := rel (eval (C 0) a)
      simp only [four,one,zero_mul,add_zero,zero_add] at h
      change g 0 * score (C 0) a q + (g 2 * score (C 0) a c + g 3 * score (C 0) a d) = 0 at h
      rw [ac,ad] at h
      exact (mul_eq_zero.mp (show g 0 * score (C 0) a q = 0 by simpa using h)).resolve_right zero.live
    have three : g 3 = 0 := by
      have h := rel (eval (C 1) t)
      simp only [four,one,zero_mul,add_zero,zero_add] at h
      change g 0 * score (C 1) t q + (g 2 * score (C 1) t c + g 3 * score (C 1) t d) = 0 at h
      rw [tq,tc] at h
      exact (mul_eq_zero.mp (show g 3 * score (C 1) t d = 0 by simpa using h)).resolve_right td
    have two : g 2 = 0 := by
      have h := rel (eval (C 2) p)
      simp only [four,three,one,none,zero_mul,add_zero,zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right second.live
    intro i
    fin_cases i <;> first | exact none | exact one | exact two | exact three | exact four
  have n := li.fintype_card_le_finrank
  simp only [W,Vec,Module.finrank_pi,Fintype.card_fin] at n
  exact (by decide : ¬ (5 : ℕ) ≤ 4) n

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

/- All the tests used below have length at most two. The right
   reader runs in reverse. The kept colour 0 agrees with a blank
   on that reader, while colour 2 does so on the left. -/
theorem obstruction (C : Forms) (P T E J H E' : M) (Q R N S B2 G2 : R4)
    (x : V) (y : W) (u v u' : V) (d r α β δ ρ : W)
    (delA : ∀ i j, T i j = P i j + u i*v j)
    (flagA : ∀ i j, H i j = J i j + u' i*v j)
    (delB : ∀ i j, R i j = Q i j + d i*r j)
    (colB : ∀ i j, N i j = Q i j + α i*β j)
    (flagB : ∀ i j, S i j = N i j + δ i*ρ j)
    (share : δ = d ∨ ρ = r)
    (switch : ρ = r ∨
      (∃ l : W, ∀ i j, G2 i j = B2 i j + d i * l j) ∨
      (∃ l : W, ∀ i j, G2 i j = B2 i j + l i * r j))
    (lin : ∃ h : ℤ, ∀ i, δ i = d i + h * α i)
    (bD : dead C (act P x) (act Q y))
    (b0 : pure C 0 (act E x) (act Q y))
    (b1 : pure C 1 (act J x) (act N y))
    (c : W) (b2 : pure C 2 (act P x) c)
    (d1 : dead C (act J (act P x)) (act Q (act N y)))
    (d2 : dead C (act P (act P x)) (act Q c))
    (o1 : dead C (act J (act E x)) (act Q (act N y)))
    (o2 : dead C (act P (act E x)) (act Q c))
    (u1 : pure C 1 (act J (act T x)) (act R (act N y)))
    (u2 : pure C 2 (act P (act T x)) (act R c))
    (do' : dead C (act E (act P x)) (act Q (act Q y)))
    (oo : pure C 0 (act E (act E x)) (act Q (act Q y)))
    (uo : pure C 0 (act E (act T x)) (act R (act Q y)))
    (bo : dead C (act E (act P x)) (act B2 (act Q y)))
    (zo : pure C 0 (act E (act T x)) (act G2 (act Q y)))
    (zd : dead C (act P (act T x)) (act G2 (act Q y)))
    (io : dead C (act E (act J x)) (act N (act Q y)))
    (id' : dead C (act P (act J x)) (act N (act Q y)))
    (go' : pure C 0 (act E (act H x)) (act S (act Q y)))
    (gd : dead C (act P (act H x)) (act S (act Q y)))
    (dl : dead C (act E' (act P x)) (act Q (act R y)))
    (ol : pure C 0 (act E' (act E x)) (act Q (act R y)))
    (bl : pure C 2 (act E' (act P x)) (act B2 (act R y)))
    (bu : pure C 2 (act T (act P x)) (act B2 (act R y)))
    (dz : dead C (act T (act P x)) (act Q (act G2 y)))
    (oz : pure C 0 (act T (act E x)) (act Q (act G2 y)))
    (ou : pure C 0 (act T (act E x)) (act Q (act R y)))
    (dg : dead C (act H (act P x)) (act Q (act S y)))
    (og : pure C 0 (act H (act E x)) (act Q (act S y))) : False := by
  let p := act P x
  let a := act E x
  let t := act T x
  let s := act J x
  let g := act H x
  let q := act Q y
  let b := act N y
  have np : p ≠ 0 := b2.left
  have plane (M : M) (z : W) (l : dead C (act M p) z)
      (r : dead C (act M a) z) (v : V) : dead C (act M v) z := by
    intro k
    exact span_two a p _ _ (score_linear (C 0) q) (act_linear (C k) z M)
      b0.live (bD 0) np (r k) (l k) v
  have iq (i : K) (z : W) (v : V) (kill : dead C v (act Q z))
      (yes : pure C i v (act R z)) : pure C i v d := by
    have e (k : K) : score (C k) v (act R z) = score (C k) v d * dot r z := by
      rw [rank_change Q R d r delB,kill,zero_add]
      rfl
    have nz := yes.live
    rw [e] at nz
    have nr := (mul_ne_zero_iff.mp nz).2
    intro k
    rw [← yes k,e]
    exact ⟨fun h => mul_ne_zero h nr,fun h => (mul_ne_zero_iff.mp h).1⟩
  have first := iq 1 b (act J t) (plane J (act Q b) d1 o1 t) u1
  have second := iq 2 c (act P t) (plane P (act Q c) d2 o2 t) u2
  have nr : dot r q = 0 := by
    have e (k : K) (hk : (0:K) ≠ k) : score (C k) (act E t) d * dot r q = 0 := by
      have h := uo.off hk
      have z := span_two a p _ _ (score_linear (C 0) q) (act_linear (C k) (act Q q) E)
        b0.live (bD 0) np (oo.off hk) (do' k) t
      change score (C k) (act E t) (act R q) = 0 at h
      rw [rank_change Q R d r delB,z,zero_add] at h
      exact h
    by_contra hn
    have h1 := (mul_eq_zero.mp (e 1 (by decide))).resolve_right hn
    have h2 := (mul_eq_zero.mp (e 2 (by decide))).resolve_right hn
    have a1 := common (score_linear (C 1) d) second.left
      (second.off (by decide : (2:K) ≠ 1)) h1 first.live
    exact second.live (a1.rev uo.left _ (score_linear (C 2) d) h2)
  have f0 (v : V) : score (C 0) v d = 0 :=
    span_two (act J t) (act P t) _ _ (score_linear (C 1) d) (score_linear (C 0) d)
      first.live (second.off (by decide)) second.left (first.off (by decide))
      (second.off (by decide)) v
  have same (z : V) : score (C 0) z (act S q) = score (C 0) z (act N q) := by
    rw [rank_change N S δ ρ flagB]
    rcases share with h | h
    · rw [h,f0,zero_mul,add_zero]
    · rw [h,show (∑ j, r j * q j) = 0 from nr,mul_zero,add_zero]
  have eg : score (C 0) (act E g) (act N q) ≠ 0 := by
    rw [← same]
    exact go'.live
  have pg : score (C 0) (act P g) (act N q) = 0 := by rw [← same]; exact gd 0
  have allP (z : V) : score (C 0) (act P z) (act N q) = 0 :=
    span_two g s _ _ (act_linear (C 0) (act N q) E) (act_linear (C 0) (act N q) P)
      eg (io 0) b1.left pg (id' 0) z
  have lineP (z : V) : along p (act P z) :=
    common (score_linear (C 0) (act N q)) np (allP x) (allP z) eg
  have ep : along p (act E p) := by
    rcases switch with h | h
    · by_cases eq : dot β q = 0
      · have pq : score (C 0) p (act Q q) = 0 := by
          have e : score (C 0) p (act N q) = 0 := allP x
          rw [rank_change Q N α β colB,show (∑ j, β j*q j) = 0 from eq,mul_zero,add_zero] at e
          exact e
        exact common (score_linear (C 0) (act Q q)) np pq (do' 0) oo.live
      have kill (z : V) : score (C 1) (act E z) b = 0 := by
        have h1 : score (C 1) (act E g) (act N q) = 0 := by
          have e : score (C 1) (act E g) (act S q) = 0 := go'.off (by decide)
          rw [rank_change N S δ ρ flagB,h,show (∑ j, r j*q j) = 0 from nr,mul_zero,add_zero] at e
          exact e
        have h2 := span_two g s _ _ (act_linear (C 0) (act N q) E) (act_linear (C 1) (act N q) E)
          eg (io 0) b1.left h1 (io 1) z
        have h3 := span_two a p _ _ (score_linear (C 0) q) (act_linear (C 1) (act Q q) E)
          b0.live (bD 0) np (oo.off (by decide)) (do' 1) z
        have h4 := span_two a p _ _ (score_linear (C 0) q) (score_linear (C 1) q)
          b0.live (bD 0) np (b0.off (by decide)) (bD 1) (act E z)
        change score (C 1) (act E z) (act N q) = 0 at h2
        rw [rank_change Q N α β colB,h3,zero_add] at h2
        have ha := (mul_eq_zero.mp h2).resolve_right eq
        change score (C 1) (act E z) (act N y) = 0
        rw [rank_change Q N α β colB,h4,ha,zero_mul,add_zero]
      have h0 := common (score_linear (C 1) b) oo.left (kill a) (kill p) b1.live
      have he : act E p = 0 := by
        by_contra he
        exact oo.live (h0.rev he _ (score_linear (C 0) (act Q q)) (do' 0))
      intro f hf _
      rw [he]
      have hz := hf 0 0 p p
      simpa using hz
    · have h2 (z : V) : score (C 0) z (act G2 q) = score (C 0) z (act B2 q) := by
        rcases h with ⟨l,hl⟩ | ⟨l,hl⟩
        · rw [rank_change B2 G2 d l hl,f0,zero_mul,add_zero]
        · rw [rank_change B2 G2 l r hl,show (∑ j, r j*q j) = 0 from nr,mul_zero,add_zero]
      have h0 : score (C 0) (act E p) (act G2 q) = 0 := by rw [h2]; exact bo 0
      exact common (score_linear (C 0) (act G2 q)) np
        ((lineP t).rev second.left _ (score_linear (C 0) (act G2 q)) (zd 0)) h0 zo.live
  have ps : along p s :=
    common (act_linear (C 0) (act N q) E) np
       (ep _ (score_linear (C 0) (act N q)) (allP x)) (io 0) eg
  have sp := ps.rev b1.left
  have singleton : pure C 1 p b := scoreAlong b1 sp np
  have no : (∑ j, β j * y j) ≠ 0 := by
    have h := singleton.live
    change score (C 1) p (act N y) ≠ 0 at h
    rw [rank_change Q N α β colB,bD,zero_add] at h
    exact (mul_ne_zero_iff.mp h).2
  have ha : score (C 0) p α = 0 := by
    have h := singleton.off (by decide : (1:K) ≠ 0)
    change score (C 0) p (act N y) = 0 at h
    rw [rank_change Q N α β colB,bD,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right no
  have pq : score (C 0) p (act Q q) = 0 := by
    have e : score (C 0) p (act N q) = 0 := allP x
    rw [rank_change Q N α β colB,ha,zero_mul,add_zero] at e
    exact e
  have pb : score (C 0) p (act Q b) = 0 :=
    sp _ (score_linear (C 0) (act Q b)) (plane J (act Q b) d1 o1 x 0)
  have pc : score (C 0) p (act Q c) = 0 := plane P (act Q c) d2 o2 x 0
  have force (z : W) (hz : score (C 0) p z = 0) : score (C 0) p (act Q z) = 0 :=
    transfer4 C p a Q q b c b0 bD singleton b2 pq pb pc z hz
  have rr : score (C 0) p (act R y) = 0 := by
    rw [rank_change Q R d r delB,bD,f0,zero_mul,add_zero]
  have ss : score (C 0) p (act S y) = 0 := by
    have hs := singleton.off (by decide : (1:K) ≠ 0)
    change score (C 0) p (act N y) = 0 at hs
    obtain ⟨k,hk⟩ := lin
    have he : δ = d + k • α := by funext i; exact hk i
    have hd : score (C 0) p δ = 0 := by
      change eval (C 0) p δ = 0
      rw [he,map_add,map_smul,show eval (C 0) p d = 0 from f0 p,
        show eval (C 0) p α = 0 from ha,smul_zero,add_zero]
    rw [rank_change N S δ ρ flagB,hs,hd,zero_mul,add_zero]
  have tp : along p (act T p) := by
    by_contra bad
    have cl : along p (act E' p) :=
      common (score_linear (C 0) (act Q (act R y))) np (force _ rr) (dl 0) ol.live
    let w := act B2 (act R y)
    have pw : pure C 2 p w := scoreAlong bl (cl.rev bl.left) np
    have off (k : K) (hk : (2:K) ≠ k) (v : V) : score (C k) v w = 0 :=
      span np bad _ (score_linear (C k) w) (pw.off hk) (bu.off hk) v
    have tq := span_two a p _ _ (score_linear (C 0) q) (score_linear (C 1) q)
      b0.live (bD 0) np (b0.off (by decide)) (bD 1) (act J t)
    have hz := finish4 C p a (act J t) q b w d (act Q (act G2 y)) b0 bD singleton pw
      (f0 p) ((lineP t).rev second.left _ (score_linear (C 1) d) (second.off (by decide)))
      first.live tq (off 1 (by decide) _) (off 0 (by decide) _) (f0 a)
    exact bad (common (score_linear (C 0) (act Q (act G2 y))) np hz (dz 0) oz.live)
  have hp : along p (act H p) :=
    common (score_linear (C 0) (act Q (act S y))) np (force _ ss) (dg 0) og.live
  have vp : dot v p = 0 := by
    let l := act Q (act R y)
    have h : score (C 0) (act T p) l = 0 := tp _ (score_linear (C 0) l) (force _ rr)
    have g : score (C 0) (act T a) l ≠ 0 := ou.live
    have kill (z : V) : score (C 0) (act P z) l = 0 :=
      lineP z _ (score_linear (C 0) l) (force _ rr)
    rw [updateLeft P T u v p delA,kill,zero_add] at h
    rw [updateLeft P T u v a delA,kill,zero_add] at g
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero_iff.mp g).1
  have base : score (C 1) p d = 0 :=
    (lineP t).rev second.left _ (score_linear (C 1) d) (second.off (by decide))
  have jp : score (C 1) (act J p) d = 0 := by
    have h := hp _ (score_linear (C 1) d) base
    rw [updateLeft J H u' v p flagA,vp,mul_zero,add_zero] at h
    exact h
  have px : along p x :=
    common (act_linear (C 1) d J) np jp (ps _ (score_linear (C 1) d) base) first.live
  exact first.live ((tp.trans (px.map T)) _ (act_linear (C 1) d J) jp)


end ReversePlane
open ReversePlane

theorem OG.S33e1dc1687d4c76b97cd3eef716f94ce : let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![2,1,0] ![0,0,0] ∧
  fit 4 B ![0,1,2] ![0,1,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M Letters fit run
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  obtain ⟨u,v,delA,ac⟩ := hA
  obtain ⟨d,r,delB,bc⟩ := hB
  have a2 : A (F 2) = A D := by
    obtain ⟨a,b,h,e⟩ := ac 2
    funext i j
    simpa [F,D] using (e i j).1
  have b0 : B (F 0) = B D := by
    obtain ⟨a,b,h,e⟩ := bc 0
    funext i j
    simpa [F,D] using (e i j).1
  obtain ⟨aa,ab,ah,ae⟩ := ac 1
  let u' : Fin 2 → ℤ := fun i => u i + ah 0 * aa 0 i
  have flagA : ∀ i j, A (G 1) i j = A (F 1) i j + u' i * v j := by
    intro i j
    simpa [u',G,F,Fin.sum_univ_succ] using (ae i j).2
  obtain ⟨a,b,h,e⟩ := bc 1
  have colB : ∀ i j, B (F 1) i j = B D i j + a 0 i * b 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (e i j).1
  let δ : Fin 4 → ℤ := fun i => d i + (if 1 = 0 then h 0 * a 0 i else 0)
  let ρ : Fin 4 → ℤ := fun j => r j + (if 1 = 1 then h 0 * b 0 j else 0)
  have flagB : ∀ i j, B (G 1) i j = B (F 1) i j + δ i * ρ j := by
    intro i j
    simpa [δ,ρ,G,F,Fin.sum_univ_succ] using (e i j).2
  have share : δ = d ∨ ρ = r := by
    left; funext i; simp [δ]
  have lin : ∃ t : ℤ, ∀ i, δ i = d i + t * a 0 i := by
    refine ⟨if 1 = 0 then h 0 else 0,?_⟩
    intro i
    simp [δ]
  have a2g : A (G 2) = A U := by
    obtain ⟨a,b,h,e⟩ := ac 2
    funext i j
    rw [show A U i j = _ from delA i j]
    have h' := (e i j).2
    change A (G 2) i j = A (F 2) i j + _ at h'
    rw [a2] at h'
    simpa [D] using h'
  have b0g : B (G 0) = B U := by
    obtain ⟨a,b,h,e⟩ := bc 0
    funext i j
    rw [show B U i j = _ from delB i j]
    have h' := (e i j).2
    change B (G 0) i j = B (F 0) i j + _ at h'
    rw [b0] at h'
    simpa [D] using h'
  have switch : ρ = r ∨
      (∃ l : W, ∀ i j, B (G 2) i j = B (F 2) i j + d i * l j) ∨
      (∃ l : W, ∀ i j, B (G 2) i j = B (F 2) i j + l i * r j) := by
    obtain ⟨s,t,f,eq⟩ := bc 2
    refine Or.inr (Or.inr ⟨fun i => d i + (f 0 * s 0 i + f 1 * s 1 i),?_⟩)
    intro i j
    simpa [G,F,Fin.sum_univ_succ] using (eq i j).2
  have one (l : L) (hl : ([(l : L)].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A l) x) (act (B l) y) ≠ 0 ↔ l.2 = true ∨ l.1 = some k :=
    (ok [l] hl (by simp) k).trans (by simp)
  have pair (l j : L) (hl : ([l,j].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A j) (act (A l) x)) (act (B l) (act (B j) y)) ≠ 0 ↔
      (l.2 = true ∨ l.1 = some k) ∧ (j.2 = true ∨ j.1 = some k) :=
    (ok [l,j] hl (by simp) k).trans (by simp)
  refine obstruction C (A D) (A U) (A (F 0)) (A (F 1)) (A (G 1)) (A (G 0))
    (B D) (B U) (B (F 1)) (B (G 1)) (B (F 2)) (B (G 2)) x y u v u' d r (a 0) (b 0) δ ρ
    delA flagA delB colB flagB share switch lin ?_ ?_ ?_ (act (B (F 2)) y) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    have h := one D (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := one (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := one (F 1) (by decide) k
    simpa [F,G,D,U] using h
  · intro k
    have h := one (F 2) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (F 1) (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair D (F 2) (by decide) k
    rw [a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (F 1) (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (F 2) (by decide) k
    rw [b0,a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair U (F 1) (by decide) k
    simpa [F,G,D,U] using h
  · intro k
    have h := pair U (F 2) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (F 0) (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair U (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (F 0) (by decide) k
    rw [b0,a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 2) (F 0) (by decide) k
    rw [b0,a2g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 2) D (by decide) k
    rw [a2g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (F 0) (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) D (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) D (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair D (G 0) (by decide) k
    rw [b0g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (G 0) (by decide) k
    rw [b0,b0g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (G 0) (by decide) k
    rw [a2,b0g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) U (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (G 2) (by decide) k
    rw [a2g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (G 2) (by decide) k
    rw [b0,a2g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) U (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (G 1) (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (G 1) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h

