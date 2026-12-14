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


/- A nonzero channel at the flagged letter cannot disappear under
   the rank-one change if the two blank tests kill that channel. -/
theorem rankTransport (C : Test) (z : V) (Q R N S : R4) (y d r ρ : W)
    (delB : ∀ i j, R i j = Q i j + d i*r j)
    (flagB : ∀ i j, S i j = N i j + d i*ρ j)
    (a : score C z (act R (act Q y)) = 0)
    (b : score C z (act Q (act R y)) = 0)
    (c : score C z (act Q (act S y)) = 0) :
    score C z (act R (act N y)) * dot r y =
    score C z d * (dot r (act N y) * dot r y - dot ρ y * dot r (act Q y)) := by
  rw [rank_change Q R d r delB] at a
  change score C z (act Q (act Q y)) + score C z d * dot r (act Q y) = 0 at a
  rw [updateQ Q Q R d r delB] at b
  rw [updateQ Q N S d ρ flagB] at c
  rw [rank_change Q R d r delB]
  change (score C z (act Q (act N y)) + score C z d * dot r (act N y)) * _ = _
  calc
    _ = score C z d * (dot r (act N y) * dot r y - dot ρ y * dot r (act Q y)) +
        (score C z (act Q (act N y)) + score C z (act Q d) * dot ρ y) * dot r y +
        dot ρ y * ((score C z (act Q (act Q y)) + score C z d * dot r (act Q y)) -
        (score C z (act Q (act Q y)) + score C z (act Q d) * dot r y)) := by ring
    _ = _ := by rw [a,b,c]; ring

theorem obstruction (C : Forms) (P T E H J K' : M) (Q R N S B Z : R4)
    (x : V) (y : W) (u v u' v' : V) (d r α β ρ : W)
    (delA : ∀ i j, T i j = P i j + u i*v j)
    (flagA : ∀ i j, K' i j = J i j + u' i*v' j)
    (delB : ∀ i j, R i j = Q i j + d i*r j)
    (colB : ∀ i j, N i j = Q i j + α i*β j)
    (flagB : ∀ i j, S i j = N i j + d i*ρ j)
    (share : v' = v)
    (alt : (∃ u₀ : V, ∀ i j, H i j = E i j + u₀ i*v j) ∨
      (∃ σ : W, ∀ i j, Z i j = B i j + d i*σ j))
    (bD : dead C (act P x) (act Q y))
    (b0 : pure C 0 (act E x) (act Q y))
    (b1 : pure C 1 (act J x) (act N y))
    (b2 : pure C 2 (act P x) (act B y))
    (oo : pure C 0 (act E (act E x)) (act Q (act Q y)))
    (iu : pure C 1 (act T (act J x)) (act R (act N y)))
    (bu : pure C 2 (act T (act P x)) (act R (act B y)))
    (bl : pure C 2 (act H (act P x)) (act R (act B y)))
    (bg : pure C 2 (act K' (act P x)) (act S (act B y)))
    (bi : dead C (act J (act P x)) (act N (act B y)))
    (ou : pure C 0 (act T (act E x)) (act R (act Q y)))
    (dl : dead C (act H (act P x)) (act R (act Q y)))
    (og : pure C 0 (act K' (act E x)) (act S (act Q y)))
    (dg : dead C (act K' (act P x)) (act S (act Q y)))
    (di : dead C (act J (act P x)) (act N (act Q y)))
    (oi : dead C (act J (act E x)) (act N (act Q y)))
    (ld : dead C (act P (act H x)) (act Q (act R y)))
    (lo : pure C 0 (act E (act H x)) (act Q (act R y)))
    (lb : pure C 2 (act P (act H x)) (act B (act R y)))
    (gd : dead C (act P (act K' x)) (act Q (act S y)))
    (go' : pure C 0 (act E (act K' x)) (act Q (act S y)))
    (gb : pure C 2 (act P (act K' x)) (act B (act S y)))
    (zd : dead C (act P (act T x)) (act Q (act Z y)))
    (zo : pure C 0 (act E (act T x)) (act Q (act Z y)))
    (ub : pure C 2 (act P (act T x)) (act B (act R y)))
    (db : dead C (act P (act P x)) (act B (act Q y)))
    (ob : dead C (act P (act E x)) (act B (act Q y)))
    (bd : dead C (act P (act P x)) (act Q (act B y)))
    (bo : dead C (act E (act P x)) (act Q (act B y)))
    (od : dead C (act P (act E x)) (act Q (act Q y))) : False := by
  let p := act P x
  let a := act E x
  let s := act J x
  let t := act T x
  let h := act H x
  let g := act K' x
  let q := act Q y
  let b := act N y
  let c := act B y
  have np : p ≠ 0 := b2.left
  have plane (M : M) (z : W) (l : dead C (act M p) z)
      (r : dead C (act M a) z) (v : V) : dead C (act M v) z := by
    intro k
    exact span_two a p _ _ (score_linear (C 0) q) (act_linear (C k) z M)
      b0.live (bD 0) np (r k) (l k) v
  have ry : dot r y ≠ 0 := by
    intro hy
    have e : act R y = q := by
      funext i
      change act R y i = act Q y i
      simp only [act,delB,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
        show (∑ j, r j*y j) = 0 from hy,mul_zero,add_zero]
    have w : score (C 2) (act P t) (act B (act R y)) ≠ 0 := ub.live
    rw [e] at w
    exact w (plane P (act B q) db ob t 2)
  have ni : dead C s (act N q) := plane J (act N q) di oi x
  have rq (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act R q) = 0 :=
    span_two (act T a) (act H p) _ _ (score_linear (C 0) (act R q))
      (score_linear (C k) (act R q)) ou.live (dl 0) bl.left (ou.off hk) (dl k) z
  have qr (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q (act R y)) = 0 :=
    span_two (act E h) (act P h) _ _ (score_linear (C 0) (act Q (act R y)))
      (score_linear (C k) (act Q (act R y))) lo.live (ld 0) lb.left (lo.off hk) (ld k) z
  have qs (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q (act S y)) = 0 :=
    span_two (act E g) (act P g) _ _ (score_linear (C 0) (act Q (act S y)))
      (score_linear (C k) (act Q (act S y))) go'.live (gd 0) gb.left (go'.off hk) (gd k) z
  have sq (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act S q) = 0 :=
    span_two (act K' a) (act K' p) _ _ (score_linear (C 0) (act S q))
      (score_linear (C k) (act S q)) og.live (dg 0) bg.left (og.off hk) (dg k) z
  have transport (k : K) (hk : (0:K) ≠ k) (z : V) :=
    rankTransport (C k) z Q R N S y d r ρ delB flagB (rq k hk z) (qr k hk z) (qs k hk z)
  have t1 := transport 1 (by decide) (act T s)
  have live := mul_ne_zero iu.live ry
  rw [t1] at live
  have d1 := (mul_ne_zero_iff.mp live).1
  have d2 : score (C 2) (act T s) d = 0 := by
    have e := transport 2 (by decide) (act T s)
    have z : score (C 2) (act T s) (act R (act N y)) = 0 := iu.off (by decide)
    rw [z,zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (mul_ne_zero_iff.mp live).2
  -- The flagged update at colour 1 must vanish on the right blank.
  have rh : dot ρ q = 0 := by
    by_contra hn
    have z := sq 1 (by decide) s
    rw [rank_change N S d ρ flagB,ni,zero_add] at z
    have sd := (mul_eq_zero.mp z).resolve_right hn
    have qq := rq 1 (by decide) s
    rw [rank_change Q R d r delB,sd,zero_mul,add_zero] at qq
    have aa : score (C 1) s α ≠ 0 := by
      have j : score (C 1) s (act N y) ≠ 0 := b1.live
      have hq := span_two a p _ _ (score_linear (C 0) q) (score_linear (C 1) q)
        b0.live (bD 0) np (b0.off (by decide)) (bD 1) s
      change score (C 1) s (act Q y) = 0 at hq
      rw [rank_change Q N α β colB,hq,zero_add] at j
      exact (mul_ne_zero_iff.mp j).1
    have bq : dot β q = 0 := by
      have j := ni 1
      rw [rank_change Q N α β colB,qq,zero_add] at j
      exact (mul_eq_zero.mp j).resolve_left aa
    have qq0 : score (C 0) s (act Q q) = 0 := by
      have j := ni 0
      rw [rank_change Q N α β colB,show (∑ i, β i*q i) = 0 from bq,mul_zero,add_zero] at j
      exact j
    have hh := span_two (act E a) s _ _ (score_linear (C 0) (act Q q)) (score_linear (C 1) (act Q q))
      oo.live qq0 b1.left (oo.off (by decide)) qq (act T s)
    have bad := sq 1 (by decide) (act T s)
    rw [rank_change N S d ρ flagB,rank_change Q N α β colB,
      show (∑ i, β i*q i) = 0 from bq,mul_zero,add_zero,hh,zero_add] at bad
    exact mul_ne_zero d1 hn bad
  have same (k : K) (z : V) : score (C k) z (act S q) = score (C k) z (act N q) := by
    rw [rank_change N S d ρ flagB,show (∑ i, ρ i*q i) = 0 from rh,mul_zero,add_zero]
  have vp : dot v' p = 0 := by
    have kill (z : V) : score (C 0) (act J z) (act S q) = 0 := by
      rw [same]
      exact plane J (act N q) di oi z 0
    have yes : score (C 0) (act K' a) (act S q) ≠ 0 := og.live
    have no : score (C 0) (act K' p) (act S q) = 0 := dg 0
    rw [updateLeft J K' u' v' a flagA,kill,zero_add] at yes
    rw [updateLeft J K' u' v' p flagA,kill,zero_add] at no
    exact (mul_eq_zero.mp no).resolve_left (mul_ne_zero_iff.mp yes).1
  have jp (k : K) (z : W) : score (C k) (act K' p) z = score (C k) (act J p) z := by
    rw [updateLeft J K' u' v' p flagA,vp,mul_zero,add_zero]
  have sk : along s (act K' p) := by
    have kill : score (C 0) s (act S q) = 0 := by rw [same]; exact ni 0
    exact common (score_linear (C 0) (act S q)) b1.left kill (dg 0) og.live
  have sd2 : score (C 2) s d ≠ 0 := by
    have e : score (C 2) (act K' p) (act S c) ≠ 0 := bg.live
    rw [rank_change N S d ρ flagB,jp 2 (act N c),bi,zero_add] at e
    intro hk
    exact (mul_ne_zero_iff.mp e).1 (sk _ (score_linear (C 2) d) hk)
  -- In particular the unflagged update cannot already act on q.
  have nr : dot r q = 0 := by
    by_contra hn
    have z (k : K) (hk : (0:K) ≠ k) : score (C k) (act E a) d = 0 := by
      have h := rq k hk (act E a)
      have hh : score (C k) (act E a) (act Q q) = 0 := oo.off hk
      rw [rank_change Q R d r delB,hh,zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hn
    exact sd2 (span_two (act T s) (act E a) _ _ (score_linear (C 1) d)
       (score_linear (C 2) d) d1 (z 1 (by decide)) oo.left d2 (z 2 (by decide)) s)
  have plain (k : K) (z : V) : score (C k) z (act R q) = score (C k) z (act Q q) := by
    rw [rank_change Q R d r delB,show (∑ i, r i*q i) = 0 from nr,mul_zero,add_zero]
  have aa : score (C 1) s α ≠ 0 := by
    have j : score (C 1) s (act N y) ≠ 0 := b1.live
    have hq := span_two a p _ _ (score_linear (C 0) q) (score_linear (C 1) q)
      b0.live (bD 0) np (b0.off (by decide)) (bD 1) s
    change score (C 1) s (act Q y) = 0 at hq
    rw [rank_change Q N α β colB,hq,zero_add] at j
    exact (mul_ne_zero_iff.mp j).1
  have bq : dot β q = 0 := by
    have j := ni 1
    have qq := rq 1 (by decide) s
    rw [plain] at qq
    rw [rank_change Q N α β colB,qq,zero_add] at j
    exact (mul_eq_zero.mp j).resolve_left aa
  have sq0 : score (C 0) s (act Q q) = 0 := by
    have j := ni 0
    rw [rank_change Q N α β colB,show (∑ i, β i*q i) = 0 from bq,mul_zero,add_zero] at j
    exact j
  have sh : along s (act H p) := by
    have e : score (C 0) (act H p) (act R q) = 0 := dl 0
    rw [plain] at e
    exact common (score_linear (C 0) (act Q q)) b1.left sq0 e oo.live
  have qd (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q d) = 0 := by
    have e := qr k hk z
    have qq := rq k hk z
    rw [plain] at qq
    rw [updateQ Q Q R d r delB] at e
    change score (C k) z (act Q (act Q y)) = 0 at qq
    rw [qq,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right ry
  have qc (k : K) (hk : (0:K) ≠ k) : score (C k) s (act Q c) = 0 := by
    rcases alt with ⟨u₀,h₀⟩ | ⟨σ,hσ⟩
    · have e : score (C k) (act H p) (act Q c) = 0 := by
        have hv : dot v p = 0 := by rw [← share]; exact vp
        rw [updateLeft E H u₀ v p h₀,hv,mul_zero,add_zero]
        exact bo k
      exact sh.rev bl.left _ (score_linear (C k) (act Q c)) e
    · have j := span_two (act E t) (act P t) _ _ (score_linear (C 0) (act Q (act Z y)))
        (score_linear (C k) (act Q (act Z y))) zo.live (zd 0) ub.left (zo.off hk) (zd k) s
      change score (C k) s (act Q (act Z y)) = 0 at j
      rw [updateQ Q B Z d σ hσ,qd k hk,zero_mul,add_zero] at j
      exact j
  have ds : score (C 1) s d = 0 := by
    have kill (k : K) (hk : (0:K) ≠ k) : score (C k) (act H p) (act Q c) = 0 :=
      sh _ (score_linear (C k) (act Q c)) (qc k hk)
    have f : score (C 1) (act H p) (act R c) = 0 := bl.off (by decide)
    have e : score (C 2) (act H p) (act R c) ≠ 0 := bl.live
    rw [rank_change Q R d r delB,kill 1 (by decide),zero_add] at f
    rw [rank_change Q R d r delB,kill 2 (by decide),zero_add] at e
    exact sh.rev bl.left _ (score_linear (C 1) d)
      ((mul_eq_zero.mp f).resolve_right (mul_ne_zero_iff.mp e).2)
  have sv : score (C 0) p (act Q q) = 0 ∧ score (C 1) (act T p) d = 0 := by
    have hv : dot v p = 0 := by rw [← share]; exact vp
    have sameT (k : K) (z : W) : score (C k) (act T p) z = score (C k) (act P p) z := by
      rw [updateLeft P T u v p delA,hv,mul_zero,add_zero]
    have k1 : score (C 1) (act T p) (act R c) = 0 := bu.off (by decide)
    have k2 : score (C 2) (act T p) (act R c) ≠ 0 := bu.live
    rw [sameT,rank_change Q R d r delB,show score (C 1) (act P p) (act Q c) = 0 from bd 1,zero_add] at k1
    rw [sameT,rank_change Q R d r delB,show score (C 2) (act P p) (act Q c) = 0 from bd 2,zero_add] at k2
    have e := common (score_linear (C 1) d) b1.left ds
      ((mul_eq_zero.mp k1).resolve_right (mul_ne_zero_iff.mp k2).2) d1
    refine ⟨?_,?_⟩
    · exact span_two a p _ _ (score_linear (C 0) q) (act_linear (C 0) (act Q q) P)
        b0.live (bD 0) np (od 0) (e _ (score_linear (C 0) (act Q q)) sq0) x
    · rw [sameT]
      exact (mul_eq_zero.mp k1).resolve_right (mul_ne_zero_iff.mp k2).2
  have e := common (score_linear (C 0) (act Q q)) b1.left sq0 sv.1 oo.live
  exact d1 (e.rev np _ (act_linear (C 1) d T) sv.2)


end ForwardPlane
open ForwardPlane

theorem OG.S9281f076f1e2c179c490aca9d3da2b8e : let V := fun n : ℕ => Fin n → ℤ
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
  fit 4 B ![0,1,2] ![0,1,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M Letters fit run
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  obtain ⟨u,v,delA,ac⟩ := hA
  obtain ⟨d,r,delB,bc⟩ := hB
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
  obtain ⟨a1a,a1b,a1h,a1e⟩ := ac 1
  let u' : Fin 2 → ℤ := fun i => u i + (a1h 0 * a1a 0 i)
  have flagA : ∀ i j, A (G 1) i j = A (F 1) i j + u' i * v j := by
    intro i j
    simpa [u',G,F,Fin.sum_univ_succ] using (a1e i j).2
  obtain ⟨b1a,b1b,b1h,b1e⟩ := bc 1
  let ρ : Fin 4 → ℤ := fun j => r j + (b1h 0 * b1b 0 j)
  have flagB : ∀ i j, B (G 1) i j = B (F 1) i j + d i * ρ j := by
    intro i j
    simpa [ρ,G,F,Fin.sum_univ_succ] using (b1e i j).2
  have colB : ∀ i j, B (F 1) i j = B D i j + b1a 0 i * b1b 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (b1e i j).1
  obtain ⟨a0a,a0b,a0h,a0e⟩ := ac 0
  let u₀ : Fin 2 → ℤ := fun i => u i + (a0h 0 * a0a 0 i + a0h 1 * a0a 1 i)
  have flagH : ∀ i j, A (G 0) i j = A (F 0) i j + u₀ i * v j := by
    intro i j
    simpa [u₀,G,F,Fin.sum_univ_succ] using (a0e i j).2
  have one (l : L) (hl : ([(l : L)].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A l) x) (act (B l) y) ≠ 0 ↔ l.2 = true ∨ l.1 = some k :=
    (ok [l] hl (by simp) k).trans (by simp)
  have pair (l j : L) (hl : ([l,j].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A j) (act (A l) x)) (act (B j) (act (B l) y)) ≠ 0 ↔
      (l.2 = true ∨ l.1 = some k) ∧ (j.2 = true ∨ j.1 = some k) :=
    (ok [l,j] hl (by simp) k).trans (by simp)
  refine obstruction C (A D) (A U) (A (F 0)) (A (G 0)) (A (F 1)) (A (G 1))
    (B D) (B U) (B (F 1)) (B (G 1)) (B (F 2)) (B (G 2)) x y u v u' v d r (b1a 0) (b1b 0) ρ
    delA flagA delB colB flagB rfl (Or.inl ⟨u₀,flagH⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    have h := pair (F 0) (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) U (by decide) k
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) U (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (G 0) (by decide) k
    rw [a2,b0g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (G 1) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (F 1) (by decide) k
    rw [a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) U (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (G 0) (by decide) k
    rw [b0g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (G 1) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair D (G 1) (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair D (F 1) (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (F 1) (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 0) D (by decide) k
    rw [b0g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 0) (F 0) (by decide) k
    rw [b0g,b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 0) (F 2) (by decide) k
    rw [b0g,a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) D (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) (F 0) (by decide) k
    rw [b0] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) (F 2) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 2) D (by decide) k
    rw [a2g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 2) (F 0) (by decide) k
    rw [a2g,b0] at h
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
    have h := pair (F 2) D (by decide) k
    rw [a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (F 0) (by decide) k
    rw [a2,b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) D (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
