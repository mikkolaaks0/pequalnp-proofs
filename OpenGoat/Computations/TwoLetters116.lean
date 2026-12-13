import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Two-letter tests exclude all 116 width-two layouts

Both readers run forward. The score for each target is a bilinear
form in the two final states. Both states have two integer entries.

ShortWords.all_116 excludes all entries in the list using only
words of length at most two containing at most one blank.
ShortWords.optimal_uniform proves that two is the smallest such bound.
ShortWords.layout_case states the unrestricted-length conclusion
for each valid index. The main improvements over the three-letter
proof are noGap and sharedKernel, which handle singular blank maps.
-/

namespace ShortWords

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

theorem scoreR (C : M) (x : V) : linear (fun y => score C x y) := by
  intro a b y z
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem actR (C : M) (x : V) (Q : M) :
    linear (fun y => score C x (act Q y)) := by
  intro a b y z
  have eq : act Q (a • y + b • z) = a • act Q y + b • act Q z := by
    funext i
    simp only [act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [eq]
  exact scoreR C x _ _ _ _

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
abbrev Family := K → M
abbrev Reader := L → M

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

theorem commonAct (R : M) {x y : V} (nx : x ≠ 0) (rx : act R x = 0)
    (ry : act R y = 0) (nz : ¬ ∀ z, act R z = 0) : along x y := by
  by_contra dis
  apply nz
  intro z
  funext i
  exact span nx dis _ (linAct R _ (coordLin i))
    (by rw [rx]; rfl) (by rw [ry]; rfl) z

def Pure (C : Family) (i : K) (x y : V) : Prop :=
  ∀ c, score (C c) x y ≠ 0 ↔ i = c

def Dead (C : Family) (x y : V) : Prop :=
  ∀ c, score (C c) x y = 0

section
variable {C : Family} {i j : K} {a b d e p q r s t : V}

theorem Pure.live (h : Pure C i a b) : score (C i) a b ≠ 0 := (h i).mpr rfl
theorem Pure.off (h : Pure C i a b) (ne : i ≠ j) : score (C j) a b = 0 := by
  by_contra n
  exact ne ((h j).mp n)
theorem Pure.left (h : Pure C i a b) : a ≠ 0 := by
  intro ha
  apply h.live
  simp [ha,score]
theorem Pure.right (h : Pure C i a b) : b ≠ 0 := by
  intro hb
  apply h.live
  simp [hb,score]

/- If a nonzero, rejected right state occurs with the left state
   of colour zero, every other accepted zero word must have that
   same left direction. -/
theorem axis (ad : Pure C 0 a d) (et : Pure C 0 e t)
    (pq : Pure C 1 p q) (rs : Pure C 2 r s)
    (ab : Dead C a b) (nb : b ≠ 0) : along a e := by
  by_contra dis
  have zz (k : K) (hk : (0 : K) ≠ k) (v : V) : score (C k) a v = 0 :=
    span_two d b _ _ (scoreR (C 0) a) (scoreR (C k) a) ad.live (ab 0)
      nb (ad.off hk) (ab k) v
  have ot (k : K) (hk : (0 : K) ≠ k) (u : V) : score (C k) u t = 0 :=
    span ad.left dis _ (score_linear (C k) t) (zz k hk t) (et.off hk) u
  have pa : ¬ along a p := fun hp =>
    pq.live (hp _ (score_linear (C 1) q) (zz 1 (by decide) q))
  have pz : score (C 2) p s = 0 :=
    span_two q t _ _ (scoreR (C 1) p) (scoreR (C 2) p) pq.live
      (ot 1 (by decide) p) et.right (pq.off (by decide)) (ot 2 (by decide) p) s
  exact rs.live (span ad.left pa _ (score_linear (C 2) s) (zz 2 (by decide) s) pz r)

theorem direction (P Q R : M) (x y : V)
    (ad : Pure C 0 a d) (et : Pure C 0 (act P a) (act R d))
    (pq : Pure C 1 p q) (rs : Pure C 2 r s)
    (di : Dead C a (act Q y)) (dk : Dead C (act P a) (act Q d))
    (nq : ¬ ∀ z, act Q z = 0) (rd : act R y = d)
    (start : score (C 1) x y ≠ 0) : along a (act P a) := by
  by_cases byn : act Q y = 0
  · by_cases bdn : act Q d = 0
    · have dy : along d y := commonAct Q ad.right bdn byn nq
      have td := dy.map R
      rw [rd] at td
      exact common (score_linear (C 1) y) ad.left
        (dy _ (scoreR _ _) (ad.off (by decide)))
        ((td.trans dy) _ (scoreR _ _) (et.off (by decide))) start
    · exact (axis et ad pq rs dk bdn).rev ad.left
  · exact axis ad et pq rs di byn

theorem apart (P Q : M) {j : K} (ne : (0 : K) ≠ j)
    (ad : Pure C 0 a d) (et : Pure C 0 (act P a) t) (pq : Pure C j p q)
    (ae : along a (act P a))
    (dk : Dead C (act P a) (act Q d)) (dj : Dead C (act P p) (act Q q))
    (nq : ¬ ∀ z, act Q z = 0) : ¬ along a p := by
  intro ap
  have ep : act P p ≠ 0 := ((ap.rev pq.left).map P).nonzero et.left
  have pd := (ap.map P).rev ep
  have kd (c : K) : score (C c) a (act Q d) = 0 :=
    ae.rev et.left _ (score_linear _ _) (dk c)
  have kq (c : K) : score (C c) a (act Q q) = 0 :=
    (pd.trans (ae.rev et.left)) _ (score_linear _ _) (dj c)
  have clean (z : V) (fz : score (C 0) a z = 0) (gz : score (C j) a z = 0) : z = 0 := by
    by_contra nz
    have qz : along z q := common (scoreR (C 0) a) nz fz
      (ap.rev pq.left _ (score_linear _ _) (pq.off ne.symm)) ad.live
    exact pq.live (ap _ (score_linear _ _) (qz _ (scoreR _ _) gz))
  have dq := commonAct Q ad.right (clean _ (kd 0) (kd j)) (clean _ (kq 0) (kq j)) nq
  exact pq.live (ap _ (score_linear _ _) (dq _ (scoreR _ _) (ad.off ne)))

def Step (P T : M) := ∃ u v : V, ∀ i j, T i j = P i j + u i*v j

theorem move (P T : M) (x : V) (jump : Step P T)
    (pa : act P x = a) (ae : along a (act P a)) (ne : act P a ≠ 0)
    (ap : ¬ along a (act T x)) : act T a ≠ 0 := by
  obtain ⟨u,v,e⟩ := jump
  let k := fun z : V => ∑ j, v j*z j
  have eq (z : V) : act T z = (1:ℤ) • act P z + k z • u := by
    funext i
    simp only [act,e,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,k]
    rw [mul_comm (∑ j, v j*z j)]
  intro ha
  have kn : k a ≠ 0 := by
    intro hz
    rw [eq,hz,zero_smul,add_zero,one_smul] at ha
    exact ne ha
  apply ap
  intro f hf fa
  have t := congrArg f (eq a)
  have fz : f 0 = 0 := by simpa using hf 0 0 a a
  rw [ha,fz,hf,ae _ hf fa,mul_zero,zero_add] at t
  have fu := (mul_eq_zero.mp t.symm).resolve_left kn
  rw [eq,pa,hf,fa,fu,mul_zero,mul_zero,zero_add]

/- If a rank-one change kills a nonzero image in a given direction,
   then the update column has that direction. Membership in this line
   is therefore unchanged on every input. -/
private lemma liveTransfer {P T : M} (h : Step P T) (d z : V)
    (dir : along d (act P z)) (nz : act P z ≠ 0) (kill : act T z = 0) (x : V) :
    along d (act P x) ↔ along d (act T x) := by
  obtain ⟨u,v,e⟩ := h
  let k := fun t : V => ∑ j, v j*t j
  have eq (t : V) : act T t = (1:ℤ) • act P t + k t • u := by
    funext i
    simp only [act,e,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,k]
    rw [mul_comm (∑ j, v j*t j)]
  have kn : k z ≠ 0 := by
    intro hz
    rw [eq,hz,zero_smul,add_zero,one_smul] at kill
    exact nz kill
  have same (f : V → ℤ) (hf : linear f) (fd : f d = 0) : f (act T x) = f (act P x) := by
    have t := congrArg f (eq z)
    have fz : f 0 = 0 := by simpa using hf 0 0 d d
    rw [kill,fz,hf,dir _ hf fd,mul_zero,zero_add] at t
    have fu := (mul_eq_zero.mp t.symm).resolve_left kn
    rw [eq,hf,fu,mul_zero,add_zero,one_mul]
  constructor
  · intro l f hf fd
    exact (same f hf fd).trans (l f hf fd)
  · intro l f hf fd
    exact (same f hf fd).symm.trans (l f hf fd)

private lemma liveReverse {P T : M} (h : Step P T) : Step T P := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨fun i => -u i,v,fun i j => ?_⟩
  change P i j = T i j + (-u i) * v j
  rw [e]
  ring

/- The exceptional branch Q y = 0 can be settled by two-letter
   tests as well. If Q d is nonzero, both other scores vanish on
   the whole left slice through a. An off-colour score forces the
   repeated right state into the singleton line. A rank-one update
   then forces the image of Q into this same line. -/
theorem imageInSingleton {i j : K} (oi : (0 : K) ≠ i) (oj : (0 : K) ≠ j)
    (ij : i ≠ j) (Q W : M) (x y : V)
    (ad : Pure C 0 a d) (pq : Pure C i p (act W y)) (rs : Pure C j r s)
    (tw : Pure C i t (act W (act W y))) (ch : Step Q W)
    (first : score (C j) x y ≠ 0) (ny : y ≠ 0)
    (qy : act Q y = 0) (qd : act Q d ≠ 0) (dd : Dead C a (act Q d)) :
    along (act W y) (act Q d) ∧ score (C j) r (act W y) = 0 := by
  have slice (k : K) (ok : (0 : K) ≠ k) (v : V) : score (C k) a v = 0 :=
    span_two _ _ _ _ (scoreR (C 0) a) (scoreR (C k) a) ad.live (dd 0)
      qd (ad.off ok) (dd k) v
  have off {u v : V} (h : Pure C i u v) (z : V) : score (C j) z v = 0 :=
    span_two _ _ _ _ (score_linear (C i) v) (score_linear (C j) v) h.live
      (slice i oi v) ad.left (h.off ij) (slice j oj v) z
  have inv := common (scoreR (C j) r) pq.right (off pq r) (off tw r) rs.live
  have keep := (liveTransfer (liveReverse ch) (act W y) y
    (fun _ _ hz => hz) pq.right qy (act W y)).mp inv
  have sep : ¬ along y (act W y) :=
    fun h => first (h.rev pq.right _ (scoreR (C j) x) (off pq x))
  refine ⟨?_,off pq r⟩
  intro f hf f0
  have zero : f 0 = 0 := by simpa using hf 0 0 y y
  exact span ny sep _ (linAct Q f hf) (by rw [qy,zero]) (keep f hf f0) d

theorem noGap (Q W J : M) (x y : V) (ad : Pure C 0 a d)
    (pq : Pure C 1 p (act W y)) (rs : Pure C 2 r (act J y))
    (ww : Pure C 1 e (act W (act W y))) (jj : Pure C 2 t (act J (act J y)))
    (cw : Step Q W) (cj : Step Q J)
    (h1 : score (C 1) x y ≠ 0) (h2 : score (C 2) x y ≠ 0)
    (dd : Dead C a (act Q d)) (qy : act Q y = 0) : act Q d = 0 := by
  by_contra qd
  have ny : y ≠ 0 := by
    intro hy
    exact h1 (by simp [hy,score])
  obtain ⟨left,off⟩ := imageInSingleton (by decide) (by decide) (by decide)
    Q W x y ad pq rs ww cw h2 ny qy qd dd
  have right := (imageInSingleton (by decide) (by decide) (by decide)
    Q J x y ad rs pq jj cj h1 ny qy qd dd).1
  exact rs.live ((left.trans (right.rev qd)) _ (scoreR (C 2) r) off)

theorem vanishAfter (Q T W : M) (y : V)
    (ad : Pure C 0 a d) (di : Dead C a (act Q y))
    (nq : ¬ ∀ z, act Q z = 0)
    (one : Dead C (act T a) (act W d))
    (two : Dead C (act T a) (act W (act Q y)))
    (gap : act Q y = 0 → act Q d = 0) : Dead C (act T a) (act W y) := by
  intro c
  by_cases qy : act Q y = 0
  · exact commonAct Q ad.right (gap qy) qy nq _ (actR (C c) (act T a) W) (one c)
  · exact span_two _ _ _ _ (scoreR (C 0) a) (actR (C c) (act T a) W)
      ad.live (di 0) qy (one c) (two c) y

theorem disjointFibres {u v : V} (ad : Pure C 0 a d) (pq : Pure C 1 p q) (rs : Pure C 2 r s)
    (nu : u ≠ 0) (nv : v ≠ 0) (du : Dead C u q) (dv : Dead C v s) : False := by
  have aq := span_two p u _ _ (score_linear (C 1) q) (score_linear (C 0) q)
    pq.live (du 1) nu (pq.off (by decide)) (du 0) a
  have as' := span_two r v _ _ (score_linear (C 2) s) (score_linear (C 0) s)
    rs.live (dv 2) nv (rs.off (by decide)) (dv 0) a
  have ps := span_two r v _ _ (score_linear (C 2) s) (score_linear (C 1) s)
    rs.live (dv 2) nv (rs.off (by decide)) (dv 1) p
  exact ad.live (span_two q s _ _ (scoreR (C 1) p) (scoreR (C 0) a)
    pq.live ps rs.right aq as' d)

theorem sufficient (P Q R T W Z J : M) (x y : V)
    (ad : Pure C 0 a d) (et : Pure C 0 (act P a) (act R d))
    (pq : Pure C 1 (act T x) (act W y)) (rs : Pure C 2 (act Z x) (act J y))
    (di : Dead C a (act Q y)) (dk : Dead C (act P a) (act Q d))
    (nq : ¬ ∀ z, act Q z = 0) (rd : act R y = d) (pa : act P x = a)
    (start : score (C 1) x y ≠ 0) (jp : Step P T) (jr : Step P Z)
    (pd : Dead C (act P (act T x)) (act Q (act W y)))
    (rd' : Dead C (act P (act Z x)) (act Q (act J y)))
    (one : Dead C (act T a) (act W d))
    (two : Dead C (act T a) (act W (act Q y)))
    (ww : Pure C 1 (act T (act T x)) (act W (act W y)))
    (four : Dead C (act Z a) (act J d))
    (five : Dead C (act Z a) (act J (act Q y)))
    (jj : Pure C 2 (act Z (act Z x)) (act J (act J y)))
    (cw : Step Q W) (cj : Step Q J) (start2 : score (C 2) x y ≠ 0) : False := by
  have ae := direction P Q R x y ad et pq rs di dk nq rd start
  have ap := apart P Q (by decide : (0 : K) ≠ 1) ad et pq ae dk pd nq
  have ar := apart P Q (by decide : (0 : K) ≠ 2) ad et rs ae dk rd' nq
  have dd : Dead C a (act Q d) :=
    fun c => ae.rev et.left _ (score_linear _ _) (dk c)
  have gap := noGap Q W J x y ad pq rs ww jj cw cj start start2 dd
  exact disjointFibres ad pq rs
    (move P T x jp pa ae et.left ap) (move P Z x jr pa ae et.left ar)
    (vanishAfter Q T W y ad di nq one two gap)
    (vanishAfter Q Z J y ad di nq four five gap)

def run (A : Reader) (x : V) (w : List L) :=
  w.foldl (fun t l => act (A l) t) x

def good (A B : Reader) (x y : V) (C : Family) :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : K,
    (score (C c) (run A x w) (run B y w) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

theorem nonzeroBlank (A B : Reader) (x y : V)
    (ok : good A B x y C) (jump : Step (B D) (B U)) :
    ¬ ∀ z, act (B D) z = 0 := by
  obtain ⟨u,v,sw⟩ := jump
  intro zero
  let z (c : K) := run A x [F c,U]
  let w (c : K) := act (B (F c)) y
  let k (c : K) := ∑ i, v i * w c i
  have prod (i j : K) : score (C j) (z i) u * k i ≠ 0 ↔ i = j := by
    have e := ok [F i,U] (by simp [F,U]) (by simp) j
    change (score (C j) (z i) (act (B U) (w i)) ≠ 0 ↔ _) at e
    rw [rank_change _ _ u v sw,zero] at e
    simpa [k,score,F,U] using e
  have clean (i : K) : Pure C i (z i) u := by
    intro j
    have nz := (mul_ne_zero_iff.mp ((prod i i).mpr rfl)).2
    exact ⟨fun h => (prod i j).mp (mul_ne_zero h nz),fun e =>
      (mul_ne_zero_iff.mp ((prod i j).mpr e)).1⟩
  have z0 := clean 0
  have z1 := clean 1
  have z2 := clean 2
  exact z2.live (span_two _ _ _ _ (score_linear (C 0) u) (score_linear (C 2) u)
    z0.live (z1.off (by decide)) z1.left (z0.off (by decide)) (z1.off (by decide)) (z 2))

theorem impossible (A B : Reader) (x y : V)
    (ok : good A B x y C) (id0 : A (F 0) = A D)
    (j1 : Step (A D) (A (F 1))) (j2 : Step (A D) (A (F 2)))
    (sw : Step (B D) (B U))
    (k1 : Step (B D) (B (F 1))) (k2 : Step (B D) (B (F 2))) : False := by
  have pure (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (i : K)
      (hit : ∀ c : K, (∀ l ∈ w, l.2 = true ∨ l.1 = some c) ↔ i = c) :
      Pure C i (run A x w) (run B y w) := fun c => (ok w hw hl c).trans (hit c)
  have dead (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (miss : ∀ c : K, ¬ ∀ l ∈ w, l.2 = true ∨ l.1 = some c) :
      Dead C (run A x w) (run B y w) := by
    intro c
    by_contra hn
    exact miss c ((ok w hw hl c).mp hn)
  have start : score (C 1) x y ≠ 0 := (ok [] (by decide) (by decide) 1).mpr (by simp)
  refine sufficient (C := C) (A D) (B D) (B (F 0)) (A (F 1)) (B (F 1))
    (A (F 2)) (B (F 2)) x y (a := act (A D) x) (d := act (B (F 0)) y)
    ?_ ?_ ?_ ?_ ?_ ?_ (nonzeroBlank A B x y ok sw) rfl rfl start j1 j2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k1 k2 ((ok [] (by decide) (by decide) 2).mpr (by simp))
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      pure [F 0] (by decide) (by decide) 0 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      pure [F 0,F 0] (by decide) (by decide) 0 (by simp [F])
  · exact pure [F 1] (by decide) (by decide) 1 (by simp [F])
  · exact pure [F 2] (by decide) (by decide) 2 (by simp [F])
  · exact dead [D] (by decide) (by decide) (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      dead [F 0,D] (by decide) (by decide) (by simp [D])
  · exact dead [F 1,D] (by decide) (by decide) (by simp [D])
  · exact dead [F 2,D] (by decide) (by decide) (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      dead [F 0,F 1] (by decide) (by decide) (by simp [F])
  · exact dead [D,F 1] (by decide) (by decide) (by simp [D])
  · exact pure [F 1,F 1] (by decide) (by decide) 1 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      dead [F 0,F 2] (by decide) (by decide) (by simp [F])
  · exact dead [D,F 2] (by decide) (by decide) (by simp [D])
  · exact pure [F 2,F 2] (by decide) (by decide) 2 (by simp [F])

def trans (q : M) : M := fun i j => q j i

theorem flip (A B : Reader) (x y : V) (ok : good A B x y C) :
    good B A y x (fun c => trans (C c)) := by
  intro w hw hl c
  have flipScore (q : M) (l r : V) : score (trans q) r l = score q l r := by
    unfold score trans
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [flipScore]
  exact ok w hw hl c

def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private theorem eq_blank {A : L → M} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1

private theorem eq_single {A : L → M} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 1) : Step (A D) (A (F c)) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  refine ⟨a 0,b 0,fun i j => ?_⟩
  simpa [h,F,D,Fin.sum_univ_two] using (hb i j).1

/- Two colours agree with the ordinary blank on opposite sides. -/
theorem changeL (R T : M) (u v : V)
    (e : ∀ i j, T i j = R i j + u i*v j)
    (C : M) (x y : V) :
    score C (act T x) y = score C (act R x) y + score C u y * (∑ j, v j*x j) := by
  have update (i : Fin 2) : act T x i = act R x i + u i * (∑ j, v j*x j) := by
    simp only [act,e,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [score,update,mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem obstruction (f g h P T W : M) (x a b c d q t u v : V)
    (upd : ∀ i j, T i j = P i j + u i*v j)
    (pa : act P x = a)
    (f0 : score f a d ≠ 0) (fD : score f a b = 0) (f1 : score f c b = 0)
    (g1 : score g c b ≠ 0) (gD : score g a b = 0)
    (h2 : score h (act T x) q ≠ 0)
    (h0 : score h a d = 0) (hD : score h a b = 0) (h1 : score h c b = 0)
    (f00 : score f (act P a) t ≠ 0) (h00 : score h (act P a) t = 0)
    (f02 : score f (act T a) (act W d) = 0)
    (fD2 : score f (act T a) (act W b) = 0)
    (h02 : score h (act T a) (act W d) = 0)
    (hD2 : score h (act T a) (act W b) = 0)
    (y : V) (wq : act W y = q) : False := by
  have na : a ≠ 0 := by intro e; apply f0; rw [e]; simp [score]
  have nb : b ≠ 0 := by intro e; apply g1; rw [e]; simp [score]
  have fb := span_two c a _ _ (score_linear g b) (score_linear f b) g1 gD na f1 fD
  have hb := span_two c a _ _ (score_linear g b) (score_linear h b) g1 gD na h1 hD
  have ha := span_two d b _ _ (scoreR f a) (scoreR h a) f0 fD nb h0 hD q
  have hs := span_two t b _ _ (scoreR f (act P a)) (scoreR h (act P a))
    f00 (fb _) nb h00 (hb _) q
  have hz := span_two d b _ _ (scoreR f a) (actR h (act T a) W) f0 fD nb h02 hD2 y
  have fz := span_two d b _ _ (scoreR f a) (actR f (act T a) W) f0 fD nb f02 fD2 y
  change score h (act T a) (act W y) = 0 at hz
  change score f (act T a) (act W y) = 0 at fz
  rw [wq] at hz fz
  change score h a q = 0 at ha
  change score h (act P a) q = 0 at hs
  have h2orig := h2
  rw [changeL P T u v upd, pa, ha, zero_add] at h2
  rw [changeL P T u v upd, hs, zero_add] at hz
  have va := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero_iff.mp h2).1
  rw [changeL P T u v upd, va, mul_zero, add_zero] at fz
  have ft : score f (act P a) q ≠ 0 := by
    intro e
    have ne : score h (act T x) b = 0 := hb _
    have w := span_two q b _ _ (scoreR h (act T x)) (scoreR f (act P a))
      h2orig ne nb e (fb _) t
    exact f00 w
  exact ft fz

theorem opposite (A B : L → M) (x y : V) (C : K → M)
    (hA : A (F 2) = A D) (hB : B (F 0) = B D)
    (upd : ∃ u v : V, ∀ i j, A (F 1) i j = A D i j + u i * v j)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : K,
      (score (C c) (run A x w) (run B y w) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) : False := by
  obtain ⟨u,v,e⟩ := upd
  have yes (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (c : K) (hit : ∀ l ∈ w, l.2 = true ∨ l.1 = some c) :
      score (C c) (run A x w) (run B y w) ≠ 0 := (ok w hw hl c).mpr hit
  have no (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (c : K) (miss : ¬ ∀ l ∈ w, l.2 = true ∨ l.1 = some c) :
      score (C c) (run A x w) (run B y w) = 0 := by
    by_contra hn
    exact miss ((ok w hw hl c).mp hn)
  refine obstruction (C 2) (C 0) (C 1) (A D) (A (F 1)) (B (F 1)) x
    (act (A D) x) (act (B D) y) (act (A (F 0)) x) (act (B (F 2)) y)
    (act (B (F 1)) y) (act (B (F 2)) (act (B (F 2)) y)) u v e rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y rfl
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      yes [F 2] (by decide) (by decide) 2 (by simp [F])
  · exact no [D] (by decide) (by decide) 2 (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hB] using
      no [F 0] (by decide) (by decide) 2 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hB] using
      yes [F 0] (by decide) (by decide) 0 (by simp [F])
  · exact no [D] (by decide) (by decide) 0 (by simp [D])
  · exact yes [F 1] (by decide) (by decide) 1 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2] (by decide) (by decide) 1 (by simp [F])
  · exact no [D] (by decide) (by decide) 1 (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hB] using
      no [F 0] (by decide) (by decide) 1 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      yes [F 2,F 2] (by decide) (by decide) 2 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2,F 2] (by decide) (by decide) 1 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2,F 1] (by decide) (by decide) 2 (by simp [F])
  · exact no [D,F 1] (by decide) (by decide) 2 (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2,F 1] (by decide) (by decide) 1 (by simp [F])
  · exact no [D,F 1] (by decide) (by decide) 1 (by simp [D])

/- Two colours agree with the ordinary blank on the same side.
   The two pure words provide a basis of the other state plane. -/
namespace Plane

private def dot (v z : V) := ∑ i, v i * z i

private lemma jump (A : L → M) (l : Option K) (v u : V)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (z : V) :
    run A z [(l,true)] = run A z [(l,false)] + (fun i => dot v z * u i) := by
  funext i
  simp only [run,List.foldl_cons,List.foldl_nil,act,h,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,dot,Pi.add_apply]
  rw [mul_comm (∑ j, v j*z j)]

private def form (q : M) (x y : V) := ∑ i, ∑ j, q i j * x i * y j
private def row (q : M) (y : V) : V := fun i => ∑ j, q i j * y j

private theorem factor (q : M) (x y : V) :
    form q x y = dot (row q y) x := by
  simp only [form, dot, row, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem injective (l r x y : V) (lx : dot l x ≠ 0) (rx : dot r x = 0)
    (ry : dot r y ≠ 0) (z : V) (lz : dot l z = 0)
    (rz : dot r z = 0) : z = 0 := by
  simp only [dot,Fin.sum_univ_two] at *
  have det : l 0*r 1 - l 1*r 0 ≠ 0 := by
    intro e
    apply mul_ne_zero lx ry
    linear_combination (x 0*y 1-x 1*y 0)*e + (l 0*y 0+l 1*y 1)*rx
  funext k
  change z k = 0
  apply (mul_eq_zero.mp (show (l 0*r 1 - l 1*r 0) * z k = 0 from ?_)).resolve_left det
  fin_cases k
  · change (l 0*r 1 - l 1*r 0) * z 0 = 0
    linear_combination r 1*lz - l 1*rz
  · change (l 0*r 1 - l 1*r 0) * z 1 = 0
    linear_combination l 0*rz - r 0*lz

private def test (A B : L → M) (x y : V) (q : K → M) : Prop :=
  ∀ w : List L, w.length = 2 → (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : K,
    (form (q c) (run A x w) (run B y w) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

theorem separate (A B : L → M) (x y : V) (q : K → M)
    (ok : test A B x y q) (i j : K) (ne : i ≠ j)
    (bi : B (F i) = B D) (bj : B (F j) = B D)
    (u v : V) (hu : ∀ a b, A U a b = A D a b + u a * v b) : False := by
  let base := run B y [D,D]
  let flag := run B y [D,U]
  let l := row (q i) base
  let r := row (q j) base
  have two (c : K) (bc : B (F c) = B D) (k : K) :
      dot (row (q k) base) (run A x [F c,F c]) ≠ 0 ↔ c = k := by
    have e : base = run B y [F c,F c] := by simp only [base,run,List.foldl_cons,List.foldl_nil,bc]
    rw [← factor, e, ok _ rfl (by simp [F])]
    simp [F]
  have first : dot l (run A x [F i,F i]) ≠ 0 := (two i bi i).mpr rfl
  have other : dot r (run A x [F i,F i]) = 0 := by
    by_contra ht
    exact ne ((two i bi j).mp ht)
  have last : dot r (run A x [F j,F j]) ≠ 0 := (two j bj j).mpr rfl
  have erased (c : K) (bc : B (F c) = B D) : run A x [F c,D] = 0 := by
    have off (k : K) : dot (row (q k) base) (run A x [F c,D]) = 0 := by
      have e : base = run B y [F c,D] := by simp only [base,run,List.foldl_cons,List.foldl_nil,bc]
      rw [← factor, e]
      by_contra hn
      have f := (ok _ rfl (by simp [F,D]) k).mp hn D (by simp)
      simp at f
    exact injective l r _ _ first other last _ (off i) (off j)
  have hit (c : K) (bc : B (F c) = B D) (k : K) :
      dot v (run A x [F c]) * dot (row (q k) flag) u ≠ 0 ↔ c = k := by
    have e : flag = run B y [F c,U] := by simp only [flag,run,List.foldl_cons,List.foldl_nil,bc]
    have a : run A x [F c,U] = (fun t => dot v (run A x [F c]) * u t) := by
      have g := jump A none v u hu (run A x [F c])
      change run A x [F c,U] = run A x [F c,D] + _ at g
      rw [g, erased c bc, zero_add]
    have id : dot (row (q k) flag) (run A x [F c,U]) =
        dot v (run A x [F c]) * dot (row (q k) flag) u := by
      rw [a]
      simp only [dot,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [← id, ← factor, e, ok _ rfl (by simp [F,U])]
    simp [F,U]
  have si := (mul_ne_zero_iff.mp ((hit i bi i).mpr rfl)).1
  have sj := (mul_ne_zero_iff.mp ((hit j bj j).mpr rfl)).2
  exact ne ((hit i bi j).mp (mul_ne_zero si sj))

end Plane

end

/- The rank and order tables below are those of the width-two
   forward/forward bilinear reader problem. The three colours use
   units, tens and hundreds digits respectively. -/

def table (z : ℕ) (l : List ℕ) (c : K) : ℕ := l.getD ((z / 10^c.val) % 10) 0
def leftRank (z : ℕ) := table z [2,2,2,1,1,1,1,0,0,0]
def rightRank (z : ℕ) := table z [0,0,0,1,1,1,1,2,2,2]
def leftOrder (z : ℕ) := table z [2,1,0,1,1,0,0,0,0,0]
def rightOrder (z : ℕ) := table z [0,0,0,1,0,1,0,2,1,0]

def covered (z : ℕ) : Prop :=
  (rightRank z 0 = 0 ∧ rightRank z 1 = 0) ∨
  (leftRank z 1 = 0 ∧ leftRank z 2 = 0) ∨
  (leftRank z 2 = 0 ∧ rightRank z 0 = 0 ∧ leftRank z 1 = 1) ∨
  (rightRank z 0 = 0 ∧ rightRank z 1 = 1 ∧ rightRank z 2 = 1 ∧
    leftRank z 1 = 1 ∧ leftRank z 2 = 1)

instance (z : ℕ) : Decidable (covered z) := by
  unfold covered
  infer_instance

def shortFit (z : ℕ) : Prop :=
  ∃ (A B : Reader) (x y : V) (C : Family),
    fit A (leftRank z) (leftOrder z) ∧ fit B (rightRank z) (rightOrder z) ∧
    good A B x y C

theorem excluded {z : ℕ} (h : covered z) : ¬ shortFit z := by
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  have two {L R : Reader} {p q : V} {s : Family} (hx : good L R p q s) :
      Plane.test L R p q s := fun w len hw c => hx w hw (by omega) c
  rcases h with ⟨r0,r1⟩ | ⟨l1,l2⟩ | ⟨l2,r0,l1⟩ | ⟨r0,r1,r2,l1,l2⟩
  · obtain ⟨u,v,sw,_⟩ := hA
    exact Plane.separate A B x y C (two ok) 0 1 (by decide)
      (eq_blank hB 0 r0) (eq_blank hB 1 r1) u v sw
  · obtain ⟨u,v,sw,_⟩ := hB
    exact Plane.separate B A y x _ (two (flip A B x y ok)) 1 2 (by decide)
      (eq_blank hA 1 l1) (eq_blank hA 2 l2) u v sw
  · exact opposite A B x y C (eq_blank hA 2 l2) (eq_blank hB 0 r0)
      (eq_single hA 1 l1) (fun w hw n c => ok w hw (by omega) c)
  · have alsoA := hA
    obtain ⟨u,v,sw,_⟩ := alsoA
    exact impossible B A y x (flip A B x y ok)
      (eq_blank hB 0 r0) (eq_single hB 1 r1) (eq_single hB 2 r2) ⟨u,v,sw⟩
      (eq_single hA 1 l1) (eq_single hA 2 l2)

def layouts : List ℕ :=
  [622,842,500,722,320,632,862,520,732,330,641,920,530,742,333,
   644,932,540,760,411,652,0,543,771,422,661,111,551,811,432,
   664,211,610,822,441,710,222,621,841,444,721,311,631,861,511,
   731,322,640,882,522,741,332,643,922,532,752,410,651,962,542,
   762,421,660,110,550,810,431,663,210,600,821,440,700,221,620,
   832,443,720,310,630,852,510,730,321,633,872,521,740,331,642,
   921,531,751,400,650,942,541,761,420,654,100,544,772,430,662,
   200,552,820,433,666,220,611,831,442,711,300]

def removed := layouts.filter (fun z => decide (covered z))
def rest := layouts.filter (fun z => !decide (covered z))
def remaining : List ℕ := [333,644,543,664,444,643,663,443,633,654,544,433,666]

theorem counts : layouts.Nodup ∧ layouts.length = 116 ∧ removed.length = 103 ∧
    rest = remaining ∧ remaining.length = 13 := by decide +kernel

theorem ruled_out {z : ℕ} (hz : z ∈ removed) : ¬ shortFit z :=
  excluded (of_decide_eq_true (List.mem_filter.mp hz).2)

theorem only_thirteen {z : ℕ} (hz : z ∈ layouts) (h : shortFit z) : z ∈ remaining := by
  rw [← counts.2.2.2.1]
  have no : ¬ covered z := fun yes => excluded yes h
  exact List.mem_filter.mpr ⟨hz, by simp [no]⟩

structure Model where
  x : V
  y : V
  A : K → M
  B : K → M
  P : M
  Q : M
  U : M
  W : M
  C : Family
  sa : ∀ i, Step P (A i)
  sb : ∀ i, Step Q (B i)
  su : Step P U
  sw : Step Q W
  start : ∀ k, score (C k) x y ≠ 0
  single : ∀ i, Pure C i (act (A i) x) (act (B i) y)
  pair : ∀ i, Pure C i (act (A i) (act (A i) x)) (act (B i) (act (B i) y))
  kill : ∀ i j, i ≠ j → Dead C (act (A j) (act (A i) x)) (act (B j) (act (B i) y))
  del : ∀ i, Pure C i (act U (act (A i) x)) (act W (act (B i) y))
  blank : Dead C (act P x) (act Q y)
  before : ∀ i, Dead C (act (A i) (act P x)) (act (B i) (act Q y))
  after : ∀ i, Dead C (act P (act (A i) x)) (act Q (act (B i) y))
  nzP : ¬ ∀ z, act P z = 0
  nzQ : ¬ ∀ z, act Q z = 0

abbrev Model.a (m : Model) (i : K) := act (m.A i) m.x
abbrev Model.b (m : Model) (i : K) := act (m.B i) m.y
abbrev Model.d (m : Model) := act m.P m.x
abbrev Model.e (m : Model) := act m.Q m.y

structure Kernel (m : Model) (d e : V) : Prop where
  nd : d ≠ 0
  ne : e ≠ 0
  dead : Dead m.C d e
  line : ∀ {p q : V}, Dead m.C p q → p ≠ 0 → q ≠ 0 → along d p ∧ along e q
  left : ∀ (i : K) {p q : V}, Pure m.C i p q → along d (m.a i) → along d p
  right : ∀ (i : K) {p q : V}, Pure m.C i p q → along e (m.b i) → along e q
  both : ∀ (i : K) {p q : V}, Pure m.C i p q → ¬ along d (m.a i) → ¬ along e (m.b i) →
    along (m.a i) p ∧ along (m.b i) q

/- The three pure tests isolate the coefficients of the three colour
   matrices. If J survives on (x,y), the two remaining tests then
   isolate J and H. This would give five independent rows in ℤ⁴. -/
theorem transfer {C : Family} {p q : K → V}
    (hp : ∀ i, Pure C i (p i) (q i)) (H J : M)
    (hz : ∀ i, score H (p i) (q i) = 0)
    (hj : ∀ i, score J (p i) (q i) = 0)
    (u v : V) (nz : score H u v ≠ 0)
    (x y : V) (hx : score H x y = 0) : score J x y = 0 := by
  by_contra ny
  let A : Option (Option K) → M
    | none => H
    | some none => J
    | some (some i) => C i
  let B : Option (Option K) → (Fin 2 × Fin 2 → ℤ) :=
    fun t ij => A t ij.1 ij.2
  let ev (r s : V) : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun z => ∑ i, ∑ j, z (i,j) * r i * s j
      map_add' := by
        intro z w
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a z
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
          Finset.mul_sum] }
  have li : LinearIndependent ℤ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have rel (r s : V) :
        g none * score H r s + (g (some none) * score J r s +
          ∑ i : K, g (some (some i)) * score (C i) r s) = 0 := by
      have e := congrArg (ev r s) hg
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at e
      simp only [Fintype.sum_option] at e
      exact e
    have gc (i : K) : g (some (some i)) = 0 := by
      have eqi := rel (p i) (q i)
      have single : (∑ j : K, g (some (some j)) * score (C j) (p i) (q i)) =
          g (some (some i)) * score (C i) (p i) (q i) := by
        apply Finset.sum_eq_single i
        · intro j _ ne
          rw [(hp i).off ne.symm, mul_zero]
        · simp
      simp only [hz i, hj i, single, mul_zero, zero_add] at eqi
      exact (mul_eq_zero.mp eqi).resolve_right (hp i).live
    have gj : g (some none) = 0 := by
      have e := rel x y
      simp only [hx, gc, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right ny
    have gh : g none = 0 := by
      have e := rel u v
      simp only [gj, gc, zero_mul, Finset.sum_const_zero, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right nz
    intro t
    cases t with
    | none => exact gh
    | some t =>
      cases t with
      | none => exact gj
      | some i => exact gc i
  have n := li.fintype_card_le_finrank
  simp only [K, Module.finrank_pi, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin] at n
  exact (by decide : ¬ (5 : ℕ) ≤ 4) n

def removeTest (m : Model) (N : M) (i : K) : M :=
  fun a b => score (m.C i) (m.a i) (m.b i) * N a b - score N (m.a i) (m.b i) * m.C i a b

theorem removeEval (m : Model) (N : M) (i : K) (x y : V) :
    score (removeTest m N i) x y =
      score (m.C i) (m.a i) (m.b i) * score N x y -
      score N (m.a i) (m.b i) * score (m.C i) x y := by
  simp only [removeTest, score,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

def supports (m : Model) (N : M) (x y : V) :=
  ∀ i, score (m.C i) x y = 0 ∨ score N (m.a i) (m.b i) = 0

theorem normalizeTests (m : Model) (N : M) (s : Finset K) :
    ∃ H : M, (∀ i ∈ s, score H (m.a i) (m.b i) = 0) ∧
      ∀ x y, supports m N x y → (score H x y = 0 ↔ score N x y = 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨N, by simp, fun _ _ _ => Iff.rfl⟩
  | @insert i s hi ih =>
    obtain ⟨H,hz,lift⟩ := ih
    refine ⟨removeTest m H i,?_,?_⟩
    · intro j hj
      rw [removeEval]
      rcases Finset.mem_insert.mp hj with rfl | hs
      · ring
      · have ji : j ≠ i := fun e => hi (e ▸ hs)
        rw [hz j hs, (m.single j).off ji,mul_zero,mul_zero,sub_zero]
    · intro x y h
      rw [removeEval]
      have r : score H (m.a i) (m.b i) * score (m.C i) x y = 0 := by
        rcases h i with zero | atI
        · exact mul_eq_zero_of_right _ zero
        apply mul_eq_zero_of_left
        apply (lift _ _ ?_).mpr atI
        intro j
        by_cases e : i = j
        · exact Or.inr (e ▸ atI)
        · exact Or.inl ((m.single i).off e)
      rw [r, sub_zero, mul_eq_zero, or_iff_right (m.single i).live]
      exact lift x y h

theorem normalizeAll (m : Model) (N : M) :
    ∃ H : M, (∀ i, score H (m.a i) (m.b i) = 0) ∧
      ∀ x y, supports m N x y → (score H x y = 0 ↔ score N x y = 0) := by
  obtain ⟨H,z,e⟩ := normalizeTests m N Finset.univ
  exact ⟨H,fun i => z i (Finset.mem_univ _),e⟩

def productForm (f g : V → ℤ) : M :=
  fun i j => f (fun k => if i = k then 1 else 0) * g (fun k => if j = k then 1 else 0)

theorem productEval {f g : V → ℤ} (hf : linear f) (hg : linear g) (x y : V) :
    score (productForm f g) x y = f x * g y := by
  let e (i : Fin 2) : V := fun k => if i = k then 1 else 0
  have rep (z : V) : z 0 • e 0 + z 1 • e 1 = z := by
    funext j
    fin_cases j <;> simp [e]
  have fx := hf (x 0) (x 1) (e 0) (e 1)
  have gy := hg (y 0) (y 1) (e 0) (e 1)
  rw [rep] at fx gy
  rw [fx,gy]
  simp only [productForm,score,Fin.sum_univ_two,e]
  ring

theorem coordNonzero {x : V} (nx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra hn
  apply nx
  funext i
  exact Classical.byContradiction fun h => hn ⟨i,h⟩

theorem matchDead (m : Model) {d e : V} (nd : d ≠ 0) (ne : e ≠ 0)
    (dead : Dead m.C d e) {x y : V} (N : M) (s : supports m N x y)
    (van : score N d e = 0) : score N x y = 0 := by
  by_contra ns
  obtain ⟨a,ha⟩ := coordNonzero nd
  obtain ⟨b,hb⟩ := coordNonzero ne
  obtain ⟨H,h0,ht⟩ := normalizeAll m N
  obtain ⟨J,j0,jt⟩ := normalizeAll m (productForm (fun v => v a) (fun w => w b))
  have hz := (ht d e (fun i => Or.inl (dead i))).mpr van
  have hx := (ht x y s).not.mpr ns
  have jz := transfer (p := m.a) (q := m.b) m.single H J h0 j0 x y hx d e hz
  have t := (jt d e (fun i => Or.inl (dead i))).mp jz
  rw [productEval (coordLin a) (coordLin b)] at t
  exact mul_ne_zero ha hb t

theorem failsAlong {p q : V} (n : ¬ along p q) :
    ∃ f, linear f ∧ f p = 0 ∧ f q ≠ 0 := by
  by_contra h
  apply n
  intro f hf hp
  by_contra e
  exact h ⟨f,hf,hp,e⟩

theorem supportPure (m : Model) {i : K} {x y : V} (h : Pure m.C i x y)
    (N : M) (hi : score N (m.a i) (m.b i) = 0) : supports m N x y := by
  intro j
  by_cases e : i = j
  · exact Or.inr (e ▸ hi)
  · exact Or.inl (h.off e)

theorem pureTransfer (m : Model) {d e : V} (nd : d ≠ 0) (ne : e ≠ 0)
    (dead : Dead m.C d e) {x y : V} {i : K} (h : Pure m.C i x y)
    {f g : V → ℤ} (hf : linear f) (hg : linear g)
    (hi : f (m.a i) * g (m.b i) = 0) (hz : f d * g e = 0) : f x * g y = 0 := by
  rw [← productEval hf hg] at hi hz ⊢
  exact matchDead m nd ne dead _ (supportPure m h _ hi) hz

theorem kernel (m : Model) {d e : V} (nd : d ≠ 0) (ne : e ≠ 0) (dead : Dead m.C d e) :
    Kernel m d e := by
  refine ⟨nd,ne,dead,?_,?_,?_,?_⟩
  · intro p q zero np nq
    have aux {f g : V → ℤ} (hf : linear f) (hg : linear g) (kill : f d * g e = 0) :
        f p * g q = 0 := by
      rw [← productEval hf hg] at kill ⊢
      exact matchDead m nd ne dead _ (fun i => Or.inl (zero i)) kill
    obtain ⟨a,ha⟩ := coordNonzero np
    obtain ⟨b,hb⟩ := coordNonzero nq
    constructor
    · intro f hf h
      exact (mul_eq_zero.mp (aux hf (coordLin b) (by rw [h,zero_mul]))).resolve_right hb
    · intro g hg h
      exact (mul_eq_zero.mp (aux (coordLin a) hg (by rw [h,mul_zero]))).resolve_left ha
  · intro i p q h ad f hf fd
    obtain ⟨k,hk⟩ := coordNonzero h.right
    have fa := ad _ hf fd
    exact (mul_eq_zero.mp (pureTransfer m nd ne dead h hf (coordLin k)
      (by rw [fa,zero_mul]) (by rw [fd,zero_mul]))).resolve_right hk
  · intro i p q h be g hg ge
    obtain ⟨k,hk⟩ := coordNonzero h.left
    have gb := be _ hg ge
    exact (mul_eq_zero.mp (pureTransfer m nd ne dead h (coordLin k) hg
      (by rw [gb,mul_zero]) (by rw [ge,mul_zero]))).resolve_left hk
  · intro i p q h da eb
    have left (nq : ¬ along e q) : along (m.a i) p := by
      obtain ⟨g,hg,ge,gq⟩ := failsAlong nq
      intro f hf fa
      exact (mul_eq_zero.mp (pureTransfer m nd ne dead h hf hg
        (by rw [fa,zero_mul]) (by rw [ge,mul_zero]))).resolve_right gq
    have right (np : ¬ along d p) : along (m.b i) q := by
      obtain ⟨f,hf,fd,fp⟩ := failsAlong np
      intro g hg gb
      exact (mul_eq_zero.mp (pureTransfer m nd ne dead h hf hg
        (by rw [gb,mul_zero]) (by rw [fd,zero_mul]))).resolve_left fp
    have np : ¬ along d p := by
      intro dp
      have nq : ¬ along e q := fun eq =>
        h.live (dp _ (score_linear _ _) (eq _ (scoreR _ _) (dead i)))
      exact da (dp.trans ((left nq).rev h.left))
    have nq : ¬ along e q := fun eq => eb (eq.trans ((right np).rev h.right))
    exact ⟨left nq,right np⟩

/- Exchanging the readers transposes each colour's bilinear form. -/
def swapFamily (C : Family) : Family := fun c i j => C c j i

theorem swapScore (C : Family) (c : K) (l r : V) :
    score (swapFamily C c) r l = score (C c) l r := by
  unfold score swapFamily
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem swapPure {C : Family} {i : K} {l r : V}
    (h : Pure C i l r) : Pure (swapFamily C) i r l := by
  intro c
  rw [swapScore]
  exact h c

theorem swapDead {C : Family} {l r : V}
    (h : Dead C l r) : Dead (swapFamily C) r l := by
  intro c
  rw [swapScore]
  exact h c

def swapModel (m : Model) : Model where
  x := m.y
  y := m.x
  A := m.B
  B := m.A
  P := m.Q
  Q := m.P
  U := m.W
  W := m.U
  C := swapFamily m.C
  sa := m.sb
  sb := m.sa
  su := m.sw
  sw := m.su
  start := fun c => by rw [swapScore]; exact m.start c
  single := fun i => swapPure (m.single i)
  pair := fun i => swapPure (m.pair i)
  kill := fun i j ne => swapDead (m.kill i j ne)
  del := fun i => swapPure (m.del i)
  blank := swapDead m.blank
  before := fun i => swapDead (m.before i)
  after := fun i => swapDead (m.after i)
  nzP := m.nzQ
  nzQ := m.nzP

theorem fromTests (A B : Reader) (x y : V) {C : Family} (ok : good A B x y C)
    (sa : ∀ i, Step (A D) (A (F i))) (sb : ∀ i, Step (B D) (B (F i)))
    (su : Step (A D) (A U)) (sw : Step (B D) (B U)) : Nonempty Model := by
  have flipped : good B A y x (swapFamily C) := by
    intro w hw hl c
    rw [swapScore]
    exact ok w hw hl c
  have one (w : List L) (hw : (w.filter fun l => l.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (i : K)
      (hit : ∀ c : K, (∀ l ∈ w, l.2 = true ∨ l.1 = some c) ↔ i = c) :
      Pure C i (run A x w) (run B y w) := fun c => (ok w hw hl c).trans (hit c)
  have dead (w : List L) (hw : (w.filter fun l => l.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (miss : ∀ c : K, ¬ ∀ l ∈ w, l.2 = true ∨ l.1 = some c) :
      Dead C (run A x w) (run B y w) := by
    intro c
    by_contra hn
    exact miss c ((ok w hw hl c).mp hn)
  have mixed (i j : K) (ne : i ≠ j) :
      Dead C (run A x [F i,F j]) (run B y [F i,F j]) := by
    refine dead [F i,F j] (by simp [F]) (by simp) ?_
    intro c h
    have hi : i = c := by simpa [F] using h (F i) (by simp)
    have hj : j = c := by simpa [F] using h (F j) (by simp)
    exact ne (hi.trans hj.symm)
  exact ⟨{
    x := x
    y := y
    A := fun i => A (F i)
    B := fun i => B (F i)
    P := A D
    Q := B D
    U := A U
    W := B U
    C := C
    sa := sa
    sb := sb
    su := su
    sw := sw
    start := fun c => (ok [] (by decide) (by decide) c).mpr (by simp)
    single := fun i => one [F i] (by simp [F]) (by simp) i (by simp [F])
    pair := fun i => one [F i,F i] (by simp [F]) (by simp) i (by simp [F])
    kill := mixed
    del := fun i => one [F i,U] (by simp [F,U]) (by simp) i (by simp [F,U])
    blank := dead [D] (by decide) (by decide) (by simp [D])
    before := fun i => dead [D,F i] (by simp [D,F]) (by simp) (by simp [D,F])
    after := fun i => dead [F i,D] (by simp [D,F]) (by simp) (by simp [D,F])
    nzP := nonzeroBlank B A y x flipped su
    nzQ := nonzeroBlank A B x y ok sw
  }⟩

/- When the blank kills the starting vector on the left, its image
   has at most one direction. For a repeated colour, any invariant
   direction of its update then remains invariant under the blank. -/

theorem singularCrowding (P Q : K → Prop) (cover : ∀ i, P i ∨ Q i)
    (hp : ∀ i j, i ≠ j → P i → P j → False)
    (hq : ∀ i j, i ≠ j → Q i → Q j → False) : False := by
  rcases cover 0 with p0 | q0
  · exact hq 1 2 (by decide)
      ((cover 1).resolve_left (hp 0 1 (by decide) p0))
      ((cover 2).resolve_left (hp 0 2 (by decide) p0))
  · exact hp 1 2 (by decide)
      ((cover 1).resolve_right (hq 0 1 (by decide) q0))
      ((cover 2).resolve_right (hq 0 2 (by decide) q0))

theorem singularThird (i j : K) : ∃ k : K, i ≠ k ∧ j ≠ k := by
  exact (show ∀ x y : Fin 3, ∃ t : Fin 3, x ≠ t ∧ y ≠ t by decide) i j

theorem singularStart (m : Model) : m.x ≠ 0 := by
  intro hx
  apply m.start 0
  simp [hx, score]

theorem singularImage (m : Model) (hd : m.d = 0) (z w : V) (nz : act m.P z ≠ 0) :
    along (act m.P z) (act m.P w) := by
  intro f hf fz
  have dis : ¬ along m.x z := fun h => nz ((h.map m.P).vanish hd)
  have f0 : f 0 = 0 := by simpa using hf 0 0 m.x m.x
  have fx : f (act m.P m.x) = 0 := by rw [show act m.P m.x = 0 from hd, f0]
  exact span (singularStart m) dis _ (linAct m.P f hf) fx fz w

theorem singularInvariant (m : Model) (hd : m.d = 0) (i : K)
    (h : along (m.a i) (act (m.A i) (m.a i))) :
    along (m.a i) (act m.P (m.a i)) := by
  obtain ⟨u, v, upd⟩ := m.sa i
  let k := fun z : V => ∑ j, v j*z j
  have eq (z : V) : act (m.A i) z = (1:ℤ) • act m.P z + k z • u := by
    funext l
    simp only [act,upd,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,k]
    rw [mul_comm (∑ j, v j*z j)]
  have nz : k m.x ≠ 0 := by
    intro hz
    apply (m.single i).left
    rw [eq, hz, zero_smul, add_zero, one_smul]
    exact hd
  intro f hf fa
  have f0 : f 0 = 0 := by simpa using hf 0 0 m.x m.x
  have fx := congrArg f (eq m.x)
  change f (act (m.A i) m.x) = 0 at fa
  rw [fa, hf, show act m.P m.x = 0 from hd, f0, mul_zero, zero_add] at fx
  have fu := (mul_eq_zero.mp fx.symm).resolve_left nz
  have out := congrArg f (eq (m.a i))
  rw [hf, fu, mul_zero, add_zero, one_mul] at out
  exact out.symm.trans (h f hf fa)

/- Two distinct colours cannot both point along the initial left
   vector, since their right vectors would span the right plane
   and would extinguish the third score on the empty word. -/
theorem singularXX (m : Model) (i j : K) (ij : i ≠ j)
    (xi : along m.x (m.a i)) (xj : along m.x (m.a j)) : False := by
  obtain ⟨k, ik, jk⟩ := singularThird i j
  have ix := xi.rev (m.single i).left
  have jx := xj.rev (m.single j).left
  have hit : score (m.C i) m.x (m.b i) ≠ 0 :=
    fun z => (m.single i).live (xi _ (score_linear (m.C i) (m.b i)) z)
  have miss : score (m.C i) m.x (m.b j) = 0 :=
    jx _ (score_linear (m.C i) (m.b j)) ((m.single j).off ij.symm)
  have ki : score (m.C k) m.x (m.b i) = 0 :=
    ix _ (score_linear (m.C k) (m.b i)) ((m.single i).off ik)
  have kj : score (m.C k) m.x (m.b j) = 0 :=
    jx _ (score_linear (m.C k) (m.b j)) ((m.single j).off jk)
  exact m.start k (span_two _ _ _ _ (scoreR (m.C i) m.x) (scoreR (m.C k) m.x)
    hit miss (m.single j).right ki kj m.y)

theorem singularLL (m : Model) {d e : V} (H : Kernel m d e)
    (i j : K) (ij : i ≠ j) (li : along d (m.a i)) (lj : along d (m.a j)) : False := by
  have hit : score (m.C i) d (m.b i) ≠ 0 :=
    fun z => (m.single i).live (li _ (score_linear (m.C i) (m.b i)) z)
  have miss : score (m.C i) d (m.b j) = 0 :=
    lj.rev (m.single j).left _ (score_linear (m.C i) (m.b j)) ((m.single j).off ij.symm)
  have rj := common (scoreR (m.C i) d) H.ne (H.dead i) miss hit
  have z : score (m.C j) d (m.b j) = 0 := rj _ (scoreR (m.C j) d) (H.dead j)
  exact (m.single j).live (lj _ (score_linear (m.C j) (m.b j)) z)

theorem singularRR (m : Model) {d e : V} (H : Kernel m d e)
    (i j : K) (ij : i ≠ j) (ri : along e (m.b i)) (rj : along e (m.b j)) : False := by
  have hit : score (m.C i) (m.a i) e ≠ 0 :=
    fun z => (m.single i).live (ri _ (scoreR (m.C i) (m.a i)) z)
  have miss : score (m.C i) (m.a j) e = 0 :=
    rj.rev (m.single j).right _ (scoreR (m.C i) (m.a j)) ((m.single j).off ij.symm)
  have lj := common (score_linear (m.C i) e) H.nd (H.dead i) miss hit
  have z : score (m.C j) (m.a j) e = 0 := lj _ (score_linear (m.C j) e) (H.dead j)
  exact (m.single j).live (rj _ (scoreR (m.C j) (m.a j)) z)

theorem singularRX (m : Model) {d e : V} (H : Kernel m d e)
    (i j : K) (ij : i ≠ j) (ri : along e (m.b i)) (xj : along m.x (m.a j)) : False := by
  obtain ⟨k, ik, jk⟩ := singularThird i j
  have ie : score (m.C i) (m.a i) e ≠ 0 :=
    fun z => (m.single i).live (ri _ (scoreR (m.C i) (m.a i)) z)
  have all (c : K) (ic : i ≠ c) : score (m.C c) m.x e = 0 := by
    have off : score (m.C c) (m.a i) e = 0 :=
      ri.rev (m.single i).right _ (scoreR (m.C c) (m.a i)) ((m.single i).off ic)
    exact span_two _ _ _ _ (score_linear (m.C i) e) (score_linear (m.C c) e)
      ie (H.dead i) H.nd off (H.dead c) m.x
  have xjb : score (m.C j) m.x (m.b j) ≠ 0 :=
    fun z => (m.single j).live (xj _ (score_linear (m.C j) (m.b j)) z)
  have xkb : score (m.C k) m.x (m.b j) = 0 :=
    xj.rev (m.single j).left _ (score_linear (m.C k) (m.b j)) ((m.single j).off jk)
  exact m.start k (span_two _ _ _ _ (scoreR (m.C j) m.x) (scoreR (m.C k) m.x)
    xjb (all j ij) H.ne xkb (all k ik) m.y)

/- A nonzero rejected tensor after a final blank supplies its
   left direction. Every colour outside the two kernel directions
   must then have its left vector in the initial line. -/
theorem singularHasLine (m : Model) (hd : m.d = 0) (z e : V)
    (H : Kernel m (act m.P z) e) : False := by
  refine singularCrowding (fun i => along (act m.P z) (m.a i))
    (fun i => along e (m.b i) ∨ along m.x (m.a i)) ?_ (singularLL m H) ?_
  · intro i
    by_cases dl : along (act m.P z) (m.a i)
    · exact Or.inl dl
    apply Or.inr
    by_cases dr : along e (m.b i)
    · exact Or.inl dr
    have ai := singularInvariant m hd i (H.both i (m.pair i) dl dr).1
    have kill : act m.P (m.a i) = 0 := by
      by_contra n
      exact dl ((singularImage m hd z (m.a i) H.nd).trans (ai.rev n))
    exact Or.inr (commonAct m.P (singularStart m) hd kill m.nzP)
  · intro i j ij hi hj
    rcases hi with ri | xi
    · rcases hj with rj | xj
      · exact singularRR m H i j ij ri rj
      · exact singularRX m H i j ij ri xj
    · rcases hj with rj | xj
      · exact singularRX m H j i ij.symm rj xi
      · exact singularXX m i j ij xi xj

/- The nonzero blank tensor fixes two distinguished directions. A
   singleton may use one of those directions, or avoid both. -/
private lemma liveThird (i j : K) : ∃ k : K, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> decide

private lemma liveMiss (S T : K → Prop)
    (us : ∀ i j, i ≠ j → S i → S j → False)
    (ut : ∀ i j, i ≠ j → T i → T j → False) :
    ∃ k, ¬ S k ∧ ¬ T k := by
  have pick (R : K → Prop) (h : ∀ i j, i ≠ j → R i → R j → False) :
      ∃ i, ∀ j, i ≠ j → ¬ R j := by
    by_cases he : ∃ i, R i
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,fun j ne => h i j ne hi⟩
    · exact ⟨0,fun j _ hj => he ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩ := pick S us
  obtain ⟨j,hj⟩ := pick T ut
  obtain ⟨k,ik,jk⟩ := liveThird i j
  exact ⟨k,hi k ik,hj k jk⟩

/- There is at most one colour whose left state is on the left blank
   line OR whose right state is on the right starting line. This form
   of the assertion also applies with the two readers interchanged. -/
private lemma liveUnique (f : K → V → V → ℤ)
    (lf : ∀ c q, linear (fun p => f c p q))
    (rf : ∀ c p, linear (fun q => f c p q))
    (a b : K → V) (x y d e : V)
    (na : ∀ i, a i ≠ 0) (nb : ∀ i, b i ≠ 0)
    (nd : d ≠ 0) (ne : e ≠ 0)
    (start : ∀ c, f c x y ≠ 0) (dead : ∀ c, f c d e = 0)
    (live : ∀ c, f c (a c) (b c) ≠ 0)
    (off : ∀ i c, i ≠ c → f c (a i) (b i) = 0)
    (i j : K) (neq : i ≠ j)
    (si : along d (a i) ∨ along y (b i))
    (sj : along d (a j) ∨ along y (b j)) : False := by
  have wipe (r c : K) (hr : along d (a r)) (rc : r ≠ c) (z : V) :
      f c d z = 0 := by
    have sep : ¬ along e (b r) := by
      intro h
      exact live r (hr _ (lf r (b r)) (h _ (rf r d) (dead r)))
    exact span ne sep _ (rf c d) (dead c)
      ((hr.rev (na r)) _ (lf c (b r)) (off r c rc)) z
  have cross (r s : K) (rs : r ≠ s)
      (hr : along d (a r)) (hs : along y (b s)) : False := by
    obtain ⟨k,rk,sk⟩ := liveThird r s
    have sep : ¬ along d (a s) := by
      intro h
      exact live s (h _ (lf s (b s)) (wipe r s hr rs (b s)))
    exact start k (span nd sep _ (lf k y) (wipe r k hr rk y)
      ((hs.rev (nb s)) _ (rf k (a s)) (off s k sk)) x)
  rcases si with ai|bi
  · rcases sj with aj|bj
    · exact live j (aj _ (lf j (b j)) (wipe i j ai neq (b j)))
    · exact cross i j neq ai bj
  rcases sj with aj|bj
  · exact cross j i neq.symm aj bi
  obtain ⟨k,ik,jk⟩ := liveThird i j
  have hit : f i (a i) y ≠ 0 := fun h => live i (bi _ (rf i (a i)) h)
  exact start k (span_two (a i) (a j) _ _ (lf i y) (lf k y)
    hit ((bj.rev (nb j)) _ (rf i (a j)) (off j i neq.symm)) (na j)
    ((bi.rev (nb i)) _ (rf k (a i)) (off i k ik))
    ((bj.rev (nb j)) _ (rf k (a j)) (off j k jk)) x)

private lemma liveImage {x a : V} (nx : x ≠ 0) (sep : ¬ along x a)
    (P : M) (h : along (act P x) (act P a)) (z : V) : along (act P x) (act P z) := by
  intro f hf fx
  exact span nx sep _ (linAct P f hf) fx (h _ hf fx) z

private def liveGeneric (m : Model) (i : K) :=
  ¬ along m.d (m.a i) ∧ ¬ along m.e (m.b i)

private lemma liveAfter (m : Model) (h : Kernel m m.d m.e) (i : K)
    (hi : liveGeneric m i) :
    act m.P (m.a i) ≠ 0 ∧ act m.Q (m.b i) ≠ 0 ∧
    along m.d (act m.P (m.a i)) ∧ along m.e (act m.Q (m.b i)) := by
  have axes := h.both i (m.pair i) hi.1 hi.2
  have p : act m.P (m.a i) ≠ 0 :=
    move (m.A i) m.P m.x (liveReverse (m.sa i)) rfl axes.1 (m.pair i).left
      (fun z => hi.1 (z.rev h.nd))
  have q : act m.Q (m.b i) ≠ 0 :=
    move (m.B i) m.Q m.y (liveReverse (m.sb i)) rfl axes.2 (m.pair i).right
      (fun z => hi.2 (z.rev h.ne))
  exact ⟨p,q,h.line (m.after i) p q⟩

/- When g avoids the starting directions too, its two matrices map
   every state to the singleton lines. Neither image can vanish unless
   the corresponding blank image vanishes. -/
private lemma liveFollows (m : Model) (h : Kernel m m.d m.e) (g : K)
    (gen : liveGeneric m g) (xa : ¬ along m.x (m.a g)) (yb : ¬ along m.y (m.b g))
    (p q : V) (np : act m.P p ≠ 0) (nq : act m.Q q ≠ 0)
    (dead : Dead m.C (act (m.A g) p) (act (m.B g) q)) : False := by
  have nx : m.x ≠ 0 := by
    intro hz
    apply h.nd
    funext i
    simp [Model.d,hz,act]
  have ny : m.y ≠ 0 := by
    intro hz
    apply h.ne
    funext i
    simp [Model.e,hz,act]
  have step := (liveAfter m h g gen).2.2
  have axes := h.both g (m.pair g) gen.1 gen.2
  have l : along (m.a g) (act (m.A g) p) := liveImage nx xa (m.A g) axes.1 p
  have r : along (m.b g) (act (m.B g) q) := liveImage ny yb (m.B g) axes.2 q
  have nl : act (m.A g) p ≠ 0 := by
    intro z
    apply gen.1
    exact (liveTransfer (m.sa g) m.d p (liveImage nx xa m.P step.1 p) np z m.x).mp
      (fun _ _ hz => hz)
  have nr : act (m.B g) q ≠ 0 := by
    intro z
    apply gen.2
    exact (liveTransfer (m.sb g) m.e q (liveImage ny yb m.Q step.2 q) nq z m.y).mp
      (fun _ _ hz => hz)
  exact (m.single g).live ((l.rev nl) _ (score_linear (m.C g) (m.b g))
    ((r.rev nr) _ (scoreR (m.C g) (act (m.A g) p)) (dead g)))

private lemma liveBlank {P U : M} (h : Step P U) {d a b : V}
    (line : along d b) (keep : along d (act U b)) (nz : act U b ≠ 0)
    (atA : along d (act P a)) (off : ¬ along d a)
    (axis : along a (act U a)) (na : act U a ≠ 0) : act P d ≠ 0 := by
  have map := line.map U
  have ud := keep.trans (map.rev nz)
  intro z
  have image := (liveTransfer (liveReverse h) d d ud (map.nonzero nz) z a).mpr atA
  exact off (image.trans (axis.rev na))

theorem liveCase (m : Model) (nd : m.d ≠ 0) (ne : m.e ≠ 0) : False := by
  have h := kernel m nd ne m.blank
  let S := fun i => along m.d (m.a i) ∨ along m.y (m.b i)
  let T := fun i => along m.e (m.b i) ∨ along m.x (m.a i)
  have us : ∀ i j, i ≠ j → S i → S j → False :=
    liveUnique (fun c p q => score (m.C c) p q)
      (fun c q => score_linear (m.C c) q) (fun c p => scoreR (m.C c) p)
      m.a m.b m.x m.y m.d m.e
      (fun i => (m.single i).left) (fun i => (m.single i).right)
      nd ne m.start m.blank (fun i => (m.single i).live) (fun i _ n => (m.single i).off n)
  have ut : ∀ i j, i ≠ j → T i → T j → False :=
    liveUnique (fun c p q => score (m.C c) q p)
      (fun c q => scoreR (m.C c) q) (fun c p => score_linear (m.C c) p)
      m.b m.a m.y m.x m.e m.d
      (fun i => (m.single i).right) (fun i => (m.single i).left)
      ne nd m.start m.blank (fun i => (m.single i).live) (fun i _ n => (m.single i).off n)
  obtain ⟨g,gs,gt⟩ := liveMiss S T us ut
  have gen : liveGeneric m g := ⟨fun z => gs (Or.inl z),fun z => gt (Or.inl z)⟩
  have hit := liveFollows m h g gen (fun z => gt (Or.inr z)) (fun z => gs (Or.inr z))
  have alone (i : K) (neq : i ≠ g) (ig : liveGeneric m i) : False := by
    have d := liveAfter m h i ig
    exact hit (m.a i) (m.b i) d.1 d.2.1 (m.kill i g neq)
  have single : ∀ i j : K, i ≠ j → i = g → j = g → False :=
    fun _ _ n h₁ h₂ => n (h₁.trans h₂.symm)
  obtain ⟨l,lt,lg⟩ := liveMiss T (fun i => i = g) ut single
  obtain ⟨r,rs,rg⟩ := liveMiss S (fun i => i = g) us single
  have left : along m.d (m.a l) := by
    by_contra hl
    exact alone l lg ⟨hl,fun z => lt (Or.inl z)⟩
  have right : along m.e (m.b r) := by
    by_contra hr
    exact alone r rg ⟨fun z => rs (Or.inl z),hr⟩
  have step := (liveAfter m h g gen).2.2
  have axis := h.both g (m.del g) gen.1 gen.2
  have p := liveBlank m.su left (h.left l (m.del l) left) (m.del l).left
    step.1 gen.1 axis.1 (m.del g).left
  have q := liveBlank m.sw right (h.right r (m.del r) right) (m.del r).right
    step.2 gen.2 axis.2 (m.del g).right
  exact hit m.d m.e p q (m.before g)

/- If two pure states share a right direction, the left states
   span the plane. The third score vanishes on the entire slice. -/
theorem sharedSlice {C : Family} {i j k : K} {p q r s : V}
    (hi : Pure C i p q) (hj : Pure C j r s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : along q s) :
    (¬ along p r) ∧ (∀ z, score (C k) z q = 0) := by
  have sq := h.rev hj.right
  have sep : ¬ along p r := by
    intro pr
    have rr := pr _ (score_linear (C j) q) (hi.off ij)
    exact hj.live (h _ (scoreR (C j) r) rr)
  have miss := sq _ (scoreR (C k) r) (hj.off jk)
  exact ⟨sep, span hi.left sep _ (score_linear (C k) q) (hi.off ik) miss⟩

/- If Q kills two right states, they lie on the same line H.
   The deleted blank preserves H. Hence Q y is outside H, and
   repeating either colour must leave H. This would make the
   third score vanish on the whole product. -/
theorem sharedKernel (m : Model) (i j : K) (ij : i ≠ j)
    (zi : act m.Q (m.b i) = 0) (zj : act m.Q (m.b j) = 0) : False := by
  obtain ⟨k,ik,jk⟩ := singularThird i j
  have h := commonAct m.Q (m.single i).right zi zj m.nzQ
  obtain ⟨sep,h0⟩ := sharedSlice (m.single i) (m.single j) ij ik jk h
  obtain ⟨_,h1⟩ := sharedSlice (m.del i) (m.del j) ij ik jk (h.map m.W)
  have inv : along (m.b i) (act m.W (m.b i)) :=
    common (scoreR (m.C k) m.x) (m.single i).right (h0 m.x) (h1 m.x) (m.start k)
  have out : ¬ along (m.b i) (act m.Q m.y) := by
    intro he
    have wy := (liveTransfer (liveReverse m.sw) _ _ inv (m.del i).right zi m.y).mpr he
    have sepY : ¬ along (m.b i) m.y :=
      fun hy => m.start k (hy _ (scoreR (m.C k) m.x) (h0 m.x))
    let u := act m.U (m.a k)
    exact (m.del k).live (span (m.single i).right sepY _ (actR (m.C k) u m.W)
      (h1 u) (wy _ (scoreR (m.C k) u) (h0 u)) (m.b k))
  have vanish (l : K) (lk : l ≠ k) (bl : along (m.b i) (m.b l))
      (zl : act m.Q (m.b l) = 0) (z : V) : score (m.C k) (m.a l) z = 0 := by
    let w := act (m.B l) (m.b l)
    have esc : ¬ along (m.b i) w := fun ha =>
      out ((liveTransfer (liveReverse (m.sb l)) _ _ ha (m.pair l).right zl m.y).mp bl)
    have aux (r : K) (br : along (m.b i) (m.b r)) :
        score (m.C k) (act (m.A l) (m.a r)) w = 0 := by
      have off : score (m.C k) (act (m.A l) (m.a r)) (act (m.B l) (m.b r)) = 0 := by
        by_cases rl : r = l
        · subst r
          exact (m.pair l).off lk
        · exact m.kill r l rl k
      exact ((br.rev (m.single r).right).trans bl) _ (actR _ _ _) off
    have atW : score (m.C k) (m.a l) w = 0 :=
      span (m.single i).left sep _ (act_linear (m.C k) w (m.A l))
        (aux i (fun _ _ hz => hz)) (aux j h) m.x
    exact span (m.single i).right esc _ (scoreR _ _) (h0 _) atW z
  exact m.start k (span (m.single i).left sep _ (score_linear (m.C k) m.y)
    (vanish i ik (fun _ _ hz => hz) zi m.y) (vanish j jk h zj m.y) m.x)

theorem zeroCase (m : Model) (hd : m.d = 0) : False := by
  have one (i : K) : act m.P (m.a i) = 0 ∨ act m.Q (m.b i) = 0 := by
    by_cases n : act m.P (m.a i) = 0
    · exact Or.inl n
    right
    by_contra r
    exact singularHasLine m hd (m.a i) _ (kernel m n r (m.after i))
  exact singularCrowding (fun i => act m.P (m.a i) = 0)
    (fun i => act m.Q (m.b i) = 0) one
    (fun i j ne pi pj => singularXX m i j ne
      (commonAct m.P (singularStart m) hd pi m.nzP)
      (commonAct m.P (singularStart m) hd pj m.nzP))
    (sharedKernel m)

theorem allMixed (A B : Reader) (x y : V) {C : Family} (ok : good A B x y C)
    (sa : ∀ i, Step (A D) (A (F i))) (sb : ∀ i, Step (B D) (B (F i)))
    (su : Step (A D) (A U)) (sw : Step (B D) (B U)) : False := by
  obtain ⟨m⟩ := fromTests A B x y ok sa sb su sw
  by_cases nd : m.d = 0
  · exact zeroCase m nd
  by_cases ne : m.e = 0
  · exact zeroCase (swapModel m) ne
  exact liveCase m nd ne

/-
Every remaining layout gives one outer product for each kept colour
on each side. Both blank switches are also outer products. No condition
on the transitions for the three deleted colours enters this step.
-/
theorem restRanks (z : ℕ) (hz : z ∈ remaining) :
    ∀ c : K, leftRank z c = 1 ∧ rightRank z c = 1 := by
  have check : remaining.all (fun n => decide (∀ c : K, leftRank n c = 1 ∧ rightRank n c = 1)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp check) z hz)

theorem no_short_fit (z : ℕ) (hz : z ∈ layouts) : ¬ shortFit z := by
  intro valid
  have ranks := restRanks z (only_thirteen hz valid)
  obtain ⟨A,B,x,y,C,hA,hB,ok⟩ := valid
  have sa (i : K) := eq_single hA i (ranks i).1
  have sb (i : K) := eq_single hB i (ranks i).2
  obtain ⟨u,v,sw,_⟩ := hA
  obtain ⟨s,t,tw,_⟩ := hB
  exact allMixed A B x y ok sa sb ⟨u,v,sw⟩ ⟨s,t,tw⟩

theorem all_116 : layouts.Nodup ∧ layouts.length = 116 ∧
    ∀ z ∈ layouts, ¬ shortFit z :=
  ⟨counts.1,counts.2.1,no_short_fit⟩

/-! ## Why a uniform bound of one would fail

For every mixed code there is a model passing the empty word and
all eight single letters. Both readers start at (1,1). The ordinary
blank is the zero matrix. A colour projects the first coordinate
onto one basis vector, so the two states select one of three
distinct matrix coordinates. Deletion adds the all-ones vector
times the first coordinate. Each target reads its own coordinate.
-/

def passes (z n : ℕ) : Prop :=
  ∃ (A B : Reader) (x y : V) (C : Family),
    fit A (leftRank z) (leftOrder z) ∧ fit B (rightRank z) (rightOrder z) ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ n → ∀ c : K,
      (score (C c) (run A x w) (run B y w) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

def ones : V := fun _ => 1
def basisV (t : Fin 2) : V := fun i => if i = t then 1 else 0
def rowIx (c : K) : Fin 2 := if c = 2 then 1 else 0
def colIx (c : K) : Fin 2 := if c = 1 then 1 else 0

def sampleReader (pick : K → Fin 2) : Reader :=
  fun l i j =>
    ((match l.1 with
      | none => 0
      | some c => basisV (pick c) i) + if l.2 then 1 else 0) * basisV 0 j

def sampleScores : Family := fun c i j => basisV (rowIx c) i * basisV (colIx c) j

theorem sampleFit (pick : K → Fin 2) (r p : K → ℕ) (h : ∀ c, r c = 1) :
    fit (sampleReader pick) r p := by
  refine ⟨ones,basisV 0,?_,?_⟩
  · intro i j
    simp [sampleReader,ones]
  · intro c
    refine ⟨fun _ => basisV (pick c),fun _ => basisV 0,fun _ => 0,?_⟩
    intro i j
    simp [sampleReader,ones,h c,add_mul]

def sampleTest (w : List L) (c : K) : Prop :=
  score (sampleScores c) (run (sampleReader rowIx) ones w)
    (run (sampleReader colIx) ones w) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c

theorem sampleShort (w : List L) (len : w.length ≤ 1) (c : K) : sampleTest w c := by
  cases w with
  | nil =>
    have h : ∀ i : K, sampleTest [] i := by
      unfold sampleTest
      decide +kernel
    exact h c
  | cons l w =>
    cases w with
    | nil =>
      have h : ∀ i : L, ∀ j : K, sampleTest [i] j := by
        unfold sampleTest
        decide +kernel
      exact h l c
    | cons l' w' => simp at len

theorem first_level (z : ℕ) (hz : z ∈ remaining) : passes z 1 := by
  have r := restRanks z hz
  exact ⟨sampleReader rowIx,sampleReader colIx,ones,ones,sampleScores,
    sampleFit rowIx _ _ (fun c => (r c).1),sampleFit colIx _ _ (fun c => (r c).2),
    fun w _ n c => sampleShort w n c⟩

theorem downward {z n m : ℕ} (le : m ≤ n) (h : passes z n) : passes z m := by
  obtain ⟨A,B,x,y,C,hA,hB,ok⟩ := h
  exact ⟨A,B,x,y,C,hA,hB,fun w hw n c => ok w hw (Nat.le_trans n le) c⟩

theorem optimal_uniform (n : ℕ) :
    (∀ z ∈ layouts, ¬ passes z n) ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have le : n ≤ 1 := by omega
    exact h 333 (by decide +kernel) (downward le (first_level 333 (by decide +kernel)))
  · intro le z hz h
    exact no_short_fit z hz (downward le h)

/- The exact unbounded word test of the indexed tasks, with only
   the lookup position replaced by a parameter. -/
theorem layout_case (n : ℕ) (hn : n < 116) :
  let I := Fin 2
  let V := I → ℤ
  let M := I → I → ℤ
  let L := Option (Fin 3) × Bool
  let z := ([622,842,500,722,320,632,862,520,732,330,641,920,530,742,333,644,932,540,760,411,652,0,543,771,422,661,111,551,811,432,664,211,610,822,441,710,222,621,841,444,721,311,631,861,511,731,322,640,882,522,741,332,643,922,532,752,410,651,962,542,762,421,660,110,550,810,431,663,210,600,821,440,700,221,620,832,443,720,310,630,852,510,730,321,633,872,521,740,331,642,921,531,751,400,650,942,541,761,420,654,100,544,772,430,662,200,552,820,433,666,220,611,831,442,711,300] : List ℕ).getD n 0
  let d := fun c : Fin 3 => (z / 10^c.val) % 10
  let tab := fun (l : List ℕ) (c : Fin 3) => l.getD (d c) 0
  let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
  ¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),
    fit A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
    fit B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
      ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro input vec mat letters layout digit tab fits reading
  rintro ⟨A,B,x,y,C,hA,hB,valid⟩
  have hz : layouts.getD n 0 ∈ layouts := by
    have le : n < layouts.length := by rw [counts.2.1]; exact hn
    simp only [List.getD, List.getElem?_eq_getElem le, Option.getD_some]
    exact List.getElem_mem le
  exact no_short_fit _ hz ⟨A,B,x,y,C,hA,hB,fun w hw _ c => valid w hw c⟩

end ShortWords
