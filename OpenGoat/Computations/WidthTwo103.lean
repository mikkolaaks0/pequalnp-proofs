import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Width-two readers on the three-colour layout list

The theorem OneBlank.only_thirteen restricts any feasible layout
in the list of 116 to thirteen specific codes. Three local algebraic
arguments cover the other 103. They use only words of length at most
three. The case classification and the catalogue counts are checked
by the kernel. The remaining thirteen are not claimed feasible.
-/

/- A single colour acting as the unmarked blank on one side suffices.
   The other two colours have rank-one changes on that same side.
   The other reader only needs a rank-one blank switch.
   The proof uses words of length at most three. It works entirely
   over the integers and uses no division or search. -/
namespace OneBlank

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

theorem reach (P Q : M) (y : V)
    (ad : Pure C 0 a d) (et : Pure C 0 (act P a) t)
    (ae : along a (act P a))
    (di : Dead C a (act Q y)) (dk : Dead C (act P a) (act Q d))
    (nq : ¬ ∀ z, act Q z = 0) (f : V → ℤ) (hf : linear f)
    (hd : f d = 0) (hy : f (act Q y) = 0) (hq : f (act Q d) = 0) : f y = 0 := by
  by_cases byn : act Q y = 0
  · by_cases bdn : act Q d = 0
    · exact commonAct Q ad.right bdn byn nq f hf hd
    · exact span_two d (act Q d) _ _ (scoreR (C 0) a) hf ad.live
        (ae.rev et.left _ (score_linear _ _) (dk 0)) bdn hd hq y
  · exact span_two d (act Q y) _ _ (scoreR (C 0) a) hf ad.live (di 0) byn hd hy y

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

theorem vanishAfter (P Q T W : M) (y : V)
    (ad : Pure C 0 a d) (et : Pure C 0 (act P a) t)
    (ae : along a (act P a)) (di : Dead C a (act Q y))
    (dk : Dead C (act P a) (act Q d)) (nq : ¬ ∀ z, act Q z = 0)
    (one : Dead C (act T a) (act W d))
    (two : Dead C (act T a) (act W (act Q y)))
    (three : Dead C (act T (act P a)) (act W (act Q d))) :
    Dead C (act T a) (act W y) := by
  intro c
  apply reach P Q y ad et ae di dk nq _ (actR (C c) (act T a) W)
  · exact one c
  · exact two c
  · exact ae.rev et.left _ (act_linear (C c) _ T) (three c)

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
    (three : Dead C (act T (act P a)) (act W (act Q d)))
    (four : Dead C (act Z a) (act J d))
    (five : Dead C (act Z a) (act J (act Q y)))
    (six : Dead C (act Z (act P a)) (act J (act Q d))) : False := by
  have ae := direction P Q R x y ad et pq rs di dk nq rd start
  have ap := apart P Q (by decide : (0 : K) ≠ 1) ad et pq ae dk pd nq
  have ar := apart P Q (by decide : (0 : K) ≠ 2) ad et rs ae dk rd' nq
  exact disjointFibres ad pq rs
    (move P T x jp pa ae et.left ap) (move P Z x jr pa ae et.left ar)
    (vanishAfter P Q T W y ad et ae di dk nq one two three)
    (vanishAfter P Q Z J y ad et ae di dk nq four five six)

def run (A : Reader) (x : V) (w : List L) :=
  w.foldl (fun t l => act (A l) t) x

def good (A B : Reader) (x y : V) (C : Family) :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : K,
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
    (sw : Step (B D) (B U)) : False := by
  have pure (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 3) (i : K)
      (hit : ∀ c : K, (∀ l ∈ w, l.2 = true ∨ l.1 = some c) ↔ i = c) :
      Pure C i (run A x w) (run B y w) := fun c => (ok w hw hl c).trans (hit c)
  have dead (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 3) (miss : ∀ c : K, ¬ ∀ l ∈ w, l.2 = true ∨ l.1 = some c) :
      Dead C (run A x w) (run B y w) := by
    intro c
    by_contra hn
    exact miss c ((ok w hw hl c).mp hn)
  have start : score (C 1) x y ≠ 0 := (ok [] (by decide) (by decide) 1).mpr (by simp)
  refine sufficient (C := C) (A D) (B D) (B (F 0)) (A (F 1)) (B (F 1))
    (A (F 2)) (B (F 2)) x y (a := act (A D) x) (d := act (B (F 0)) y)
    ?_ ?_ ?_ ?_ ?_ ?_ (nonzeroBlank A B x y ok sw) rfl rfl start j1 j2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      dead [F 0,D,F 1] (by decide) (by decide) (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      dead [F 0,F 2] (by decide) (by decide) (by simp [F])
  · exact dead [D,F 2] (by decide) (by decide) (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,id0] using
      dead [F 0,D,F 2] (by decide) (by decide) (by simp [D])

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
  (rightRank z 0 = 0 ∧ rightRank z 1 = 1 ∧ rightRank z 2 = 1)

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
  rcases h with ⟨r0,r1⟩ | ⟨l1,l2⟩ | ⟨l2,r0,l1⟩ | ⟨r0,r1,r2⟩
  · obtain ⟨u,v,sw,_⟩ := hA
    exact Plane.separate A B x y C (two ok) 0 1 (by decide)
      (eq_blank hB 0 r0) (eq_blank hB 1 r1) u v sw
  · obtain ⟨u,v,sw,_⟩ := hB
    exact Plane.separate B A y x _ (two (flip A B x y ok)) 1 2 (by decide)
      (eq_blank hA 1 l1) (eq_blank hA 2 l2) u v sw
  · exact opposite A B x y C (eq_blank hA 2 l2) (eq_blank hB 0 r0)
      (eq_single hA 1 l1) (fun w hw n c => ok w hw (by omega) c)
  · obtain ⟨u,v,sw,_⟩ := hA
    exact impossible B A y x (flip A B x y ok)
      (eq_blank hB 0 r0) (eq_single hB 1 r1) (eq_single hB 2 r2) ⟨u,v,sw⟩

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

/- The exact unbounded word test of the indexed tasks, with only
   the lookup position replaced by a parameter. -/
theorem layout_case (n : ℕ) (hz : layouts.getD n 0 ∈ removed) :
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
  exact ruled_out hz ⟨A,B,x,y,C,hA,hB,fun w hw _ c => valid w hw c⟩

end OneBlank
