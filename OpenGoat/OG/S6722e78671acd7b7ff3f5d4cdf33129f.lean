import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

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

private def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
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


end OneBlank

open OneBlank

theorem OG.S6722e78671acd7b7ff3f5d4cdf33129f : let I := Fin 2
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let z := ([622,842,500,722,320,632,862,520,732,330,641,920,530,742,333,644,932,540,760,411,652,0,543,771,422,661,111,551,811,432,664,211,610,822,441,710,222,621,841,444,721,311,631,861,511,731,322,640,882,522,741,332,643,922,532,752,410,651,962,542,762,421,660,110,550,810,431,663,210,600,821,440,700,221,620,832,443,720,310,630,852,510,730,321,633,872,521,740,331,642,921,531,751,400,650,942,541,761,420,654,100,544,772,430,662,200,552,820,433,666,220,611,831,442,711,300] : List ℕ).getD 106 0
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
  intro input vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,C,hA,hB,valid⟩
  have correct : good A B x y C := fun w hw _ c => valid w hw c
  obtain ⟨u,v,sw,_⟩ := hA
  exact impossible B A y x (flip A B x y correct)
    (eq_blank hB 0 (by unfold table digit layout; decide +kernel))
    (eq_single hB 1 (by unfold table digit layout; decide +kernel))
    (eq_single hB 2 (by unfold table digit layout; decide +kernel))
    ⟨u,v,sw⟩
