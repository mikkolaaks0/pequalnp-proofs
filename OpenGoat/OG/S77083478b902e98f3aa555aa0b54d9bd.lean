import Mathlib.Data.Fintype.Option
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


/-!
# Sharp length threshold for two forward readers of widths 2 and 4

The public test is expressed by SharpForward210.Pass. Both readers
process words from left to right, allowing at most one blank. The
rank budgets, by colour, are (2,1,0) and (0,1,2). Theorem
SharpForward210.forward gives the exact maximum length, one, for
every pair of cuts. The proof of the obstruction uses only integral
linear algebra, with no search over matrix entries.
-/

-- Integral plane lemmas shared with MixedTwo.lean.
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



/- If both colours 1 and 2 can be separated after the updates,
   the right reader would have to contain five independent vectors. -/
theorem five (C : Forms) (s t z : V) (q w b d c : W)
    (q1 : ∀ a, score (C 1) a q = 0)
    (q2 : ∀ a, score (C 2) a q = 0)
    (w1 : ∀ a, score (C 1) a w = 0)
    (w2 : ∀ a, score (C 2) a w = 0)
    (b1 : pure C 1 s b)
    (c2 : pure C 2 z c)
    (ds : score (C 1) s d = 0)
    (dt : score (C 1) t d ≠ 0)
    (cs : score (C 1) s c = 0)
    (ct : score (C 1) t c = 0)
    (sq : score (C 0) s q ≠ 0)
    (sw : score (C 0) s w = 0)
    (zw : score (C 0) z w ≠ 0) : False := by
  let L : Fin 5 → W := ![w,q,c,d,b]
  have li : LinearIndependent ℤ L := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have rel (k : K) (v : V) :
        g 0 * score (C k) v w + (g 1 * score (C k) v q +
        (g 2 * score (C k) v c + (g 3 * score (C k) v d +
        g 4 * score (C k) v b))) = 0 := by
      let f := eval (C k) v
      change g 0 * f w + (g 1 * f q + (g 2 * f c + (g 3 * f d + g 4 * f b))) = 0
      have e := congrArg f hg
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,L] using e
    have four : g 4 = 0 := by
      have e := rel 1 s
      rw [w1,q1,cs,ds] at e
      exact (mul_eq_zero.mp (show g 4 * score (C 1) s b = 0 by simpa using e)).resolve_right b1.live
    have three : g 3 = 0 := by
      have e := rel 1 t
      rw [w1,q1,ct,four] at e
      exact (mul_eq_zero.mp (show g 3 * score (C 1) t d = 0 by simpa using e)).resolve_right dt
    have two : g 2 = 0 := by
      have e := rel 2 z
      rw [w2,q2,three,four] at e
      exact (mul_eq_zero.mp (show g 2 * score (C 2) z c = 0 by simpa using e)).resolve_right c2.live
    have one : g 1 = 0 := by
      have e := rel 0 s
      rw [sw,two,three,four] at e
      exact (mul_eq_zero.mp (show g 1 * score (C 0) s q = 0 by simpa using e)).resolve_right sq
    have none : g 0 = 0 := by
      have e := rel 0 z
      rw [one,two,three,four] at e
      exact (mul_eq_zero.mp (show g 0 * score (C 0) z w = 0 by simpa using e)).resolve_right zw
    intro i
    fin_cases i <;> first | exact none | exact one | exact two | exact three | exact four
  have n := li.fintype_card_le_finrank
  simp only [W,Vec,Module.finrank_pi,Fintype.card_fin] at n
  exact (by decide : ¬ (5 : ℕ) ≤ 4) n


/- A rank-two update cannot send three states to vectors separated
   by a triangular family of scores. The calculation stays over ℤ. -/
theorem rankTwo (Q B : R4) (m n a b : W)
    (defB : ∀ i j, B i j = Q i j + (m i * n j + a i * b j))
    (p z : V) (q y c : W) (C : Forms)
    (z0 : score (C 0) z (act B q) ≠ score (C 0) z (act Q q))
    (p1 : score (C 1) p (act B q) = score (C 1) p (act Q q))
    (p2 : score (C 2) p (act B q) = score (C 2) p (act Q q))
    (q1 : score (C 1) p (act B y) = score (C 1) p (act Q y))
    (q2 : score (C 2) p (act B y) ≠ score (C 2) p (act Q y))
    (c1 : score (C 1) p (act B c) ≠ score (C 1) p (act Q c)) : False := by
  let L : R4 := fun i j => Q i j + m i * n j
  have first : ∀ i j, L i j = Q i j + m i * n j := fun _ _ => rfl
  have second : ∀ i j, B i j = L i j + a i * b j := by
    intro i j
    rw [defB,first,add_assoc]
  let pair : W → V := fun w => ![dot n w,dot b w]
  let f (k : K) (v w : V) := score (C k) v m * w 0 + score (C k) v a * w 1
  have lin (k : K) (v : V) : linear (f k v) := by
    intro i j x y
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have test (k : K) (v : V) (w : W) :
      score (C k) v (act B w) = score (C k) v (act Q w) ↔ f k v (pair w) = 0 := by
    rw [rank_change L B a b second,rank_change Q L m n first,add_assoc]
    change score (C k) v (act Q w) + f k v (pair w) = score (C k) v (act Q w) ↔ _
    constructor
    · intro h
      exact add_left_cancel (a := score (C k) v (act Q w)) (h.trans (add_zero _).symm)
    · intro h
      rw [h,add_zero]
  have nz : pair q ≠ 0 := by
    intro e
    apply z0
    rw [test,e]
    simp [f]
  exact c1 ((test 1 p c).mpr (span_two (pair y) (pair q) _ _ (lin 2 p) (lin 1 p)
    (fun h => q2 ((test 2 p y).mpr h)) ((test 2 p q).mp p2) nz
    ((test 1 p y).mp q1) ((test 1 p q).mp p1) (pair c)))

theorem fiveAlt (C : Forms) (s z : V) (q w b d c : W)
    (q1 : ∀ a, score (C 1) a q = 0)
    (q2 : ∀ a, score (C 2) a q = 0)
    (w1 : ∀ a, score (C 1) a w = 0)
    (w2 : ∀ a, score (C 2) a w = 0)
    (b1 : score (C 1) z b ≠ 0)
    (b2 : score (C 2) s b = 0)
    (ds : score (C 2) s d ≠ 0)
    (cs : score (C 1) s c ≠ 0)
    (cz : score (C 1) z c = 0)
    (c2 : score (C 2) s c = 0)
    (sq : score (C 0) s q ≠ 0)
    (sw : score (C 0) s w = 0)
    (zw : score (C 0) z w ≠ 0) : False := by
  let L : Fin 5 → W := ![w,q,c,b,d]
  have li : LinearIndependent ℤ L := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have rel (k : K) (v : V) :
        g 0 * score (C k) v w + (g 1 * score (C k) v q +
        (g 2 * score (C k) v c + (g 3 * score (C k) v b +
        g 4 * score (C k) v d))) = 0 := by
      let f := eval (C k) v
      change g 0 * f w + (g 1 * f q + (g 2 * f c + (g 3 * f b + g 4 * f d))) = 0
      have e := congrArg f hg
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,L] using e
    have four : g 4 = 0 := by
      have e := rel 2 s
      rw [w2,q2,c2,b2] at e
      exact (mul_eq_zero.mp (show g 4 * score (C 2) s d = 0 by simpa using e)).resolve_right ds
    have three : g 3 = 0 := by
      have e := rel 1 z
      rw [w1,q1,cz,four] at e
      exact (mul_eq_zero.mp (show g 3 * score (C 1) z b = 0 by simpa using e)).resolve_right b1
    have two : g 2 = 0 := by
      have e := rel 1 s
      rw [w1,q1,three,four] at e
      exact (mul_eq_zero.mp (show g 2 * score (C 1) s c = 0 by simpa using e)).resolve_right cs
    have one : g 1 = 0 := by
      have e := rel 0 s
      rw [sw,two,three,four] at e
      exact (mul_eq_zero.mp (show g 1 * score (C 0) s q = 0 by simpa using e)).resolve_right sq
    have none : g 0 = 0 := by
      have e := rel 0 z
      rw [one,two,three,four] at e
      exact (mul_eq_zero.mp (show g 0 * score (C 0) z w = 0 by simpa using e)).resolve_right zw
    intro i
    fin_cases i <;> first | exact none | exact one | exact two | exact three | exact four
  have n := li.fintype_card_le_finrank
  simp only [W,Vec,Module.finrank_pi,Fintype.card_fin] at n
  exact (by decide : ¬ (5 : ℕ) ≤ 4) n

theorem obstruction (C : Forms) (P T E H J K' : M) (Q R N S B Z : R4)
    (x : V) (y : W) (u' v' : V) (d r α β δ ρ ε σ : W)
    (flagA : ∀ i j, K' i j = J i j + u' i*v' j)
    (delB : ∀ i j, R i j = Q i j + d i*r j)
    (colB : ∀ i j, N i j = Q i j + α i*β j)
    (flagB : ∀ i j, S i j = N i j + δ i*ρ j)
    (coef : ∃ k : ℤ, ∀ i, ρ i = r i + k * β i)
    (dir : ∃ k : ℤ, ∀ i, δ i = d i + k * α i)
    (colA : ∃ m n : V, ∀ i j, J i j = P i j + m i*n j)
    (flagZ : ∀ i j, Z i j = B i j + ε i*σ j)
    (col2 : ∃ m n l k : W, ∀ i j, B i j = Q i j + (m i * n j + l i * k j))
    (bD : dead C (act P x) (act Q y))
    (b0 : pure C 0 (act E x) (act Q y))
    (b1 : pure C 1 (act J x) (act N y))
    (b2 : pure C 2 (act P x) (act B y))
    (oo : pure C 0 (act E (act E x)) (act Q (act Q y)))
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
    (id' : dead C (act P (act J x)) (act Q (act N y)))
    (yes : ∀ k, score (C k) (act T x) (act R y) ≠ 0)
    (bd : dead C (act P (act P x)) (act Q (act B y)))
    (bo : dead C (act E (act P x)) (act Q (act B y)))
    (od : dead C (act P (act E x)) (act Q (act Q y)))
    (do' : dead C (act E (act P x)) (act Q (act Q y)))
    (il : pure C 1 (act H (act J x)) (act R (act N y)))
    (ii : pure C 1 (act J (act J x)) (act N (act N y)))
    (ig : pure C 1 (act K' (act J x)) (act S (act N y)))
    (gg : ∀ k, score (C k) (act K' (act K' x)) (act S (act S y)) ≠ 0)
    (db : dead C (act P (act P x)) (act B (act Q y)))
    (ob : dead C (act P (act E x)) (act B (act Q y)))
    (dz : dead C (act T (act P x)) (act Z (act Q y)))
    (oz : pure C 0 (act T (act E x)) (act Z (act Q y)))
    (bz : pure C 2 (act T (act P x)) (act Z (act B y)))
    (bb : pure C 2 (act P (act P x)) (act B (act B y)))
    (io' : dead C (act E (act J x)) (act Q (act N y)))
    (iz : pure C 1 (act T (act J x)) (act Z (act N y)))
    (ib : dead C (act P (act J x)) (act B (act N y))) : False := by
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
  have off (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q y) = 0 :=
    span_two a p _ _ (score_linear (C 0) q) (score_linear (C k) q)
      b0.live (bD 0) np (b0.off hk) (bD k) z
  have live (k : K) (hk : (0:K) ≠ k) : score (C k) t d * dot r y ≠ 0 := by
    have e := yes k
    rw [rank_change Q R d r delB,off k hk,zero_add] at e
    exact e
  have ry := (mul_ne_zero_iff.mp (live 2 (by decide))).2
  have d1 := (mul_ne_zero_iff.mp (live 1 (by decide))).1
  have d2 := (mul_ne_zero_iff.mp (live 2 (by decide))).1
  have ni : dead C s (act N q) := plane J (act N q) di oi x
  have rq (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act R q) = 0 :=
    span_two (act T a) (act H p) _ _ (score_linear (C 0) (act R q))
      (score_linear (C k) (act R q)) ou.live (dl 0) bl.left (ou.off hk) (dl k) z
  have qr (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q (act R y)) = 0 :=
    span_two (act E h) (act P h) _ _ (score_linear (C 0) (act Q (act R y)))
      (score_linear (C k) (act Q (act R y))) lo.live (ld 0) lb.left (lo.off hk) (ld k) z
  -- The second channel at the first singleton vanishes on the
  -- colour-1 update. This forces the blank update to kill q.
  have aa : score (C 1) s α * dot β y ≠ 0 := by
    have j : score (C 1) s (act N y) ≠ 0 := b1.live
    rw [rank_change Q N α β colB,off 1 (by decide),zero_add] at j
    exact j
  have ac : score (C 2) s α = 0 := by
    have j : score (C 2) s (act N y) = 0 := b1.off (by decide)
    rw [rank_change Q N α β colB,off 2 (by decide),zero_add] at j
    exact (mul_eq_zero.mp j).resolve_right (mul_ne_zero_iff.mp aa).2
  have beta (h : score (C 1) s (act Q q) = 0) : dot β q = 0 := by
    have j := ni 1
    rw [rank_change Q N α β colB,h,zero_add] at j
    exact (mul_eq_zero.mp j).resolve_left (mul_ne_zero_iff.mp aa).1
  have base (h : dot β q = 0) : score (C 0) s (act Q q) = 0 := by
    have j := ni 0
    rw [rank_change Q N α β colB,show (∑ i, β i*q i) = 0 from h,mul_zero,add_zero] at j
    exact j
  have nr : dot r q = 0 := by
    by_contra hn
    have e (z : V) (hz : score (C 2) z (act Q q) = 0) : score (C 2) z d = 0 := by
      have j := rq 2 (by decide) z
      rw [rank_change Q R d r delB,hz,zero_add] at j
      exact (mul_eq_zero.mp j).resolve_right hn
    have qq : score (C 2) s (act Q q) = 0 := by
      have j := ni 2
      rw [rank_change Q N α β colB,ac,zero_mul,add_zero] at j
      exact j
    have same := common (score_linear (C 2) d) oo.left
      (e (act E a) (oo.off (by decide))) (e s qq) d2
    have z := same _ (score_linear (C 1) (act Q q)) (oo.off (by decide))
    exact oo.live (same.rev b1.left _ (score_linear (C 0) (act Q q)) (base (beta z)))
  have plain (k : K) (z : V) : score (C k) z (act R q) = score (C k) z (act Q q) := by
    rw [rank_change Q R d r delB,show (∑ i, r i*q i) = 0 from nr,mul_zero,add_zero]
  have bq : dot β q = 0 := by
    apply beta
    rw [← plain]
    exact rq 1 (by decide) s
  have sq0 := base bq
  have rh : dot ρ q = 0 := by
    obtain ⟨k,hk⟩ := coef
    simp only [dot,hk,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      show (∑ i, r i*q i) = 0 from nr,show (∑ i, β i*q i) = 0 from bq,mul_zero,zero_add]
  have same (k : K) (z : V) : score (C k) z (act S q) = score (C k) z (act N q) := by
    rw [rank_change N S δ ρ flagB,show (∑ i, ρ i*q i) = 0 from rh,mul_zero,add_zero]
  have vp : dot v' p = 0 := by
    have kill (z : V) : score (C 0) (act J z) (act S q) = 0 := by
      rw [same]
      exact plane J (act N q) di oi z 0
    have yes : score (C 0) (act K' a) (act S q) ≠ 0 := og.live
    have no : score (C 0) (act K' p) (act S q) = 0 := dg 0
    rw [updateLeft J K' u' v' a flagA,kill,zero_add] at yes
    rw [updateLeft J K' u' v' p flagA,kill,zero_add] at no
    exact (mul_eq_zero.mp no).resolve_left (mul_ne_zero_iff.mp yes).1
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
  have sameN (k : K) (z : V) : score (C k) z (act N q) = score (C k) z (act Q q) := by
    rw [rank_change Q N α β colB,show (∑ i, β i*q i) = 0 from bq,mul_zero,add_zero]
  have lineJ (z : V) : along s (act J z) := by
    have e : score (C 0) (act J z) (act Q q) = 0 := by
      rw [← sameN]
      exact plane J (act N q) di oi z 0
    exact common (score_linear (C 0) (act Q q)) b1.left sq0 e oo.live
  have sk : along s (act K' p) := by
    have e : score (C 0) (act K' p) (act Q q) = 0 := by
      rw [← sameN,← same]
      exact dg 0
    exact common (score_linear (C 0) (act Q q)) b1.left sq0 e oo.live
  have cn (k : K) : score (C k) s (act N c) = 0 := by
    have e : score (C k) (act K' p) (act N c) = 0 := by
      rw [updateLeft J K' u' v' p flagA,vp,mul_zero,add_zero]
      exact bi k
    exact sk.rev bg.left _ (score_linear (C k) (act N c)) e
  have right : pure C 2 s (act R c) := scoreAlong bl (sh.rev bl.left) b1.left
  have other : pure C 2 s (act S c) := scoreAlong bg (sk.rev bg.left) b1.left
  have update : pure C 2 s δ := by
    have f (k : K) : score (C k) s (act S c) = score (C k) s δ * dot ρ c := by
      rw [rank_change N S δ ρ flagB,cn,zero_add]
      rfl
    have e := other.live
    rw [f] at e
    intro k
    rw [← other k,f]
    exact ⟨fun n => mul_ne_zero n (mul_ne_zero_iff.mp e).2,fun n => (mul_ne_zero_iff.mp n).1⟩
  have qc2 : score (C 2) s (act Q c) = 0 := by
    have e := cn 2
    rw [rank_change Q N α β colB,ac,zero_mul,add_zero] at e
    exact e
  have rc : dot r c ≠ 0 := by
    have e := right.live
    rw [rank_change Q R d r delB,qc2,zero_add] at e
    exact (mul_ne_zero_iff.mp e).2
  -- If the two flagged updates do not share their image, the
  -- colour-1 score at Q c must be nonzero. Separate the cases in
  -- which p and s determine distinct directions or the same one.
  have qc1 : score (C 1) s (act Q c) = 0 := by
    by_contra nc
    have ep : act E p = 0 := by
      by_contra hn
      have e := common (score_linear (C 0) (act Q q)) b1.left sq0 (do' 0) oo.live
      exact nc (e.rev hn _ (score_linear (C 1) (act Q c)) (bo 1))
    have ppn := bb.left
    have paLine := common (score_linear (C 0) (act Q q)) b1.left sq0 (od 0) oo.live
    have pa : act P a ≠ 0 := by
      intro za
      have lineP (z : V) : along (act P p) (act P z) := by
        intro f hf hp
        have zf : f (act P a) = 0 := by
          rw [za]
          simpa using hf 0 0 p p
        exact span_two a p _ _ (score_linear (C 0) q) (linAct P f hf)
          b0.live (bD 0) np zf hp z
      have pc : score (C 1) p (act Q c) = 0 :=
        lineP x _ (score_linear (C 1) (act Q c)) (bd 1)
      have sq : score (C 0) s q ≠ 0 := fun h =>
        nc ((common (score_linear (C 0) q) np (bD 0) h b0.live) _ (score_linear (C 1) (act Q c)) pc)
      have ns : act P s ≠ 0 := by
        intro kill
        obtain ⟨m,n,mn⟩ := colA
        have x0 : score (C 0) (act J x) (act Q q) = 0 := sq0
        have s0 : score (C 0) (act J s) (act Q q) = 0 :=
          lineJ s _ (score_linear (C 0) (act Q q)) sq0
        have jn : score (C 1) (act J s) (act N b) ≠ 0 := ii.live
        have ez (k : K) (z : W) : score (C k) (act P s) z = 0 := by simp [kill,score]
        rw [updateLeft P J m n s mn,ez,zero_add] at jn
        rw [updateLeft P J m n s mn,ez,zero_add] at s0
        have zero := (mul_eq_zero.mp s0).resolve_right (mul_ne_zero_iff.mp jn).2
        rw [updateLeft P J m n x mn,zero,zero_mul,add_zero] at x0
        have lin := common (score_linear (C 0) (act Q q)) b1.left sq0 x0 oo.live
        exact nc (lin.rev np _ (score_linear (C 1) (act Q c)) pc)
      have es : score (C 0) (act E s) q ≠ 0 := by
        intro k
        exact b0.live (span_two s p _ _ (score_linear (C 1) (act Q c)) (act_linear (C 0) q E)
          nc pc np k (by simp [ep,score]) x)
      have zero (k : K) : score (C k) s (act Q b) = 0 := by
        have z : score (C k) p (act Q b) = 0 :=
          (((lineP s).rev ns).trans (lineP x)) _ (score_linear (C k) (act Q b)) (id' k)
        exact span_two (act E s) p _ _ (score_linear (C 0) q) (score_linear (C k) (act Q b))
          es (bD 0) np (io' k) z s
      have nb : pure C 1 s (act N b) := scoreAlong ii ((lineJ s).rev ii.left) b1.left
      have n1 := nb.live
      have n0 := nb.off (by decide : (1:K) ≠ 0)
      rw [rank_change Q N α β colB,zero,zero_add] at n1 n0
      have az := (mul_eq_zero.mp n0).resolve_right (mul_ne_zero_iff.mp n1).2
      have y : score (C 0) s (act N y) = 0 := b1.off (by decide)
      rw [rank_change Q N α β colB,az,zero_mul,add_zero] at y
      exact sq y
    have pac : score (C 1) (act P a) (act Q c) ≠ 0 :=
      fun h => nc (paLine.rev pa _ (score_linear (C 1) (act Q c)) h)
    have bqall (k : K) (z : V) : score (C k) z (act B q) = 0 :=
      span_two (act P a) (act P p) _ _ (score_linear (C 1) (act Q c)) (score_linear (C k) (act B q))
        pac (bd 1) ppn (ob k) (db k) z
    have ec (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z ε = 0 := by
      have zq := span_two (act T a) (act T p) _ _ (score_linear (C 0) (act Z q))
        (score_linear (C k) (act Z q)) oz.live (dz 0) bu.left (oz.off hk) (dz k) z
      have zz : score (C 0) (act T a) (act Z q) ≠ 0 := oz.live
      change score (C k) z (act Z q) = 0 at zq
      rw [rank_change B Z ε σ flagZ,bqall,zero_add] at zz zq
      exact (mul_eq_zero.mp zq).resolve_right (mul_ne_zero_iff.mp zz).2
    have tb1 : score (C 1) (act T s) (act B b) ≠ 0 := by
      have j : score (C 1) (act T s) (act Z b) ≠ 0 := iz.live
      rw [rank_change B Z ε σ flagZ,ec 1 (by decide),zero_mul,add_zero] at j
      exact j
    have tb2 : score (C 2) (act T s) (act B b) = 0 := by
      have j : score (C 2) (act T s) (act Z b) = 0 := iz.off (by decide)
      rw [rank_change B Z ε σ flagZ,ec 2 (by decide),zero_mul,add_zero] at j
      exact j
    have qq (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q q) = 0 := by
      rw [← plain]
      exact rq k hk z
    by_cases sp : along p s
    · have h1 : score (C 1) (act T p) (act B b) ≠ 0 :=
        fun e => tb1 (sp _ (act_linear (C 1) (act B b) T) e)
      have h2 : score (C 1) (act P p) (act B b) = 0 :=
        sp.rev b1.left _ (act_linear (C 1) (act B b) P) (ib 1)
      have tc : score (C 1) (act T p) (act B c) = 0 := by
        have j : score (C 1) (act T p) (act Z c) = 0 := bz.off (by decide)
        rw [rank_change B Z ε σ flagZ,ec 1 (by decide),zero_mul,add_zero] at j
        exact j
      have pc := span_two (act T p) (act P p) _ _ (score_linear (C 1) (act B b))
        (score_linear (C 1) (act B c)) h1 h2 ppn tc (bb.off (by decide)) p
      obtain ⟨m,n,l,k,gB⟩ := col2
      apply rankTwo Q B m n l k gB p (act E a) q y c C
      · rw [bqall]
        exact Ne.symm oo.live
      · rw [bqall,qq 1 (by decide)]
      · rw [bqall,qq 2 (by decide)]
      · rw [off 1 (by decide)]
        exact b2.off (by decide)
      · rw [off 2 (by decide)]
        exact b2.live
      · rw [pc]
        exact Ne.symm (fun e => nc (sp _ (score_linear (C 1) (act Q c)) e))
    · have ns : score (C 1) (act P s) (act Q c) ≠ 0 := by
        intro e
        exact pac (span np sp _ (act_linear (C 1) (act Q c) P) (bd 1) e a)
      have pns : act P s ≠ 0 := by
        intro e
        apply ns
        simp [e,score]
      have ppb : score (C 1) (act P p) (act B b) ≠ 0 := by
        intro e
        exact tb1 (span_two (act P s) (act P p) _ _ (score_linear (C 1) (act Q c))
          (score_linear (C 1) (act B b)) ns (bd 1) ppn (ib 1) e (act T s))
      have sb := span_two (act T s) (act P s) _ _ (score_linear (C 1) (act B b))
        (score_linear (C 2) (act B b)) tb1 (ib 1) pns tb2 (ib 2) s
      have sq : score (C 0) s q ≠ 0 :=
        fun e => sp (common (score_linear (C 0) q) np (bD 0) e b0.live)
      have pw : score (C 0) (act P p) (act Q q) ≠ 0 := by
        intro e
        have h := common (score_linear (C 0) (act Q q)) b1.left sq0 e oo.live
        exact nc (h.rev ppn _ (score_linear (C 1) (act Q c)) (bd 1))
      have sd := right.live
      rw [rank_change Q R d r delB,qc2,zero_add] at sd
      exact fiveAlt C s (act P p) q (act Q q) (act B b) d (act Q c)
        (off 1 (by decide)) (off 2 (by decide)) (qq 1 (by decide)) (qq 2 (by decide))
        ppb sb (mul_ne_zero_iff.mp sd).1 nc (bd 1) qc2 sq sq0 pw
  have shared : δ = d := by
    have kill : score (C 1) s d = 0 := by
      have j := right.off (by decide : (2:K) ≠ 1)
      rw [rank_change Q R d r delB,qc1,zero_add] at j
      exact (mul_eq_zero.mp j).resolve_right rc
    obtain ⟨k,hk⟩ := dir
    have eq : δ = d + k • α := by funext i; exact hk i
    have e : eval (C 1) s δ = 0 := update.off (by decide)
    rw [eq,map_add,map_smul,show eval (C 1) s d = 0 from kill,zero_add,smul_eq_mul] at e
    have k0 := (mul_eq_zero.mp e).resolve_right (mul_ne_zero_iff.mp aa).1
    rw [eq,k0,zero_smul,add_zero]
  have ds : pure C 2 s d := by rw [← shared]; exact update
  have flag (i j) : S i j = N i j + d i * ρ j := by rw [← shared]; exact flagB i j
  have qb (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q b) = 0 := by
    have j := span_two (act E g) (act P g) _ _ (score_linear (C 0) (act Q (act S y)))
       (score_linear (C k) (act Q (act S y))) go'.live (gd 0) gb.left (go'.off hk) (gd k) z
    change score (C k) z (act Q (act S y)) = 0 at j
    rw [updateQ Q N S d ρ flag,qd k hk,zero_mul,add_zero] at j
    exact j
  have ps : ¬ along s p := by
    intro e
    have z := (e.rev np).map H
    have no : score (C 1) s (act R b) = 0 := by
      rw [rank_change Q R d r delB,qb 1 (by decide),ds.off (by decide : (2:K) ≠ 1),zero_mul,zero_add]
    exact il.live ((sh.trans z) _ (score_linear (C 1) (act R b)) no)
  have pd : score (C 0) p (act Q q) ≠ 0 :=
    fun e => ps (common (score_linear (C 0) (act Q q)) b1.left sq0 e oo.live)
  have psq : score (C 0) s q ≠ 0 := by
    intro bad
    exact ps (common (score_linear (C 0) q) b1.left bad (bD 0) b0.live)
  have pp : score (C 0) (act P p) (act Q q) ≠ 0 := by
    intro e
    exact pd (span_two a p _ _ (score_linear (C 0) q) (act_linear (C 0) (act Q q) P)
      b0.live (bD 0) np (od 0) e x)
  have tp : along s (act T p) := by
    have qc := right.off (by decide : (2:K) ≠ 1)
    rw [rank_change Q R d r delB,ds.off (by decide : (2:K) ≠ 1),zero_mul,add_zero] at qc
    have z := span_two (act P p) s _ _ (score_linear (C 0) (act Q q)) (score_linear (C 1) (act Q c))
      pp sq0 b1.left (bd 1) qc (act T p)
    have j : score (C 1) (act T p) (act R c) = 0 := bu.off (by decide)
    rw [rank_change Q R d r delB,z,zero_add] at j
    exact common (score_linear (C 1) d) b1.left (ds.off (by decide))
      ((mul_eq_zero.mp j).resolve_right rc) d1
  have rho : dot ρ y ≠ 0 := by
    intro e
    have sb : score (C 0) s (act S b) = 0 := by
      have n : score (C 0) s (act N b) = 0 :=
        (lineJ s).rev ii.left _ (score_linear (C 0) (act N b)) (ii.off (by decide))
      rw [rank_change N S d ρ flag,n,ds.off (by decide : (2:K) ≠ 0),zero_mul,zero_add]
    have nk : ¬ along s (act K' s) := by
      intro hk
      have z := span b1.left ps _ (act_linear (C 0) (act Q q) K')
        (hk _ (score_linear (C 0) (act Q q)) sq0) (sk _ (score_linear (C 0) (act Q q)) sq0) a
      have y : score (C 0) (act K' a) (act S q) ≠ 0 := og.live
      rw [same,sameN] at y
      exact y z
    have f := span b1.left nk _ (score_linear (C 0) (act S b)) sb (ig.off (by decide)) (act K' g)
    have z : score (C 0) (act K' g) (act S (act S y)) ≠ 0 := gg 0
    rw [updateQ S N S d ρ flag,e,mul_zero,add_zero] at z
    exact z f
  -- If P had one-dimensional image, both flagged blank
  -- constraints would make that image vanish on Q q.
  have npa : act P a ≠ 0 := by
    intro pa
    have lineP (z : V) : along p (act P z) := by
      intro f hf hp
      have za : score (C 0) (act P a) (act Q q) = 0 := od 0
      have zf : f (act P a) = 0 := by
        rw [pa]
        simpa using hf 0 0 p p
      exact span_two x a _ _ (act_linear (C 0) (act Q q) P) (linAct P f hf)
        pd za b0.left hp zf z
    have ns : act P s ≠ 0 := by
      intro kill
      obtain ⟨m,n,mn⟩ := colA
      have x0 : score (C 0) (act J x) (act Q q) = 0 := sq0
      have s0 : score (C 0) (act J s) (act Q q) = 0 :=
        lineJ s _ (score_linear (C 0) (act Q q)) sq0
      have jn : score (C 1) (act J s) (act N b) ≠ 0 := ii.live
      have ez (k : K) (z : W) : score (C k) (act P s) z = 0 := by simp [kill,score]
      rw [updateLeft P J m n s mn,ez,zero_add] at jn
      rw [updateLeft P J m n s mn,ez,zero_add] at s0
      have zero := (mul_eq_zero.mp s0).resolve_right (mul_ne_zero_iff.mp jn).2
      rw [updateLeft P J m n x mn,zero,zero_mul,add_zero] at x0
      exact pd x0
    have qs : score (C 0) p (act Q (act S y)) = 0 :=
      (lineP g).rev gb.left _ (score_linear (C 0) (act Q (act S y))) (gd 0)
    have pb : score (C 0) p (act Q (act N y)) = 0 :=
      (lineP s).rev ns _ (score_linear (C 0) (act Q b)) (id' 0)
    rw [updateQ Q N S d ρ flag,pb,zero_add] at qs
    have px := (mul_eq_zero.mp qs).resolve_right rho
    have pr : score (C 0) p (act Q (act R y)) = 0 :=
      (lineP h).rev lb.left _ (score_linear (C 0) (act Q (act R y))) (ld 0)
    rw [updateQ Q Q R d r delB,px,zero_mul,add_zero] at pr
    exact pd pr
  -- The second flagged update now cannot contribute to channel 1.
  have bqall (k : K) (z : V) : score (C k) z (act B q) = 0 :=
    span_two (act P p) (act P a) _ _ (score_linear (C 0) (act Q q)) (score_linear (C k) (act B q))
      pp (od 0) npa (db k) (ob k) z
  have ec (z : V) : score (C 1) z ε = 0 := by
    have zq := span_two (act T a) (act T p) _ _ (score_linear (C 0) (act Z q))
      (score_linear (C 1) (act Z q)) oz.live (dz 0) bu.left (oz.off (by decide)) (dz 1) z
    have zz : score (C 0) (act T a) (act Z q) ≠ 0 := oz.live
    change score (C 1) z (act Z q) = 0 at zq
    rw [rank_change B Z ε σ flagZ,bqall,zero_add] at zz zq
    exact (mul_eq_zero.mp zq).resolve_right (mul_ne_zero_iff.mp zz).2
  have bc (z : V) : score (C 1) z (act B c) = 0 := by
    have j : score (C 1) (act T p) (act Z c) = 0 := bz.off (by decide)
    rw [rank_change B Z ε σ flagZ,ec,zero_mul,add_zero] at j
    have k := tp.rev bu.left _ (score_linear (C 1) (act B c)) j
    exact span_two (act P p) s _ _ (score_linear (C 0) (act Q q)) (score_linear (C 1) (act B c))
      pp sq0 b1.left (bb.off (by decide)) k z
  have qq (k : K) (hk : (0:K) ≠ k) (z : V) : score (C k) z (act Q q) = 0 := by
    rw [← plain]
    exact rq k hk z
  exact five C s t (act P p) q (act Q q) b d (act B c)
    (off 1 (by decide)) (off 2 (by decide)) (qq 1 (by decide)) (qq 2 (by decide))
    b1 bb (ds.off (by decide)) d1 (bc s) (bc t) psq sq0 pp



end ForwardPlane

namespace SharpForward210

open ForwardPlane

def fit (n : ℕ) (A : L → Mat n) (r p : K → ℕ) : Prop :=
  ∃ u v : Vec n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → Vec n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j +
      (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

def run {n : ℕ} (A : L → Mat n) (x : Vec n) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

def Pass (p t : K → ℕ) (n : ℕ) : Prop :=
  ∃ (A : L → Mat 2) (B : L → Mat 4) (x : V) (y : W) (C : Forms),
    fit 2 A ![2,1,0] p ∧ fit 4 B ![0,1,2] t ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ n →
      ∀ k : K, ((∑ i, ∑ j, C k i j * run A x w i * run B y w j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)

/- The proof only needs the zero-rank cuts to be zero and the
   rank-one cut on the right to be at most one. -/
set_option maxHeartbeats 1500000 in
theorem notTwo (p t : K → ℕ) (hp : p 2 = 0) (ht : t 0 = 0) (hc : t 1 ≤ 1) :
    ¬ Pass p t 2 := by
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
    simpa [D,hp] using h'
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
    simpa [D,ht] using h'
  obtain ⟨a1a,a1b,a1h,a1e⟩ := ac 1
  let u' : V := fun i => u i +
    ∑ k : Fin 2, if p 1 ≤ k.val ∧ k.val < 1 then a1h k * a1a k i else 0
  let v' : V := fun j => v j +
    ∑ k : Fin 2, if k.val < p 1 then a1h k * a1b k j else 0
  have flagA : ∀ i j, A (G 1) i j = A (F 1) i j + u' i * v' j := by
    intro i j
    simpa [u',v',G,F] using (a1e i j).2
  obtain ⟨b1a,b1b,b1h,b1e⟩ := bc 1
  let left : ℤ := if t 1 = 0 then b1h 0 else 0
  let right : ℤ := if t 1 = 1 then b1h 0 else 0
  let δ : W := fun i => d i + left * b1a 0 i
  let ρ : W := fun j => r j + right * b1b 0 j
  have flagB : ∀ i j, B (G 1) i j = B (F 1) i j + δ i * ρ j := by
    intro i j
    rcases (show t 1 = 0 ∨ t 1 = 1 by omega) with he | he <;>
      simpa [δ,ρ,left,right,he,G,F,Fin.sum_univ_succ] using (b1e i j).2
  obtain ⟨b2a,b2b,b2h,b2e⟩ := bc 2
  let ε : W := fun i => d i +
    ∑ k : Fin 2, if t 2 ≤ k.val ∧ k.val < 2 then b2h k * b2a k i else 0
  let σ : W := fun j => r j +
    ∑ k : Fin 2, if k.val < t 2 then b2h k * b2b k j else 0
  have flagZ : ∀ i j, B (G 2) i j = B (F 2) i j + ε i * σ j := by
    intro i j
    simpa [ε,σ,G,F] using (b2e i j).2
  have colA : ∀ i j, A (F 1) i j = A D i j + a1a 0 i * a1b 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (a1e i j).1
  have colB : ∀ i j, B (F 1) i j = B D i j + b1a 0 i * b1b 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (b1e i j).1
  have col2 : ∀ i j, B (F 2) i j = B D i j + (b2a 0 i * b2b 0 j + b2a 1 i * b2b 1 j) := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (b2e i j).1
  have one (l : L) (hl : ([(l : L)].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A l) x) (act (B l) y) ≠ 0 ↔ l.2 = true ∨ l.1 = some k :=
    (ok [l] hl (by simp) k).trans (by simp)
  have pair (l j : L) (hl : ([l,j].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A j) (act (A l) x)) (act (B j) (act (B l) y)) ≠ 0 ↔
      (l.2 = true ∨ l.1 = some k) ∧ (j.2 = true ∨ j.1 = some k) :=
    (ok [l,j] hl (by simp) k).trans (by simp)
  refine obstruction C (A D) (A U) (A (F 0)) (A (G 0)) (A (F 1)) (A (G 1))
    (B D) (B U) (B (F 1)) (B (G 1)) (B (F 2)) (B (G 2)) x y u' v'
    d r (b1a 0) (b1b 0) δ ρ ε σ flagA delB colB flagB
    ⟨right,fun _ => rfl⟩ ⟨left,fun _ => rfl⟩ ⟨a1a 0,a1b 0,colA⟩ flagZ
    ⟨b2a 0,b2b 0,b2a 1,b2b 1,col2⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    have h := pair (F 1) D (by decide) k
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := one U (by decide) k
    simpa [F,G,D,U] using h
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
  · intro k
    have h := pair D (F 0) (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (G 0) (by decide) k
    rw [b0g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (F 1) (by decide) k
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (G 1) (by decide) k
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (G 1) (G 1) (by decide) k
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
    have h := pair D (G 2) (by decide) k
    rw [a2g] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 0) (G 2) (by decide) k
    rw [b0,a2g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (G 2) (by decide) k
    rw [a2,a2g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 2) (F 2) (by decide) k
    rw [a2] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (F 0) (by decide) k
    rw [b0] at h
    fin_cases k <;> simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (G 2) (by decide) k
    rw [a2g] at h
    simpa [F,G,D,U] using h
  · intro k
    have h := pair (F 1) (F 2) (by decide) k
    rw [a2] at h
    fin_cases k <;> simpa [F,G,D,U] using h

/- A common length-one witness uses only one active summand at
   each colour and no flag correction terms. All matrices act
   through the first coordinate of the input vector. -/
private def leftStep (e : L) : Mat 2 :=
  let v : V :=
    match e with
    | (none,false) => ![1,0]
    | (none,true) => ![2,1]
    | (some c,false) => if c = 0 then ![0,1] else ![1,0]
    | (some c,true) => if c = 0 then ![1,2] else ![2,1]
  fun i => ![v i,0]

private def rightStep (e : L) : Mat 4 :=
  let v : W :=
    match e with
    | (none,false) => ![1,0,0,0]
    | (none,true) => ![1,1,1,0]
    | (some c,false) => (![![1,0,0,0],![0,1,0,0],![0,0,1,0]] : K → W) c
    | (some c,true) => (![![1,1,1,0],![0,2,1,0],![0,1,2,0]] : K → W) c
  fun i => ![v i,0,0,0]

set_option maxHeartbeats 1500000 in
theorem one (p t : K → ℕ) : Pass p t 1 := by
  refine ⟨leftStep, rightStep, ![1,1], ![1,1,1,0],
    ![![![0,0,0,0],![1,1,1,0]],![![0,1,0,0],![0,0,0,0]],![![0,0,1,0],![0,0,0,0]]],
    ?_, ?_, ?_⟩
  · refine ⟨![1,1], ![1,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨![if c = 0 then ![-1,1] else ![0,0],![0,0]], ![![1,0],![0,0]], (fun _ => 0), ?_⟩
      intro i j
      simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      revert c i j
      decide +kernel
  · refine ⟨![0,1,1,0], ![1,0,0,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨![(![![0,0,0,0],![-1,1,0,0],![-1,0,1,0]] : K → W) c,![0,0,0,0]],
        ![![1,0,0,0],![0,0,0,0]], (fun _ => 0), ?_⟩
      intro i j
      simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      revert c i j
      decide +kernel
  · intro w hw len
    match w with
    | [] => decide +kernel
    | [a] =>
      clear len hw
      revert a
      decide +kernel
    | _ :: _ :: _ => simp at len

/-- Sharp threshold for all 3 × 2 × 1 × 1 × 2 × 3 choices of the two cuts. -/
theorem forward (p t : K → ℕ) (n : ℕ)
    (hp : p 0 ≤ 2 ∧ p 1 ≤ 1 ∧ p 2 = 0)
    (ht : t 0 = 0 ∧ t 1 ≤ 1 ∧ t 2 ≤ 2) :
    Pass p t n ↔ n ≤ 1 := by
  constructor
  · rintro ⟨A,B,x,y,C,hA,hB,ok⟩
    by_contra hn
    exact notTwo p t hp.2.2 ht.1 ht.2.1
      ⟨A,B,x,y,C,hA,hB,fun w hw hl => ok w hw (by omega)⟩
  · intro hn
    obtain ⟨A,B,x,y,C,hA,hB,ok⟩ := one p t
    exact ⟨A,B,x,y,C,hA,hB,fun w hw hl => ok w hw (hl.trans hn)⟩

end SharpForward210

theorem OG.S77083478b902e98f3aa555aa0b54d9bd : let V := fun n : ℕ => Fin n → ℤ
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
  ¬ ∃ (A : L → M 2) (B : L → M 4) (x : V 2) (y : V 4) (C : Fin 3 → Fin 2 → Fin 4 → ℤ), ((fit 2 A ![2,1,0] ![1,1,0] ∧
    fit 4 B ![0,1,2] ![0,1,1] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
      ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ (¬ (x = 0))) := by
  intro V M L fit run
  rintro ⟨A,B,x,y,C,h,_⟩
  exact SharpForward210.notTwo ![1,1,0] ![0,1,1] rfl rfl (by decide)
    ⟨A,B,x,y,C,h⟩
