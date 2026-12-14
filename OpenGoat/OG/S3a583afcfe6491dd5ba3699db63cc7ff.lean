import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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


lemma lineFromDet (z w : V) (nz : z ≠ 0) (h : z 0 * w 1 = z 1 * w 0) : along z w := by
  intro f hf hz
  have eq (i : Fin 2) : z i • w + (0:ℤ) • z = w i • z + (0:ℤ) • z := by
    simp only [zero_smul,add_zero]
    funext j
    fin_cases i <;> fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul] <;>
      first | ring1 | exact h.trans (mul_comm _ _) | exact h.symm.trans (mul_comm _ _)
  by_contra hn
  apply nz
  funext i
  have e := congrArg f (eq i)
  rw [hf,hf,hz] at e
  exact (mul_eq_zero.mp (show z i * f w = 0 by simpa using e)).resolve_right hn

theorem singular (P : M) (u v : V) (n : act P u ≠ 0) (h : Matrix.det P = 0) :
    along (act P u) (act P v) := by
  apply lineFromDet _ _ n
  apply sub_eq_zero.mp
  have hP : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by
    let R : Matrix (Fin 2) (Fin 2) ℤ := P
    have hR : R.det = 0 := h
    rw [Matrix.det_fin_two] at hR
    exact hR
  calc
    _ = (P 0 0 * P 1 1 - P 0 1 * P 1 0) * (u 0 * v 1 - u 1 * v 0) := by
      simp only [act,Fin.sum_univ_two]
      ring
    _ = 0 := by rw [hP,zero_mul]

end ForwardPlane
open ForwardPlane

theorem OG.S3a583afcfe6491dd5ba3699db63cc7ff : let V := fun n : ℕ => Fin n → ℤ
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
¬ ∃ (A : L → M 2) (B : L → M 4) (x : V 2) (y : V 4) (C : Fin 3 → Fin 2 → Fin 4 → ℤ), ((fit 2 A ![1,0,0] ![1,0,0] ∧
  fit 4 B ![1,2,2] ![1,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ (¬ (Matrix.det (A (none,false)) ≠ 0))) := by
  intro V M Letters fit run
  rintro ⟨A,B,x,y,C,⟨hA,hB,ok⟩,det⟩
  obtain ⟨u,v,delA,ac⟩ := hA
  obtain ⟨d,r,delB,bc⟩ := hB
  have a1 : A (F 1) = A D := by
    obtain ⟨a,b,h,e⟩ := ac 1
    funext i j
    simpa [F,D] using (e i j).1
  have a2 : A (F 2) = A D := by
    obtain ⟨a,b,h,e⟩ := ac 2
    funext i j
    simpa [F,D] using (e i j).1
  have pair (l j : L) (hl : ([l,j].filter fun e => e.1.isNone).length ≤ 1) (k : K) :
      score (C k) (act (A j) (act (A l) x)) (act (B l) (act (B j) y)) ≠ 0 ↔
      (l.2 = true ∨ l.1 = some k) ∧ (j.2 = true ∨ j.1 = some k) :=
    (ok [l,j] hl (by simp) k).trans (by simp)
  let pp := act (A D) (act (A D) x)
  let pt := act (A D) (act (A U) x)
  have nn : pp ≠ 0 := by
    have e := pair (F 1) (F 1) (by decide) 1
    rw [a1] at e
    have j : score (C 1) pp (act (B (F 1)) (act (B (F 1)) y)) ≠ 0 := e.mpr (by simp)
    intro h
    apply j
    simp [h,score]
  have line : along pp pt :=
    singular (A D) (act (A D) x) (act (A U) x) nn (not_not.mp det)
  have output (c : K) (hc : A (F c) = A D) : pure C c pt d := by
    have eq (k : K) : score (C k) pt (act (B U) (act (B (F c)) y)) =
        score (C k) pt d * dot r (act (B (F c)) y) := by
      have j := pair D (F c) (by simp [D,F]) k
      rw [hc] at j
      have z : score (C k) pp (act (B D) (act (B (F c)) y)) = 0 := by
        by_contra bad
        exact (by simp : ¬ (D.2 = true ∨ D.1 = some k)) (j.mp bad).1
      rw [rank_change (B D) (B U) d r delB,line _ (score_linear (C k) _) z,zero_add]
      rfl
    have live (k : K) : score (C k) pt d * dot r (act (B (F c)) y) ≠ 0 ↔ c = k := by
      have j := pair U (F c) (by simp [U,F]) k
      rw [hc] at j
      rw [← eq]
      simpa [F,U,pt] using j
    have nz := (mul_ne_zero_iff.mp ((live c).mpr rfl)).2
    intro k
    rw [← live k]
    exact ⟨fun h => mul_ne_zero h nz,fun h => (mul_ne_zero_iff.mp h).1⟩
  exact (output 1 a1).live ((output 2 a2).off (by decide))
