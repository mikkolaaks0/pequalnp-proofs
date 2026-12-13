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

/-! # Two-letter tests suffice for all thirteen mixed layouts

Theorem allMixed uses the two forward readers and arbitrary integer
bilinear scores. Every kept colour and the deleted blank differ
from the kept blank by one outer product on each side.

In the singular case two pure states with a common right direction
would force the missing score to vanish. The proof of sharedKernel
uses the singletons, the repeated and mixed pairs of colours and
the two-letter tests ending in a deleted blank. This removes the
length-three tests from the mixed case of WidthTwo116.lean.

Theorem mixed_thirteen applies this result to the given rank tables.
-/

/- Elementary two-dimensional linear algebra over the integers. -/
namespace TwoLetters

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

end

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

def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private theorem eq_single {A : L → M} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 1) : Step (A D) (A (F c)) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  refine ⟨a 0,b 0,fun i j => ?_⟩
  simpa [h,F,D,Fin.sum_univ_two] using (hb i j).1

def table (z : ℕ) (l : List ℕ) (c : K) : ℕ := l.getD ((z / 10^c.val) % 10) 0
def leftRank (z : ℕ) := table z [2,2,2,1,1,1,1,0,0,0]
def rightRank (z : ℕ) := table z [0,0,0,1,1,1,1,2,2,2]
def leftOrder (z : ℕ) := table z [2,1,0,1,1,0,0,0,0,0]
def rightOrder (z : ℕ) := table z [0,0,0,1,0,1,0,2,1,0]

def shortFit (z : ℕ) : Prop :=
  ∃ (A B : Reader) (x y : V) (C : Family),
    fit A (leftRank z) (leftOrder z) ∧ fit B (rightRank z) (rightOrder z) ∧
    good A B x y C

def remaining : List ℕ := [333,644,543,664,444,643,663,443,633,654,544,433,666]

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

theorem mixed_thirteen (z : ℕ) (hz : z ∈ remaining) : ¬ shortFit z := by
  intro valid
  have ranks := restRanks z hz
  obtain ⟨A,B,x,y,C,hA,hB,ok⟩ := valid
  have sa (i : K) := eq_single hA i (ranks i).1
  have sb (i : K) := eq_single hB i (ranks i).2
  obtain ⟨u,v,sw,_⟩ := hA
  obtain ⟨s,t,tw,_⟩ := hB
  exact allMixed A B x y ok sa sb ⟨u,v,sw⟩ ⟨s,t,tw⟩

end TwoLetters
