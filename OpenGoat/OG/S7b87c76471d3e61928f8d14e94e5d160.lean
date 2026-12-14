import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

/- The two-dimensional reader sees the word in order, and the other
   reader sees it in reverse. The latter identifies colour 0 with
   the blank, including when flagged. -/
namespace Opposite

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev V := Fin 2 → ℤ
abbrev W (n : ℕ) := Fin n → ℤ
abbrev EndV := V →ₗ[ℤ] V
abbrev EndW (n : ℕ) := W n →ₗ[ℤ] W n
abbrev Test := V →ₗ[ℤ] ℤ
abbrev Out (n : ℕ) := K → W n →ₗ[ℤ] Test
abbrev F (i : K) : L := (some i,false)
abbrev G (i : K) : L := (some i,true)
abbrev D : L := (none,false)
abbrev U : L := (none,true)
def good (w : List L) (k : K) : Prop := ∀ e ∈ w, e.2 = true ∨ e.1 = some k
def go (A : L → EndV) (x : V) (w : List L) := w.foldl (fun z e => A e z) x
variable {n : ℕ}
def back (B : L → EndW n) (y : W n) (w : List L) := w.foldr (fun e z => B e z) y
def Works (A : L → EndV) (B : L → EndW n) (x : V) (y : W n) (C : Out n) :=
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 6 →
  ∀ k : K, C k (back B y w) (go A x w) ≠ 0 ↔ good w k

def Along (x z : V) : Prop := ∀ f : Test, f x = 0 → f z = 0
def Small (J : EndV) : Prop := ∀ x : V, J x ≠ 0 → ∀ z : V, Along (J x) (J z)

structure ShapeB (B : L → EndW n) (u : W n) (v : W n →ₗ[ℤ] ℤ) : Prop where
  blank : B D = B (F 0)
  flag : B U = B (G 0)
  step : ∀ s, B (G 0) s = B (F 0) s + v s • u
  colour : ∀ i, i ≠ (0 : K) → ∃ (a : W n) (b : W n →ₗ[ℤ] ℤ),
    ∀ s, B (F i) s = B (F 0) s + b s • a
  swap : ∀ i, i ≠ (0 : K) →
    (∃ d : W n →ₗ[ℤ] ℤ, ∀ s, B (G i) s = B (F i) s + d s • u) ∨
    (∃ a : W n, ∀ s, B (G i) s = B (F i) s + v s • a)

/- In the one-dimensional case we use the letter H as the final
   letter of every test. On a prefix accepted by some target, the
   forward state after H is nonzero and lies on one fixed line. -/
namespace CollapseProof

private def probe (C : Out n) (z : V) (k : K) : W n →ₗ[ℤ] ℤ where
  toFun := fun b => C k b z
  map_add' := by intro b c; simp
  map_smul' := by
    intro r b
    change C k (r • b) z = r • C k b z
    rw [map_smul, LinearMap.smul_apply]

private structure Marks (B : L → EndW n) (s : W n) (d : K → W n →ₗ[ℤ] ℤ) : Prop where
  keep : ∀ i c, d c (B (F i) s) ≠ 0 ↔ i = c
  flag : ∀ i c, d c (B (G i) s) ≠ 0
  twice : ∀ i c, d c (B (F i) (B (F i) s)) ≠ 0 ↔ i = c
  outer : ∀ i j c, d c (B (G i) (B (F j) s)) ≠ 0 ↔ j = c
  inner : ∀ i j c, d c (B (F i) (B (G j) s)) ≠ 0 ↔ i = c

/- If a second colour has the same change direction as the blank,
   the tests for that colour and the third one cannot be separated. -/
private theorem sharedDirection {B : L → EndW n} {s u : W n}
    {d : K → W n →ₗ[ℤ] ℤ} {v : W n →ₗ[ℤ] ℤ}
    (m : Marks B s d) (blank : ∀ z, B (G 0) z = B (F 0) z + v z • u)
    (j k : K) (hj : j ≠ 0) (hk : k ≠ 0) (ne : j ≠ k)
    (other : ∃ t : W n →ₗ[ℤ] ℤ, ∀ z, B (G j) z = B (F j) z + t z • u) :
    False := by
  obtain ⟨t,shift⟩ := other
  have off : d k (B (F 0) s) = 0 := by
    by_contra hn
    exact hk ((m.keep 0 k).mp hn).symm
  have on := m.flag 0 k
  rw [blank, map_add, map_smul, smul_eq_mul, off, zero_add] at on
  obtain ⟨vs,uk⟩ := mul_ne_zero_iff.mp on
  have van (c : K) (hc : c ≠ 0) : d c (B (F 0) (B (F j) s)) = 0 := by
    have e : d c (B (F 0) (B (F 0) s)) = 0 := by
      by_contra hn
      exact hc ((m.twice 0 c).mp hn).symm
    have z (i : K) : d c (B (F 0) (B (G i) s)) = 0 := by
      by_contra hn
      exact hc ((m.inner 0 i c).mp hn).symm
    have first := z 0
    simp only [blank, map_add, map_smul, smul_eq_mul, e, zero_add] at first
    have kill := (mul_eq_zero.mp first).resolve_left vs
    have later := z j
    simpa only [shift, map_add, map_smul, smul_eq_mul, kill, mul_zero, add_zero] using later
  have hit (c : K) (hc : c ≠ 0) : v (B (F j) s) * d c u ≠ 0 ↔ j = c := by
    have e := m.outer 0 j c
    rw [blank, map_add, map_smul, smul_eq_mul, van c hc, zero_add] at e
    exact e
  have nz := (mul_ne_zero_iff.mp ((hit j hj).mpr rfl)).1
  exact ne ((hit k hk).mp (mul_ne_zero nz uk))

/- If all changes share their input functional, every kept
   single-colour state is in its kernel. The second reader then
   cannot tell the two modes apart on that state. -/
private theorem sharedRow {B : L → EndW n} {s : W n}
    {d : K → W n →ₗ[ℤ] ℤ} {v : W n →ₗ[ℤ] ℤ}
    (m : Marks B s d)
    (steps : ∀ i, ∃ a : W n, ∀ z, B (G i) z = B (F i) z + v z • a)
    (i j : K) : d j (B (F i) (B (F j) s)) ≠ 0 := by
  obtain ⟨k,ne⟩ : ∃ k : K, j ≠ k := by
    by_cases h : j = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,h⟩
  obtain ⟨a,step⟩ := steps j
  have off : d k (B (F j) s) = 0 := by
    by_contra hn
    exact ne ((m.keep j k).mp hn)
  have on := m.flag j k
  rw [step, map_add, map_smul, smul_eq_mul, off, zero_add] at on
  have e : d k (B (F j) (B (F j) s)) = 0 := by
    by_contra hn
    exact ne ((m.twice j k).mp hn)
  have z : d k (B (G j) (B (F j) s)) = 0 := by
    by_contra hn
    exact ne ((m.outer j j k).mp hn)
  rw [step, map_add, map_smul, smul_eq_mul, e, zero_add] at z
  have kill := (mul_eq_zero.mp z).resolve_right (mul_ne_zero_iff.mp on).2
  obtain ⟨b,step'⟩ := steps i
  have yes := (m.outer i j j).mpr rfl
  rw [step', kill, zero_smul, add_zero] at yes
  exact yes

/- Three independent tests cannot be supported in the plane.
   Use the determinant identity over the integers directly. -/
private theorem noDiagonal (p : K → V) (f : K → Test)
    (diag : ∀ i, f i (p i) ≠ 0)
    (off : ∀ i j, i ≠ j → f j (p i) = 0) : False := by
  let det := fun a b : V => a 0*b 1 - a 1*b 0
  have rel : det (p 0) (p 1) • p 2 =
      det (p 2) (p 1) • p 0 + det (p 0) (p 2) • p 1 := by
    funext i
    fin_cases i <;> simp [det] <;> ring
  have e := congrArg (f 2) rel
  simp only [map_add, map_smul, smul_eq_mul, off 0 2 (by decide), off 1 2 (by decide),
    mul_zero, add_zero] at e
  have pair : p 0 0 * p 1 1 = p 0 1 * p 1 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (diag 2))
  have z : p 1 = 0 := by
    funext i
    have dep : p 1 i • p 0 = p 0 i • p 1 := by
      funext j
      fin_cases i <;> fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
        first | ring1 | exact (mul_comm _ _).trans pair | exact (mul_comm _ _).trans pair.symm
    have eq := congrArg (f 0) dep
    rw [map_smul, map_smul, smul_eq_mul, off 1 0 (by decide), smul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (diag 0)
  exact diag 1 (by rw [z,map_zero])

end CollapseProof

open CollapseProof

theorem collapse {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} (s : ShapeB B u v) (ok : Works A B x y C)
    (H : L) (which : H = U ∨ H = G 0) (sm : Small (A H)) : False := by
  have flagH : H.2 = true := by rcases which with rfl | rfl <;> rfl
  have terminal (q : List L) (hf : (q.filter fun e => e.1.isNone) = [])
      (hl : q.length ≤ 2) (k : K) :
      C k (back B (B H y) q) (A H (go A x q)) ≠ 0 ↔ good q k := by
    have goodH : good (q ++ [H]) k ↔ good q k := by
      constructor
      · intro h e he
        exact h e (List.mem_append.mpr (Or.inl he))
      · intro h e he
        rcases List.mem_append.mp he with hm | hm
        · exact h e hm
        · rw [List.mem_singleton] at hm
          subst e
          exact Or.inl flagH
    have clean : ((q ++ [H]).filter fun e => e.1.isNone).length ≤ 1 := by
      rw [List.filter_append, hf, List.nil_append]
      rcases which with rfl | rfl <;> decide
    have len : (q ++ [H]).length ≤ 6 := by
      rw [List.length_append]
      exact Nat.succ_le_succ (Nat.le_trans hl (by decide : 2 ≤ 5))
    have h := ok (q ++ [H]) clean len k
    rw [goodH] at h
    simpa only [go,back,List.foldl_append,List.foldr_append,
      List.foldl_cons,List.foldl_nil,List.foldr_cons,List.foldr_nil] using h
  have nx : A H x ≠ 0 := by
    have live : C 0 (B H y) (A H x) ≠ 0 :=
      (terminal [] rfl (by decide) 0).mpr (by simp [good])
    intro h
    exact live (by rw [h,map_zero])
  let d := probe C (A H x)
  have readTest (q : List L) (hf : (q.filter fun e => e.1.isNone) = [])
      (hl : q.length ≤ 2) (r : K) (hr : good q r) (k : K) :
      d k (back B (B H y) q) ≠ 0 ↔ good q k := by
    have nz : A H (go A x q) ≠ 0 := by
      intro h
      exact (terminal q hf hl r).mpr hr (by rw [h,map_zero])
    change C k (back B (B H y) q) (A H x) ≠ 0 ↔ good q k
    rw [← terminal q hf hl k]
    exact ⟨fun h z => h (sm _ nz x _ z), fun h z => h (sm _ nx _ _ z)⟩
  have m : Marks B (B H y) d := by
    constructor
    · intro i k
      simpa [back,good,F] using readTest [F i] rfl (by simp) i (by simp [good,F]) k
    · intro i k
      exact (readTest [G i] rfl (by simp) i (by simp [good,G]) k).mpr (by simp [good,G])
    · intro i k
      simpa [back,good,F] using readTest [F i,F i] rfl (by simp) i (by simp [good,F]) k
    · intro i j k
      simpa [back,good,F,G] using readTest [G i,F j] rfl (by simp) j (by simp [good,F,G]) k
    · intro i j k
      simpa [back,good,F,G] using readTest [F i,G j] rfl (by simp) i (by simp [good,F,G]) k
  rcases s.swap 1 (by decide) with left1 | right1
  · exact sharedDirection m s.step 1 2 (by decide) (by decide) (by decide) left1
  rcases s.swap 2 (by decide) with left2 | right2
  · exact sharedDirection m s.step 2 1 (by decide) (by decide) (by decide) left2
  have steps : ∀ i, ∃ a : W n, ∀ z, B (G i) z = B (F i) z + v z • a := by
    intro i
    fin_cases i
    · exact ⟨u,s.step⟩
    · exact right1
    · exact right2
  let f (j : K) : Test :=
    (C j (B (F j) (B (F j) (B H y)))).comp ((A H).comp (A (F j)))
  apply noDiagonal (fun i => A (F i) x) f
  · intro j
    exact (terminal [F j,F j] rfl (by simp) j).mpr (by simp [good,F])
  · intro i j ne
    have disappear : A H (A (F j) (A (F i) x)) = 0 := by
      by_contra hn
      have live : C j (B (F i) (B (F j) (B H y))) (A H x) ≠ 0 := sharedRow m steps i j
      have goodij := (terminal [F i,F j] rfl (by simp) j).mp
        (fun z => live (sm _ hn x _ z))
      exact ne (Option.some.inj ((goodij (F i) (by simp)).resolve_left (by simp)))
    change C j (B (F j) (B (F j) (B H y))) (A H (A (F j) (A (F i) x))) = 0
    rw [disappear,map_zero]

/- The elementary facts below use integer linear tests instead of
   division by a coordinate. This also covers non-primitive vectors. -/
theorem plane {p q : V} {f g : Test} (fp : f p ≠ 0) (fq : f q = 0)
    (nq : q ≠ 0) (gp : g p = 0) (gq : g q = 0) (z : V) : g z = 0 := by
  let d := p 0 * q 1 - p 1 * q 0
  have nz : d ≠ 0 := by
    intro he
    have pair : p 0 * q 1 = p 1 * q 0 := sub_eq_zero.mp he
    apply nq
    funext i
    have e : q i • p = p i • q := by
      funext j
      fin_cases i <;> fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul] <;>
        first | ring1 | exact (mul_comm _ _).trans pair | exact (mul_comm _ _).trans pair.symm
    have a := congrArg f e
    simp only [map_smul,smul_eq_mul,fq,mul_zero] at a
    exact (mul_eq_zero.mp a).resolve_right fp
  have comb : d • z =
      (z 0*q 1-z 1*q 0) • p + (p 0*z 1-p 1*z 0) • q := by
    funext i
    fin_cases i <;> simp [d] <;> ring
  have h := congrArg g comb
  simp only [map_smul,map_add,smul_eq_mul,gp,gq,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left nz

theorem separate {x : V} (nx : x ≠ 0) : ∃ f : Test, f x ≠ 0 := by
  by_contra! h
  apply nx
  funext i
  exact h (LinearMap.proj i)

theorem Along.map {x y : V} (h : Along x y) (a : EndV) : Along (a x) (a y) :=
  fun f hf => h (f.comp a) hf

theorem Along.symm {x y : V} (h : Along x y) (ny : y ≠ 0) : Along y x := by
  intro f hf
  by_contra nf
  obtain ⟨g, ng⟩ := separate ny
  let t : Test := f x • g - g x • f
  have a : t x = 0 := by simp [t,mul_comm]
  have b := h t a
  simp only [t,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hf,mul_zero,sub_zero] at b
  exact ng ((mul_eq_zero.mp b).resolve_left nf)

theorem sameKer {x y : V} {f : Test} {p : V} (fp : f p ≠ 0)
    (hx : x ≠ 0) (ex : f x = 0) (ey : f y = 0) : Along x y := by
  intro g eg
  by_contra n
  exact fp (plane n eg hx ey ex p)

theorem small_of_ker {a : EndV} {z : V} (nz : z ≠ 0) (ez : a z = 0) : Small a := by
  intro x nx y f ef
  obtain ⟨g, ng⟩ := separate nx
  have ge : (g.comp a) z = 0 := by simp [ez]
  have fe : (f.comp a) z = 0 := by simp [ez]
  exact plane (f := g.comp a) (g := f.comp a) (p := x) ng ge nz ef fe y

theorem liveV {x : V} {f : Test} (hf : f x ≠ 0) : x ≠ 0 := by
  intro h
  exact hf (by rw [h,map_zero])

theorem image_ne {x : V} {a : EndV} (na : ¬Small a) (nx : x ≠ 0) : a x ≠ 0 :=
  fun h => na (small_of_ker nx h)

theorem dirRank {x y : V} {a b : ℤ} (e : a • x = y) (na : a ≠ 0)
    (s : V) (hs : s = b • x) : Along y s := by
  intro f hf
  rw [← e,map_smul,smul_eq_mul] at hf
  rw [hs,map_smul,(mul_eq_zero.mp hf).resolve_left na,smul_zero]

theorem rankOne {T : EndV} {a : V} {b : Test} (h : ∀ z, T z = b z • a) :
    Small T := by
  intro x nx y
  have nb : b x ≠ 0 := by
    intro e
    exact nx (by rw [h,e,zero_smul])
  exact dirRank (h x).symm nb _ (h y)

theorem line_of_zero {x y : V} (h : Along x y) (hx : x = 0) : y = 0 := by
  funext i
  exact h (LinearMap.proj i) (by rw [hx,map_zero])

def Checks (A : L → EndV) (B : L → EndW n) (x : V) (y : W n) (C : Out n) :=
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
  ∀ k : K, C k (back B y w) (go A x w) ≠ 0 ↔ good w k

section
variable {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n}

def shift (C : Out n) (W₀ : EndW n) : Out n := fun k => (C k).comp W₀

theorem Works.short (ok : Works A B x y C) : Checks A B x y C :=
  fun w hw hl => ok w hw (by omega)

theorem Works.next (ok : Works A B x y C) :
    Checks A B (A (G 0) x) y (shift C (B (G 0))) := by
  intro w hw hl k
  have t := ok (G 0 :: w) (by simpa [G] using hw) (by simp; omega) k
  simpa [go,back,good,G,shift] using t

theorem Checks.single (ok : Checks A B x y C) (i k : K) :
    C k (B (F i) y) (A (F i) x) ≠ 0 ↔ i = k := by
  simpa [go,back,good,F] using ok [F i] (by simp [F]) (by simp) k

theorem Checks.duo (ok : Checks A B x y C) (i k : K) :
    C k (B (F i) (B (F i) y)) (A (F i) (A (F i) x)) ≠ 0 ↔ i = k := by
  simpa [go,back,good,F] using ok [F i,F i] (by simp [F]) (by simp) k

theorem Checks.alive (ok : Checks A B x y C) (i : K) : A (F i) x ≠ 0 :=
  liveV ((ok.single i i).mpr rfl)

theorem Checks.start (ok : Checks A B x y C) : x ≠ 0 := by
  intro h
  exact ok.alive 0 (by rw [h,map_zero])

inductive Probe : List L → Prop where
  | nil : Probe []
  | one (i : K) (hi : i ≠ 0) : Probe [F i]
  | two (i : K) (hi : i ≠ 0) : Probe [F i, F i]

theorem Probe.length {q : List L} (hq : Probe q) : q.length ≤ 2 := by
  cases hq <;> simp

theorem Probe.noBlank {q : List L} (hq : Probe q) :
    q.filter (fun e => e.1.isNone) = [] := by
  cases hq <;> simp [F]

theorem Probe.has {q : List L} (hq : Probe q) : ∃ k : K, k ≠ 0 ∧ good q k := by
  cases hq with
  | nil => exact ⟨1,by decide,by simp [good]⟩
  | one i hi => exact ⟨i,hi,by simp [good,F]⟩
  | two i hi => exact ⟨i,hi,by simp [good,F]⟩

theorem Probe.reject {q : List L} (hq : Probe q) (k : K) (hk : k ≠ 0 ∨ q ≠ []) :
    ¬ (0 = k ∧ good q k) := by
  rintro ⟨rfl,h⟩
  cases hq with
  | nil => simp at hk
  | one i hi => exact hi (by simpa [good,F] using h)
  | two i hi => exact hi (by simpa [good,F] using h)

def runL (A : L → EndV) (q : List L) : EndV :=
  q.foldr (fun e t => t.comp (A e)) LinearMap.id

theorem go_eq (A : L → EndV) (q : List L) (x : V) : go A x q = runL A q x := by
  induction q generalizing x with
  | nil => rfl
  | cons a q ih => exact ih (A a x)

def RayTests (A : L → EndV) (h : V) (g : K → Test) :=
  ∀ q : List L, Probe q → ∀ k : K, k ≠ 0 → (g k (go A h q) ≠ 0 ↔ good q k)

theorem strip {q : List L} (hq : Probe q) (f : K → ℤ) (b : ℤ)
    (test : ∀ k : K, k ≠ 0 → (b * f k ≠ 0 ↔ good q k)) :
    ∀ k : K, k ≠ 0 → (f k ≠ 0 ↔ good q k) := by
  obtain ⟨j,hj,hg⟩ := hq.has
  have nb : b ≠ 0 := (left_ne_zero_of_mul ((test j hj).mpr hg))
  intro k hk
  rw [← test k hk]
  exact ⟨mul_ne_zero nb,right_ne_zero_of_mul⟩

theorem twoOthers (i : K) : ∃ j : K, j ≠ 0 ∧ i ≠ j := by
  fin_cases i
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨2,by decide,by decide⟩
  · exact ⟨1,by decide,by decide⟩

variable {h : V} {g : K → Test}

theorem RayTests.head (t : RayTests A h g) (k : K) (hk : k ≠ 0) : g k h ≠ 0 :=
  (t [] .nil k hk).mpr (by simp [good])

theorem RayTests.entry (t : RayTests A h g) {i : K} (hi : i ≠ 0)
    {k : K} (hk : k ≠ 0) : g k (A (F i) h) ≠ 0 ↔ i = k := by
  simpa [go,good,F] using t _ (.one i hi) k hk

theorem RayTests.zero (t : RayTests A h g) {i : K} (hi : i ≠ 0)
    {k : K} (hk : k ≠ 0) (ne : i ≠ k) (z : V) : g k (A (F i) z) = 0 := by
  have n : A (F i) h ≠ 0 := liveV ((t.entry hi hi).mpr rfl)
  have e : g k (A (F i) h) = 0 := by
    by_contra hn
    exact ne ((t.entry hi hk).mp hn)
  have d : g k (A (F i) (A (F i) h)) = 0 := by
    by_contra hn
    exact ne (by simpa [good,F] using (t _ (.two i hi) k hk).mp hn)
  exact plane (g := (g k).comp (A (F i))) (t.head k hk) e n e d z

theorem RayTests.small (t : RayTests A h g) {i : K} (hi : i ≠ 0) :
    Small (A (F i)) := by
  intro z nz w
  obtain ⟨k,hk,hik⟩ := twoOthers i
  exact sameKer (t.head k hk) nz (t.zero hi hk hik z) (t.zero hi hk hik w)

theorem RayTests.diag (t : RayTests A h g) {i : K} (hi : i ≠ 0)
    {z : V} (nz : A (F i) z ≠ 0) : g i (A (F i) z) ≠ 0 := by
  intro e
  exact ((t.entry hi hi).mpr rfl) (t.small hi z nz h (g i) e)

theorem RayTests.basis (t : RayTests A h g) {z : V}
    (nz : ∀ i : K, i ≠ 0 → A (F i) z ≠ 0) (f : Test)
    (e : ∀ i : K, i ≠ 0 → f (A (F i) z) = 0) (w : V) : f w = 0 :=
  plane (t.diag (i := 1) (by decide) (nz 1 (by decide)))
    (t.zero (i := 2) (k := 1) (by decide) (by decide) (by decide) z)
    (nz 2 (by decide)) (e 1 (by decide)) (e 2 (by decide)) w

theorem RayTests.detect (t : RayTests A h g) {z : V}
    (e : ∀ i : K, i ≠ 0 → g i z = 0) : z = 0 := by
  by_contra nz
  have nh : A (F 1) h ≠ 0 := liveV ((t.entry (i := 1) (by decide) (k := 1) (by decide)).mpr rfl)
  have d := sameKer (t.head 2 (by decide)) nz (e 2 (by decide))
    (t.zero (i := 1) (k := 2) (by decide) (by decide) (by decide) h)
  exact t.diag (i := 1) (by decide) nh (d (g 1) (e 1 (by decide)))

/- Apply the same rank-one colour update twice. The second application
   forces its scalar to be nonzero. Its coefficient in target zero
   therefore vanishes already on the first application. -/
theorem removeColour (s : ShapeB B u v) (ok : Checks A B x y C)
    (t : RayTests A h g) {i : K} (hi : i ≠ 0)
    (clear : ∀ k : K, ∀ z : V, C k (B (F 0) (B (F i) y)) (A (F i) z) = 0) :
    C 0 (B (F 0) y) (A (F i) x) = 0 := by
  obtain ⟨a,b,step⟩ := s.colour i hi
  have pos := (ok.duo i i).mpr rfl
  have neg : C 0 (B (F i) (B (F i) y)) (A (F i) (A (F i) x)) = 0 := by
    by_contra hn
    exact hi ((ok.duo i 0).mp hn)
  have nx := liveV pos
  rw [step (B (F i) y),map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,clear,zero_add] at pos neg
  have na := (mul_eq_zero.mp neg).resolve_left (left_ne_zero_of_mul pos)
  have ea := t.small hi _ nx x (C 0 a) na
  have z : C 0 (B (F i) y) (A (F i) x) = 0 := by
    by_contra hn
    exact hi ((ok.single i 0).mp hn)
  simpa only [step y,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    ea,smul_zero,add_zero] using z

theorem finish (ok : Checks A B x y C) (t : RayTests A h g)
    (van : ∀ i : K, i ≠ 0 → C 0 (B (F 0) y) (A (F i) x) = 0) : False :=
  (ok.single 0 0).mpr rfl (t.basis (z := x) (fun i _ => ok.alive i)
    (C 0 (B (F 0) y)) van (A (F 0) x))

theorem reject0 (ok : Checks A B x y C) {q : List L} (hq : Probe q)
    (k : K) (hk : k ≠ 0 ∨ q ≠ []) :
    C k (B (F 0) (back B y q)) (go A (A (F 0) x) q) = 0 := by
  have t := ok (F 0 :: q) (by simp [F,hq.noBlank]) (by
    have := hq.length
    simp
    omega) k
  by_contra hn
  have e := t.mp hn
  exact hq.reject k hk (by simpa [good,F] using e)

theorem switchTests (s : ShapeB B u v) (b : V)
    (z : ∀ q : List L, Probe q → ∀ k : K, k ≠ 0 →
      C k (B (F 0) (back B y q)) (go A b q) = 0)
    (w : ∀ q : List L, Probe q → ∀ k : K, k ≠ 0 →
      (C k (B (G 0) (back B y q)) (go A b q) ≠ 0 ↔ good q k)) :
    RayTests A b (fun k => C k u) := by
  intro q hq
  apply strip hq (fun k => C k u (go A b q)) (v (back B y q))
  intro k hk
  have e := w q hq k hk
  rw [s.step,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,z q hq k hk,zero_add] at e
  exact e

theorem freeBlank (s : ShapeB B u v) (ok : Checks A B x y C)
    (nx : A D x ≠ 0) : False := by
  have pos := (ok.single 0 0).mpr rfl
  have off : C 0 (B (F 0) y) (A D x) = 0 := by
    by_contra hn
    rw [← s.blank] at hn
    have e := (ok [D] (by decide) (by decide) 0).mp hn
    simp [good,D] at e
  have gone (q : List L) (hq : Probe q) (k : K) (hk : k ≠ 0 ∨ q ≠ []) (z : V) :
      C k (B (F 0) (back B y q)) (go A z q) = 0 := by
    have ed : C k (B (F 0) (back B y q)) (go A (A D x) q) = 0 := by
      by_contra hn
      rw [← s.blank] at hn
      have hh := hq.length
      have e := (ok (D :: q) (by simp [D,hq.noBlank]) (by simp; omega) k).mp hn
      simp [good,D] at e
    have er := reject0 ok hq k hk
    rw [go_eq] at er ed ⊢
    exact plane (g := (C k (B (F 0) (back B y q))).comp (runL A q)) pos off nx er ed z
  have t : RayTests A (A U x) (fun k => C k u) := by
    apply switchTests (B := B) (y := y) s
    · exact fun q hq k hk => gone q hq k (.inl hk) _
    · intro q hq k _
      rw [← s.flag]
      have hh := hq.length
      have e := ok (U :: q) (by simp [U,hq.noBlank]) (by simp; omega) k
      simpa [good,U,go,back] using e
  apply finish ok t
  intro i hi
  apply removeColour s ok t hi
  exact fun k z => gone _ (.one i hi) k (.inr (by simp)) z

theorem parallelRed (s : ShapeB B u v) (ok : Works A B x y C)
    (same : Along (A (F 0) x) (A (G 0) x)) : False := by
  have t : RayTests A (A (F 0) x) (fun k => C k u) := by
    apply switchTests (B := B) (y := y) s
    · exact fun _ hq k hk => reject0 ok.short hq k (.inl hk)
    · intro q hq k _
      have hh := hq.length
      have e := ok (G 0 :: q) (by simp [G,hq.noBlank]) (by simp; omega) k
      have e' : C k (B (G 0) (back B y q)) (go A (A (G 0) x) q) ≠ 0 ↔ good q k :=
        by simpa [go,back,good,G] using e
      rw [← e',go_eq,go_eq]
      exact ⟨fun n h => n ((same.symm ok.next.start).map _ _ h),
        fun n h => n (same.map _ _ h)⟩
  apply finish ok.short t
  intro i hi
  apply removeColour s ok.short t hi
  have nz : A (F i) (A (F 0) x) ≠ 0 := liveV ((t.entry hi hi).mpr rfl)
  exact fun k z => t.small hi _ nz z _ (reject0 ok.short (.one i hi) k (.inr (by simp)))

/- In the remaining case the unflagged blank kills x but not
   the state after the first red. A genuine red prefix and one
   containing a blank then span the plane. -/
theorem good_join (p q : List L) (k : K) :
    good (p ++ q) k ↔ good p k ∧ good q k := by
  simp only [good,List.mem_append,or_imp,forall_and]

theorem go_join (p q : List L) : go A x (p ++ q) = go A (go A x p) q := by
  simp only [go,List.foldl_append]

theorem back_join (p q : List L) : back B y (p ++ q) = back B (back B y q) p := by
  simp only [back,List.foldr_append]

theorem Along.push {x y : V} (h : Along x y) (A : L → EndV) (p : List L) :
    Along (go A x p) (go A y p) := by
  rw [go_eq,go_eq]
  exact h.map _

def Silent (A : L → EndV) (C : Out n) (q : List L) (b : W n) :=
  ∀ k : K, k ≠ 0 ∨ q ≠ [] → ∀ z : V, C k b (go A z q) = 0

def Locked (A : L → EndV) (B : L → EndW n) (C : Out n) (q : List L) (b : W n) :=
  Silent A C q b ∧ Silent A C q (B (G 0) b)

theorem lock (ok : Works A B x y C) (jx : Along x (A (G 0) x))
    {q : List L} (hq : Probe q) (p d : List L) (hp : p.length ≤ 3) (hd : d.length ≤ 3)
    (bp : (p.filter fun e => e.1.isNone).length ≤ 1)
    (bd : (d.filter fun e => e.1.isNone).length ≤ 1)
    (pg : ∀ k, good p k ↔ 0 = k) (dg : ∀ k, ¬ good d k)
    (eq : ∀ s, back B s d = back B s p) (nd : go A x d ≠ 0) :
    Locked A B C q (back B (back B y q) p) := by
  have pos := (ok p bp (by omega) 0).mpr ((pg 0).mpr rfl)
  have neg : C 0 (back B y p) (go A x d) = 0 := by
    rw [← eq y]
    by_contra nh
    exact dg 0 ((ok d bd (by omega) 0).mp nh)
  have vanish (r : List L) (lr : r.length ≤ 3)
      (br : (r.filter fun e => e.1.isNone).length ≤ 1)
      (gr : ∀ k, good r k → 0 = k) (k : K) (hk : k ≠ 0 ∨ q ≠ []) :
      C k (back B (back B y q) r) (go A (go A x r) q) = 0 ∧
      C k (B (G 0) (back B (back B y q) r)) (go A (go A x r) q) = 0 := by
    have hh := hq.length
    have le : (r ++ q).length ≤ 5 := by rw [List.length_append]; omega
    have bl : ((r ++ q).filter fun e => e.1.isNone).length ≤ 1 := by
      simpa only [List.filter_append,hq.noBlank,List.append_nil] using br
    have bad : ¬good (r ++ q) k := by
      rw [good_join]
      exact fun t => hq.reject k hk ⟨gr k t.1,t.2⟩
    rw [← go_join,← back_join]
    constructor
    · by_contra hn
      exact bad ((ok (r ++ q) bl (by omega) k).mp hn)
    · apply (jx.symm ok.next.start).push A (r ++ q)
      by_contra hn
      have e := (ok (G 0 :: (r ++ q)) (by simpa [G] using bl)
        (by simp; omega) k).mp hn
      exact bad (by simpa [good,G] using e)
  have both (k : K) (hk : k ≠ 0 ∨ q ≠ []) :=
    vanish p hp bp (fun j => (pg j).mp) k hk
  have alt (k : K) (hk : k ≠ 0 ∨ q ≠ []) :=
    vanish d hd bd (fun j g => (dg j g).elim) k hk
  have full (b : W n) (k : K)
      (e : C k b (go A (go A x p) q) = 0) (f : C k b (go A (go A x d) q) = 0)
      (z : V) : C k b (go A z q) = 0 := by
    rw [go_eq A q] at e f ⊢
    exact plane (g := (C k b).comp (runL A q)) pos neg nd e f z
  constructor
  · intro k hk
    have e := (alt k hk).1
    rw [eq] at e
    exact full _ k (both k hk).1 e
  · intro k hk
    have e := (alt k hk).2
    rw [eq] at e
    exact full _ k (both k hk).2 e

structure Hard (A : L → EndV) (x : V) : Prop where
  blank : A D x = 0
  same : Along x (A (G 0) x)
  pr : A D (A (F 0) x) ≠ 0
  pjr : A D (A (G 0) (A (F 0) x)) ≠ 0

theorem lock2 (s : ShapeB B u v) (ok : Works A B x y C) (d : Hard A x)
    {q : List L} (hq : Probe q) : Locked A B C q
      (B (F 0) (B (F 0) (back B y q))) := by
  apply lock ok d.same hq [F 0,F 0] [F 0,D] (by decide) (by decide)
    (by decide) (by decide) (by simp [good,F]) (by simp [good,F,D]) _ d.pr
  intro b
  simp only [back,List.foldr_cons,List.foldr_nil,s.blank]

theorem lockMix (s : ShapeB B u v) (ok : Works A B x y C) (d : Hard A x)
    {q : List L} (hq : Probe q) : Locked A B C q
      (B (F 0) (B (G 0) (B (F 0) (back B y q)))) := by
  apply lock ok d.same hq [F 0,G 0,F 0] [F 0,G 0,D] (by decide) (by decide)
    (by decide) (by decide) (by simp [good,F,G]) (by simp [good,F,D,G]) _ d.pjr
  intro b
  simp only [back,List.foldr_cons,List.foldr_nil,s.blank]

theorem lock3 (s : ShapeB B u v) (ok : Works A B x y C) (d : Hard A x)
    {q : List L} (hq : Probe q) : Locked A B C q
      (B (F 0) (B (F 0) (B (F 0) (back B y q)))) := by
  by_cases e : A (F 0) (A D (A (F 0) x)) = 0
  · have nz : A D (A (F 0) (A (F 0) x)) ≠ 0 := by
      intro hx
      have sm := small_of_ker d.pr e
      have n := liveV ((ok.short.duo 0 0).mpr rfl)
      exact d.pr (line_of_zero ((sm _ n x).map (A D)) hx)
    apply lock ok d.same hq [F 0,F 0,F 0] [F 0,F 0,D] (by decide) (by decide)
      (by decide) (by decide) (by simp [good,F]) (by simp [good,F,D]) _ nz
    intro b
    simp only [back,List.foldr_cons,List.foldr_nil,s.blank]
  · apply lock ok d.same hq [F 0,F 0,F 0] [F 0,D,F 0] (by decide) (by decide)
      (by decide) (by decide) (by simp [good,F]) (by simp [good,F,D]) _ e
    intro b
    simp only [back,List.foldr_cons,List.foldr_nil,s.blank]

theorem twiceTest (ok : Works A B x y C) (d : Hard A x)
    {q : List L} (hq : Probe q) (k : K) :
    C k (B (G 0) (B (G 0) (back B y q))) (go A x q) ≠ 0 ↔ good q k := by
  let J := A (G 0)
  have f := d.same
  have b := f.symm ok.next.start
  have a : Along x (J (J x)) := fun l e => f.map J l (f l e)
  have c : Along (J (J x)) x := fun l e => b l (b.map J l e)
  have hh := hq.length
  have t := ok (G 0 :: G 0 :: q) (by simp [G,hq.noBlank]) (by simp; omega) k
  have t' : C k (B (G 0) (B (G 0) (back B y q))) (go A (J (J x)) q) ≠ 0 ↔ good q k :=
    by simpa [go,back,good,J,G] using t
  rw [← t']
  exact ⟨fun n e => n (c.push A q _ e),fun n e => n (a.push A q _ e)⟩

theorem thriceTest (ok : Works A B x y C) (d : Hard A x)
    {q : List L} (hq : Probe q) (k : K) :
    C k (B (G 0) (B (G 0) (B (G 0) (back B y q)))) (go A x q) ≠ 0 ↔ good q k := by
  let J := A (G 0)
  have f := d.same
  have b := f.symm ok.next.start
  have a : Along x (J (J (J x))) :=
    fun l e => (f.map J).map J l (f.map J l (f l e))
  have c : Along (J (J (J x))) x :=
    fun l e => b l (b.map J l ((b.map J).map J l e))
  have hh := hq.length
  have t := ok (G 0 :: G 0 :: G 0 :: q) (by simp [G,hq.noBlank]) (by simp; omega) k
  have t' : C k (B (G 0) (B (G 0) (B (G 0) (back B y q))))
      (go A (J (J (J x))) q) ≠ 0 ↔ good q k := by simpa [go,back,good,J,G] using t
  rw [← t']
  exact ⟨fun n e => n (c.push A q _ e),fun n e => n (a.push A q _ e)⟩

theorem killTwice (ok : Works A B x y C) (d : Hard A x)
    {q : List L} (hq : Probe q) (k : K) (hk : k ≠ 0) :
    C k (B (G 0) (B (G 0) (B (F 0) (back B y q)))) (go A (A (F 0) x) q) = 0 := by
  let J := A (G 0)
  have b := d.same.symm ok.next.start
  have c : Along (J (J x)) x := fun l e => b l (b.map J l e)
  apply (c.map (A (F 0))).push A q
  by_contra hn
  have hh := hq.length
  have t := (ok (G 0 :: G 0 :: F 0 :: q) (by simp [G,F,hq.noBlank]) (by simp; omega) k).mp hn
  exact hk (by simpa [F] using ((t (F 0) (by simp)).resolve_left (by simp)).symm)

theorem markedRays (s : ShapeB B u v) (ok : Works A B x y C) (d : Hard A x) :
    RayTests A x (fun k => C k (B (G 0) u)) := by
  intro q hq
  let T := B (F 0)
  let J := B (G 0)
  let b := back B y q
  have step : ∀ t, J t = T t + v t • u := s.step
  by_cases hv : v (T b) = 0
  · apply strip hq (fun k => C k (J u) (go A x q)) (v b)
    intro k hk
    have e : C k (J (J b)) (go A x q) ≠ 0 ↔ good q k := twiceTest ok d hq k
    have z : C k (T (T b)) (go A x q) = 0 := (lock2 s ok d hq).1 k (.inl hk) _
    rw [step b,map_add,map_smul,step (T b),hv,zero_smul,add_zero,
      map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,z,zero_add] at e
    exact e
  · apply strip hq (fun k => C k (J u) (go A x q)) (v (J b))
    intro k hk
    have f : C k (J (T (J (T b)))) (go A x q) = 0 :=
      (lockMix s ok d hq).2 k (.inl hk) _
    have z : C k (J (T (T (T b)))) (go A x q) = 0 :=
      (lock3 s ok d hq).2 k (.inl hk) _
    rw [step (T b),map_add,map_smul,map_add,map_smul,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,z,zero_add] at f
    have f' := (mul_eq_zero.mp f).resolve_left hv
    have z' : C k (J (T (T b))) (go A x q) = 0 := (lock2 s ok d hq).2 k (.inl hk) _
    have e : C k (J (J (J b))) (go A x q) ≠ 0 ↔ good q k := thriceTest ok d hq k
    have expand : J (J (J b)) = J (T (T b)) + v b • J (T u) + v (J b) • J u := by
      calc
        _ = J (T (J b)) + v (J b) • J u := by
          exact (congrArg J (step (J b))).trans (by rw [map_add,map_smul])
        _ = _ := by
          congr 1
          rw [step b,map_add,map_smul,map_add,map_smul]
    rw [expand,map_add,map_add,map_smul,map_smul,LinearMap.add_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
      smul_eq_mul,z',f',mul_zero,zero_add,zero_add] at e
    exact e

theorem unchanged (s : ShapeB B u v) (ok : Works A B x y C) (d : Hard A x)
    {q : List L} (hq : Probe q) (nz : go A (A (F 0) x) q ≠ 0) :
    B (G 0) (B (F 0) (back B y q)) = B (F 0) (B (F 0) (back B y q)) := by
  by_cases hv : v (B (F 0) (back B y q)) = 0
  · rw [s.step,hv,zero_smul,add_zero]
  apply False.elim
  apply nz
  apply (markedRays s ok d).detect
  intro k hk
  have t := killTwice ok d hq k hk
  rw [s.step (B (F 0) (back B y q)),map_add,map_smul,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    (lock2 s ok d hq).2 k (.inl hk) _,zero_add] at t
  exact (mul_eq_zero.mp t).resolve_left hv

structure ShapeA (A : L → EndV) : Prop where
  blank : Small (A U - A D)
  colour : ∀ i, i ≠ (0 : K) → Small (A (F i) - A D)

theorem hardFinish (a : ShapeA A) (s : ShapeB B u v) (ok : Works A B x y C)
    (d : Hard A x) : False := by
  let T := B (F 0)
  let J := B (G 0)
  let r := A (F 0) x
  have t := markedRays s ok d
  have eq : J (T y) = T (T y) := unchanged s ok d .nil (ok.short.alive 0)
  have cut : C 0 (J (T y)) (A D r) = 0 := by
    rw [eq]
    have p : C 0 (B (F 0) (B D y)) (A D r) = 0 := by
      by_contra hn
      have e := (ok [F 0,D] (by decide) (by decide) 0).mp hn
      simp [good,F,D] at e
    rw [s.blank] at p
    exact p
  apply finish ok.next t
  intro i hi
  by_cases z : A (F i) r = 0
  · have nz : (A (F i) - A D) r ≠ 0 := by
      simpa only [LinearMap.sub_apply,z,zero_sub,neg_ne_zero] using d.pr
    have e : C 0 (J (T y)) ((A (F i) - A D) r) = 0 := by
      rw [LinearMap.sub_apply,z,zero_sub,map_neg,cut,neg_zero]
    have w := a.colour i hi r nz x (C 0 (J (T y))) e
    rw [LinearMap.sub_apply,d.blank,sub_zero] at w
    exact d.same.map (A (F i)) _ w
  · apply removeColour s ok.next t hi
    have e : J (T (B (F i) y)) = T (T (B (F i) y)) :=
      unchanged s ok d (.one i hi) z
    intro k b
    change C k (J (T (B (F i) y))) (A (F i) b) = 0
    rw [e]
    exact (lock2 s ok d (.one i hi)).1 k (.inr (by simp)) b

theorem general (a : ShapeA A) (s : ShapeB B u v) (ok : Works A B x y C) : False := by
  by_cases px : A D x = 0
  · by_cases pjx : A D (A (G 0) x) = 0
    · by_cases small : Small (A (G 0))
      · exact collapse s ok (G 0) (.inr rfl) small
      have non : ∃ t, A D t ≠ 0 := by
        by_contra! h
        have zero : A D = 0 := LinearMap.ext h
        have su := a.blank
        rw [zero,sub_zero] at su
        exact collapse s ok U (.inl rfl) su
      obtain ⟨b,hb⟩ := non
      obtain ⟨f,nf⟩ := separate hb
      have pg : (f.comp (A D)) b ≠ 0 := nf
      have kx : (f.comp (A D)) x = 0 := by simp [px]
      have kj : (f.comp (A D)) (A (G 0) x) = 0 := by simp [pjx]
      have same := sameKer pg ok.short.start kx kj
      by_cases pr : A D (A (F 0) x) = 0
      · have kr : (f.comp (A D)) (A (F 0) x) = 0 := by simp [pr]
        exact parallelRed s ok (sameKer pg (ok.short.alive 0) kr kj)
      have pjr : A D (A (G 0) (A (F 0) x)) ≠ 0 := by
        intro e
        have nonzero : ∃ t, A D (A (G 0) t) ≠ 0 := by
          by_contra! hu
          apply small
          intro z nz t
          exact sameKer pg nz (by simp [hu]) (by simp [hu])
        obtain ⟨z,hz⟩ := nonzero
        obtain ⟨l,hl⟩ := separate hz
        have ph : ((l.comp (A D)).comp (A (G 0))) z ≠ 0 := hl
        have rel : Along x (A (F 0) x) := sameKer ph ok.short.start
          (by simp [pjx]) (by simp [e])
        exact pr (line_of_zero (rel.map (A D)) px)
      exact hardFinish a s ok ⟨px,same,pr,pjr⟩
    · exact freeBlank s ok.next pjx
  · exact freeBlank s ok.short px

end

/- Coordinate form for the original reader problem. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ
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

def form (C : K → Fin 2 → W n) (k : K) (y : W n) : Test where
  toFun x := ∑ i, ∑ j, C k i j * x i * y j
  map_add' x z := by
    simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def output (C : K → Fin 2 → W n) : Out n := fun k =>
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

theorem smallUpdate {R T : Mat 2} {u b : V}
    (h : ∀ i j, T i j = R i j + u i * b j) : Small (action T - action R) := by
  apply rankOne (a := u) (b := dot b)
  intro z
  rw [LinearMap.sub_apply,update h,add_sub_cancel_left]

def fit := fun (n : ℕ) (A : L → Mat n) (r p : Fin 3 → ℕ) =>
  ∃ u v : W n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → W n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

theorem leftShape {A : L → Mat 2} {r p : K → ℕ} (a : fit 2 A r p)
    (one : ∀ i, i ≠ (0 : K) → r i = 1) : ShapeA (fun e => action (A e)) := by
  obtain ⟨u,v,sw,ch⟩ := a
  refine ⟨smallUpdate (u := u) (b := v) sw,?_⟩
  intro i hi
  obtain ⟨l,m,h,w⟩ := ch i
  apply smallUpdate (u := l 0) (b := m 0)
  intro a b
  simpa [F,D,one i hi,Fin.sum_univ_two] using (w a b).1

theorem rightShape {B : L → Mat n} {r p : K → ℕ} (a : fit n B r p)
    (zr : r 0 = 0) (zp : p 0 = 0) (one : ∀ i, i ≠ (0 : K) → r i = 1) :
    ∃ (u : W n) (v : W n →ₗ[ℤ] ℤ), ShapeB (fun e => action (B e)) u v := by
  obtain ⟨u,v,sw,ch⟩ := a
  obtain ⟨l,m,h,w⟩ := ch 0
  have eb : B D = B (F 0) := by
    funext i j
    simpa [F,D,zr] using (w i j).1.symm
  have ef : B U = B (G 0) := by
    funext i j
    have e := (w i j).2
    simpa [U,G,F,D,zr,zp,(w i j).1,sw] using e.symm
  refine ⟨u,dot v,congrArg action eb,congrArg action ef,?_,?_,?_⟩
  · intro z
    rw [← ef,← eb]
    exact update sw z
  · intro c hc
    obtain ⟨a,b,t,col⟩ := ch c
    refine ⟨a 0,dot (b 0),?_⟩
    rw [← eb]
    apply update
    intro i j
    simpa [F,D,one c hc,Fin.sum_univ_two] using (col i j).1
  · intro c hc
    obtain ⟨a,b,t,col⟩ := ch c
    by_cases e : p c = 0
    · right
      refine ⟨fun i => u i + t 0 * a 0 i,?_⟩
      apply update
      intro i j
      simpa [F,G,one c hc,e,Fin.sum_univ_two] using (col i j).2
    · left
      refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < p c then t k * b k j else 0),?_⟩
      apply update
      intro i j
      have neg (k : Fin 2) : ¬(p c ≤ k.val ∧ k.val < r c) := by
        rw [one c hc]
        omega
      simpa [F,G,neg] using (col i j).2

def rawRun (A : L → Mat n) (x : W n) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem coordinate {A : L → Mat 2} {B : L → Mat n} {x : V} {y : W n}
    {C : K → Fin 2 → W n} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit n B s t)
    (zr : s 0 = 0) (zp : t 0 = 0)
    (one : ∀ i, i ≠ (0 : K) → r i = 1) (two : ∀ i, i ≠ (0 : K) → s i = 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 6 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,v,b'⟩ := rightShape b zr zp two
  apply general (x := x) (y := y) (C := output C) (leftShape a one) b'
  intro w hw hl k
  have t := ok w hw hl k
  unfold rawRun at t
  rw [List.foldl_reverse] at t
  exact t

end Opposite

theorem OG.S7b87c76471d3e61928f8d14e94e5d160 : let V := fun n : ℕ => Fin n → ℤ; let M := fun n : ℕ => Fin n → Fin n → ℤ; let L := Option (Fin 3) × Bool; let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 59 + 63) % 220) 0; let d := fun c : Fin 3 => (z / 10^c.val) % 10; let tab := fun (l : List ℕ) (c : Fin 3) => l.getD (d c) 0; let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) => ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧ ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j, A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧ A (some c,true) i j = A (some c,false) i j + (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) * (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0); let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x; let r : L := (some 0,false); let o : L := (none,false); let good := fun w : List L => ∀ e ∈ w, e.1 ≠ none ∧ (e.2 = true ∨ e.1 = some 0); ∀ (A : L → M 2) (B : L → M 3) (x : V 2) (y : V 3) (C : Fin 3 → Fin 2 → Fin 3 → ℤ), let da := fun l : L => (Matrix.of (A l) : Matrix (Fin 2) (Fin 2) ℤ).det; let db := fun l : L => (Matrix.of (B l) : Matrix (Fin 3) (Fin 3) ℤ).det; (A (none, true) ≠ A (none, false) ∧ B (none, true) ≠ B (none, false) ∧ fit 2 A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧ fit 3 B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ) → (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3, ((∑ i : Fin 2, ∑ j : Fin 3, C c i j * run 2 A x w i * run 3 B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) → (∀ i : Fin 3, da (some i,false) = 0 ∨ db (some i,false) = 0) → da r = 0 → (∀ p q : List L, good p → good q → ∀ u : V 2, run 2 A u ([r] ++ p ++ [o] ++ q ++ [r]) = 0) → False := by
  intro vec mat letters layout digit table fits reading r o good A B x y C da db
  rintro ⟨_,_,hA,hB⟩ ok _ _ _
  apply Opposite.coordinate (x := x) (y := y) (C := C) hA hB
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · exact fun w hw _ => ok w hw
