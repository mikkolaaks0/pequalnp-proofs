import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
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
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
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
   letter of every test. On a word accepted by some target, the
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
    have len : (q ++ [H]).length ≤ 3 := by
      rw [List.length_append]
      exact Nat.succ_le_succ (Nat.le_trans hl (by decide : 2 ≤ 2))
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

section
variable {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n}

theorem Works.single (ok : Works A B x y C) (i k : K) :
    C k (B (F i) y) (A (F i) x) ≠ 0 ↔ i = k := by
  simpa [go,back,good,F] using ok [F i] (by simp [F]) (by simp) k

theorem Works.duo (ok : Works A B x y C) (i k : K) :
    C k (B (F i) (B (F i) y)) (A (F i) (A (F i) x)) ≠ 0 ↔ i = k := by
  simpa [go,back,good,F] using ok [F i,F i] (by simp [F]) (by simp) k

theorem Works.alive (ok : Works A B x y C) (i : K) : A (F i) x ≠ 0 :=
  liveV ((ok.single i i).mpr rfl)

theorem Works.start (ok : Works A B x y C) : x ≠ 0 := by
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
theorem removeColour (s : ShapeB B u v) (ok : Works A B x y C)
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

theorem finish (ok : Works A B x y C) (t : RayTests A h g)
    (van : ∀ i : K, i ≠ 0 → C 0 (B (F 0) y) (A (F i) x) = 0) : False :=
  (ok.single 0 0).mpr rfl (t.basis (z := x) (fun i _ => ok.alive i)
    (C 0 (B (F 0) y)) van (A (F 0) x))

theorem reject0 (ok : Works A B x y C) {q : List L} (hq : Probe q)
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

theorem freeBlank (s : ShapeB B u v) (ok : Works A B x y C)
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
  have nx : A (G 0) x ≠ 0 := by
    have live : C 0 (B (G 0) y) (A (G 0) x) ≠ 0 :=
      (ok [G 0] (by decide) (by decide) 0).mpr (by simp [good,G])
    exact liveV live
  have t : RayTests A (A (F 0) x) (fun k => C k u) := by
    apply switchTests (B := B) (y := y) s
    · exact fun _ hq k hk => reject0 ok hq k (.inl hk)
    · intro q hq k _
      have hh := hq.length
      have e := ok (G 0 :: q) (by simp [G,hq.noBlank]) (by simp; omega) k
      have e' : C k (B (G 0) (back B y q)) (go A (A (G 0) x) q) ≠ 0 ↔ good q k :=
        by simpa [go,back,good,G] using e
      rw [← e',go_eq,go_eq]
      exact ⟨fun n h => n ((same.symm nx).map _ _ h),
        fun n h => n (same.map _ _ h)⟩
  apply finish ok t
  intro i hi
  apply removeColour s ok t hi
  have nz : A (F i) (A (F 0) x) ≠ 0 := liveV ((t.entry hi hi).mpr rfl)
  exact fun k z => t.small hi _ nz z _ (reject0 ok (.one i hi) k (.inr (by simp)))

structure ShapeA (A : L → EndV) : Prop where
  blank : Small (A U - A D)
  colour : ∀ i, i ≠ (0 : K) → Small (A (F i) - A D)

end


/- Plane geometry. All statements are about integer-valued tests. -/
variable {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} {p q t : V} {f : Test} {i j : K}
    {g : K → Test}

theorem Along.trans (h : Along p q) (e : Along q t) : Along p t :=
  fun l hl => e l (h l hl)

theorem Along.ne (h : Along p q) (nq : q ≠ 0) : p ≠ 0 :=
  fun e => nq (line_of_zero h e)

theorem Along.live (h : Along p q) (nq : q ≠ 0) (e : f p ≠ 0) : f q ≠ 0 :=
  fun z => e (h.symm nq _ z)

theorem notAlong (np : p ≠ 0) (h : ¬ Along p q) (ep : f p = 0)
    (eq : f q = 0) (z : V) : f z = 0 := by
  by_contra nf
  exact h (sameKer nf np ep eq)

theorem spread {T : EndV} (wide : ¬ Small T) (h : ∀ z, f (T z) = 0) (z : V) :
    f z = 0 := by
  by_contra nf
  exact wide (fun a na b => sameKer nf na (h a) (h b))

theorem pull {T : EndV} (wide : ¬ Small T) (h : Along (T p) (T q)) :
    Along p q := by
  by_cases np : p = 0
  · have eq : q = 0 := by
      by_contra nq
      exact image_ne wide nq (line_of_zero h (by rw [np,map_zero]))
    exact fun l _ => by rw [eq,map_zero]
  by_contra ind
  apply wide
  intro a na b l ela
  by_cases zero : l (T p) = 0
  · exact notAlong (f := l.comp T) np ind zero (h l zero) b
  have ta : Along (T p) (T a) := by
    intro m em
    exact notAlong (f := m.comp T) np ind em (h m em) a
  exact False.elim (zero (ta.symm na l ela))

theorem detect {b : Test} (fp : f p ≠ 0) (fq : f q = 0)
    (bq : b q ≠ 0) (ft : f t = 0) (bt : b t = 0) : t = 0 := by
  by_contra nt
  exact bq (sameKer fp nt ft fq b bt)

/- One accepted target and a second nonzero direction on which every
   target vanishes. -/
def rows (C : Out n) (y : W n) := fun k => C k y

def Only (g : K → Test) (p : V) (i : K) := ∀ k, g k p ≠ 0 ↔ i = k

theorem Only.on (e : Only g p i) : g i p ≠ 0 := (e i).mpr rfl

theorem Only.nz (e : Only g p i) : p ≠ 0 := liveV e.on

theorem Only.off (e : Only g p i) (ne : i ≠ j) : g j p = 0 := by
  by_contra hn
  exact ne ((e j).mp hn)

theorem Only.move (e : Only g p i) (h : Along p q) (nq : q ≠ 0) : Only g q i := by
  intro k
  rw [← e k]
  exact ⟨fun ne eq => ne (h _ eq),h.live nq⟩

structure Cut (g : K → Test) (p t : V) : Prop where
  hit : Only g p 0
  zero : ∀ k, g k t = 0
  nz : t ≠ 0

theorem Cut.off (e : Cut g p t) (hi : i ≠ 0) (z : V) : g i z = 0 :=
  plane e.hit.on (e.zero 0) e.nz (e.hit.off hi.symm) (e.zero i) z

theorem Cut.ker (e : Cut g p t) (eq : g 0 q = 0) : Along t q :=
  sameKer e.hit.on e.nz (e.zero 0) eq

theorem Cut.live (e : Cut g p t) (ne : ¬ Along t q) : g 0 q ≠ 0 :=
  fun h => ne (e.ker h)

theorem Cut.kill (e : Cut g p t) (ep : f p = 0) (et : f t = 0) (z : V) :
    f z = 0 := plane e.hit.on (e.zero 0) e.nz ep et z

theorem Cut.only (e : Cut g p t) (ne : ¬ Along t q) : Only g q 0 := by
  intro k
  by_cases h : k = 0
  · subst k
    exact iff_of_true (e.live ne) rfl
  · exact iff_of_false (not_not.mpr (e.off h q)) (Ne.symm h)

theorem Only.cut (e : Only g p 0) (nz : t ≠ 0) (zero : ∀ k, g k t = 0) :
    Cut g p t := ⟨e,zero,nz⟩

theorem Only.scale {d : ℤ} (e : ∀ k, d * g k p ≠ 0 ↔ i = k) :
    d ≠ 0 ∧ Only g p i := by
  have nd := left_ne_zero_of_mul ((e i).mpr rfl)
  refine ⟨nd,fun k => ?_⟩
  rw [← e k]
  exact ⟨mul_ne_zero nd,right_ne_zero_of_mul⟩

theorem ShiftOfZero (s : ShapeB B u v) (hi : i ≠ 0) (z : W n) (vz : v z = 0) :
    ∃ d : ℤ, B (G i) z = B (F i) z + d • u := by
  rcases s.swap i hi with ⟨l,h⟩ | ⟨a,h⟩
  · exact ⟨l z,h z⟩
  · exact ⟨0,by rw [h,vz,zero_smul,zero_smul]⟩

theorem shifted (s : ShapeB B u v) (k : K) (z : W n) (w : V) :
    C k (B (G 0) z) w = C k (B (F 0) z) w + v z * C k u w := by
  rw [s.step,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem added {z z' : W n} {d : ℤ} (e : z' = z + d • u) (k : K) (w : V) :
    C k z' w = C k z w + d * C k u w := by
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem twice (s : ShapeB B u v) (k : K) (z : W n) (w : V) :
    C k (B (G 0) (B (G 0) z)) w =
      C k (B (G 0) (B (F 0) z)) w + v z * C k (B (G 0) u) w := by
  rw [s.step z,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem shiftAdd {z z' a : W n} {d : ℤ} (e : z' = z + d • a) (k : K) (w : V) :
    C k (B (G 0) z') w = C k (B (G 0) z) w + d * C k (B (G 0) a) w := by
  rw [e,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]

/- A common reduction for both possible positions of the first flag. -/
structure Start (A : L → EndV) (x : V) : Prop extends ShapeA A where
  nx : x ≠ 0
  nr : A (F 0) x ≠ 0
  px : A D x = 0
  someP : ∃ t, A D t ≠ 0
  qu : ¬ Small (A U)
  jg : ¬ Small (A (G 0))
  diff : ¬ Along (A (F 0) x) (A (G 0) x)

theorem startCase (a : ShapeA A) (s : ShapeB B u v) (ok : Works A B x y C) :
    Start A x := by
  have qu := collapse s ok U (.inl rfl)
  refine ⟨a,ok.start,ok.alive 0,?_,?_,qu,collapse s ok (G 0) (.inr rfl),parallelRed s ok⟩
  · by_contra h
    exact freeBlank s ok h
  · by_contra! h
    have e : A D = 0 := LinearMap.ext h
    have sm := a.blank
    rw [e,sub_zero] at sm
    exact qu sm

theorem Start.np (d : Start A x) : A (G 0) x ≠ 0 := image_ne d.jg d.nx

theorem Start.small (d : Start A x) : Small (A D) := small_of_ker d.nx d.px

theorem Start.ker (d : Start A x) (z : V) (hz : A D z = 0) : Along x z := by
  obtain ⟨w,nw⟩ := d.someP
  obtain ⟨l,nl⟩ := separate nw
  exact sameKer (f := l.comp (A D)) (p := w) nl d.nx
    (by simp [d.px]) (by simp [hz])

theorem Start.line (d : Start A x) {T : EndV} (sm : Small (T - A D))
    (nx : T x ≠ 0) (z : V) : Along (T x) ((T - A D) z) := by
  have e : (T - A D) x = T x := by rw [LinearMap.sub_apply,d.px,sub_zero]
  have h := sm x (by rw [e]; exact nx) z
  rwa [e] at h

theorem Start.wide (d : Start A x) {T : EndV} (sm : Small (T - A D))
    (wide : ¬ Small T) {b : V} (nz : A D b ≠ 0) : ¬ Along (A D b) (T x) := by
  intro h
  have nx := image_ne wide d.nx
  apply wide
  intro z nz' w
  have line (t : V) : Along (A D b) (T t) := by
    intro l el
    have hz := h.trans (d.line sm nx t) l el
    rw [LinearMap.sub_apply,map_sub,d.small b nz t l el,sub_zero] at hz
    exact hz
  exact ((line z).symm nz').trans (line w)

theorem Start.narrow (d : Start A x) {T : EndV} (sm : Small (T - A D))
    (thin : Small T) (nx : T x ≠ 0) {b : V} (nz : A D b ≠ 0)
    (z : V) : Along (A D b) (T z) := by
  have h : Along (T x) (A D b) := by
    intro l el
    have hz := d.line sm nx b l el
    rw [LinearMap.sub_apply,map_sub,thin x nx b l el,zero_sub,neg_eq_zero] at hz
    exact hz
  exact (h.symm nz).trans (thin x nx z)

/- Short words entering the two configurations. -/

theorem Works.JR (ok : Works A B x y C) :
    Only (rows C (B (G 0) (B (F 0) y))) (A (F 0) (A (G 0) x)) 0 := by
  intro k
  exact (ok [G 0, F 0] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.JP (ok : Works A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (G 0) (B (F 0) y)) (A D (A (G 0) x)) = 0 := by
  intro k
  have e : C k (B (G 0) (B D y)) (A D (A (G 0) x)) = 0 := by
    by_contra hn
    have h := (ok [G 0, D] (by simp [G,D]) (by simp) k).mp hn
    simp [good,G,D] at h
  rw [s.blank] at e
  exact e

theorem Works.JRM (ok : Works A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (G 0) (B (F 0) (B (F i) y))) (A (F i) (A (F 0) (A (G 0) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [G 0, F 0, F i] (by simp [G,F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Works.JPM (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (G 0) (B (F 0) (B (F i) y))) (A (F i) (A D (A (G 0) x))) = 0 := by
  intro k
  have e : C k (B (G 0) (B D (B (F i) y))) (A (F i) (A D (A (G 0) x))) = 0 := by
    by_contra hn
    have h := (ok [G 0, D, F i] (by simp [G,D,F]) (by simp) k).mp hn
    simp [good,G,D,F] at h
  rw [s.blank] at e
  exact e

theorem Works.JJ (ok : Works A B x y C) :
    ∀ k, C k (B (G 0) (B (G 0) y)) (A (G 0) (A (G 0) x)) ≠ 0 := by
  intro k
  exact (ok [G 0, G 0] (by simp [G]) (by simp) k).mpr (by simp [good,G])

theorem Works.JJM (ok : Works A B x y C) (i : K) :
    Only (rows C (B (G 0) (B (G 0) (B (F i) y)))) (A (F i) (A (G 0) (A (G 0) x))) i := by
  intro k
  exact (ok [G 0, G 0, F i] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.JM (ok : Works A B x y C) (i : K) :
    Only (rows C (B (G 0) (B (F i) y))) (A (F i) (A (G 0) x)) i := by
  intro k
  exact (ok [G 0, F i] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.JMM (ok : Works A B x y C) (i : K) :
    Only (rows C (B (G 0) (B (F i) (B (F i) y)))) (A (F i) (A (F i) (A (G 0) x))) i := by
  intro k
  exact (ok [G 0, F i, F i] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.QM (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    Only (rows C (B (G 0) (B (F i) y))) (A (F i) (A U x)) i := by
  intro k
  have e : C k (B U (B (F i) y)) (A (F i) (A U x)) ≠ 0 ↔ i = k := by
    exact (ok [U, F i] (by simp [U,F]) (by simp) k).trans (by simp [good,U,F])
  rw [s.flag] at e
  exact e

theorem Works.QMM (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    Only (rows C (B (G 0) (B (F i) (B (F i) y)))) (A (F i) (A (F i) (A U x))) i := by
  intro k
  have e : C k (B U (B (F i) (B (F i) y))) (A (F i) (A (F i) (A U x))) ≠ 0 ↔ i = k := by
    exact (ok [U, F i, F i] (by simp [U,F]) (by simp) k).trans (by simp [good,U,F])
  rw [s.flag] at e
  exact e

theorem Works.RJM (ok : Works A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (G 0) (B (F i) y))) (A (F i) (A (G 0) (A (F 0) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F 0, G 0, F i] (by simp [F,G]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Works.RM (ok : Works A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F i) y)) (A (F i) (A (F 0) x)) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F 0, F i] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Works.RJ (ok : Works A B x y C) :
    Only (rows C (B (F 0) (B (G 0) y))) (A (G 0) (A (F 0) x)) 0 := by
  intro k
  exact (ok [F 0, G 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Works.MR (ok : Works A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F i) (B (F 0) y)) (A (F 0) (A (F i) x)) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, F 0] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Works.HR (ok : Works A B x y C) (i : K) :
    Only (rows C (B (G i) (B (F 0) y))) (A (F 0) (A (G i) x)) 0 := by
  intro k
  exact (ok [G i, F 0] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.MP (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F i) (B (F 0) y)) (A D (A (F i) x)) = 0 := by
  intro k
  have e : C k (B (F i) (B D y)) (A D (A (F i) x)) = 0 := by
    by_contra hn
    have h := (ok [F i, D] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Works.HP (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (G i) (B (F 0) y)) (A D (A (G i) x)) = 0 := by
  intro k
  have e : C k (B (G i) (B D y)) (A D (A (G i) x)) = 0 := by
    by_contra hn
    have h := (ok [G i, D] (by simp [G,D]) (by simp) k).mp hn
    simp [good,G,D] at h
  rw [s.blank] at e
  exact e

theorem Works.RR (ok : Works A B x y C) :
    Only (rows C (B (F 0) (B (F 0) y))) (A (F 0) (A (F 0) x)) 0 := by
  intro k
  exact (ok [F 0, F 0] (by simp [F]) (by simp) k).trans (by simp [good,F])

theorem Works.RP (ok : Works A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (F 0) (B (F 0) y)) (A D (A (F 0) x)) = 0 := by
  intro k
  have e : C k (B (F 0) (B D y)) (A D (A (F 0) x)) = 0 := by
    by_contra hn
    have h := (ok [F 0, D] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Works.RRM (ok : Works A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F i) y))) (A (F i) (A (F 0) (A (F 0) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F 0, F 0, F i] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Works.RPM (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F i) y))) (A (F i) (A D (A (F 0) x))) = 0 := by
  intro k
  have e : C k (B (F 0) (B D (B (F i) y))) (A (F i) (A D (A (F 0) x))) = 0 := by
    by_contra hn
    have h := (ok [F 0, D, F i] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Works.JRR (ok : Works A B x y C) :
    Only (rows C (B (G 0) (B (F 0) (B (F 0) y)))) (A (F 0) (A (F 0) (A (G 0) x))) 0 := by
  intro k
  exact (ok [G 0, F 0, F 0] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.JRP (ok : Works A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (G 0) (B (F 0) (B (F 0) y))) (A D (A (F 0) (A (G 0) x))) = 0 := by
  intro k
  have e : C k (B (G 0) (B (F 0) (B D y))) (A D (A (F 0) (A (G 0) x))) = 0 := by
    by_contra hn
    have h := (ok [G 0, F 0, D] (by simp [G,F,D]) (by simp) k).mp hn
    simp [good,G,F,D] at h
  rw [s.blank] at e
  exact e

theorem Works.RJR (ok : Works A B x y C) :
    Only (rows C (B (F 0) (B (G 0) (B (F 0) y)))) (A (F 0) (A (G 0) (A (F 0) x))) 0 := by
  intro k
  exact (ok [F 0, G 0, F 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Works.RJP (ok : Works A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (F 0) (B (G 0) (B (F 0) y))) (A D (A (G 0) (A (F 0) x))) = 0 := by
  intro k
  have e : C k (B (F 0) (B (G 0) (B D y))) (A D (A (G 0) (A (F 0) x))) = 0 := by
    by_contra hn
    have h := (ok [F 0, G 0, D] (by simp [F,G,D]) (by simp) k).mp hn
    simp [good,F,G,D] at h
  rw [s.blank] at e
  exact e

theorem Works.RRR (ok : Works A B x y C) :
    Only (rows C (B (F 0) (B (F 0) (B (F 0) y)))) (A (F 0) (A (F 0) (A (F 0) x))) 0 := by
  intro k
  exact (ok [F 0, F 0, F 0] (by simp [F]) (by simp) k).trans (by simp [good,F])

theorem Works.RRP (ok : Works A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F 0) y))) (A D (A (F 0) (A (F 0) x))) = 0 := by
  intro k
  have e : C k (B (F 0) (B (F 0) (B D y))) (A D (A (F 0) (A (F 0) x))) = 0 := by
    by_contra hn
    have h := (ok [F 0, F 0, D] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Works.RPR (ok : Works A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F 0) y))) (A (F 0) (A D (A (F 0) x))) = 0 := by
  intro k
  have e : C k (B (F 0) (B D (B (F 0) y))) (A (F 0) (A D (A (F 0) x))) = 0 := by
    by_contra hn
    have h := (ok [F 0, D, F 0] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Works.JJR (ok : Works A B x y C) :
    Only (rows C (B (G 0) (B (G 0) (B (F 0) y)))) (A (F 0) (A (G 0) (A (G 0) x))) 0 := by
  intro k
  exact (ok [G 0, G 0, F 0] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.HRP (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (G i) (B (F 0) (B (F 0) y))) (A D (A (F 0) (A (G i) x))) = 0 := by
  intro k
  have e : C k (B (G i) (B (F 0) (B D y))) (A D (A (F 0) (A (G i) x))) = 0 := by
    by_contra hn
    have h := (ok [G i, F 0, D] (by simp [G,F,D]) (by simp) k).mp hn
    simp [good,G,F,D] at h
  rw [s.blank] at e
  exact e

theorem Works.HRR (ok : Works A B x y C) (i : K) :
    Only (rows C (B (G i) (B (F 0) (B (F 0) y)))) (A (F 0) (A (F 0) (A (G i) x))) 0 := by
  intro k
  exact (ok [G i, F 0, F 0] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Works.MJP (ok : Works A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F i) (B (G 0) (B (F 0) y))) (A D (A (G 0) (A (F i) x))) = 0 := by
  intro k
  have e : C k (B (F i) (B (G 0) (B D y))) (A D (A (G 0) (A (F i) x))) = 0 := by
    by_contra hn
    have h := (ok [F i, G 0, D] (by simp [F,G,D]) (by simp) k).mp hn
    simp [good,F,G,D] at h
  rw [s.blank] at e
  exact e

theorem Works.MRR (ok : Works A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F i) (B (F 0) (B (F 0) y))) (A (F 0) (A (F 0) (A (F i) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, F 0, F 0] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Works.JMN (ok : Works A B x y C) (i : K) (j : K) :
    ∀ k, i ≠ k → C k (B (G 0) (B (F i) (B (F j) y))) (A (F j) (A (F i) (A (G 0) x))) = 0 := by
  intro k ne
  by_contra hn
  have h := (ok [G 0, F i, F j] (by simp [G,F]) (by simp) k).mp hn
  exact ne (Option.some.inj ((h (F i) (by simp)).resolve_left (by simp)))

/- First configuration. The kept blank does not kill the state
   reached after one marked red. -/
structure Shifted (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) : Prop where
  start : Start A x
  shape : ShapeB B u v
  ok : Works A B x y C
  active : A D (A (G 0) x) ≠ 0

namespace Shifted

theorem cut (d : Shifted A B x y u v C) :
    Cut (rows C (B (G 0) (B (F 0) y))) (A (F 0) (A (G 0) x)) (A D (A (G 0) x)) :=
  d.ok.JR.cut d.active (d.ok.JP d.shape)

theorem clear (d : Shifted A B x y u v C) (hi : i ≠ 0) (k : K) (z : V) :
    C k (B (G 0) (B (F 0) (B (F i) y))) (A (F i) z) = 0 :=
  d.cut.kill (f := (C k (B (G 0) (B (F 0) (B (F i) y)))).comp (A (F i)))
    (d.ok.JRM hi k) (d.ok.JPM d.shape i k) z

theorem head (d : Shifted A B x y u v C) (hi : i ≠ 0) :
    v y ≠ 0 ∧ C i (B (G 0) u) (A (G 0) (A (G 0) x)) ≠ 0 := by
  have e := d.ok.JJ i
  have van := d.cut.off hi (A (G 0) (A (G 0) x))
  simp only [rows] at van
  rw [twice d.shape,van,zero_add] at e
  exact mul_ne_zero_iff.mp e

theorem diag (d : Shifted A B x y u v C) (hi : i ≠ 0) :
    v (B (F i) y) ≠ 0 ∧
    Only (rows C (B (G 0) u)) (A (F i) (A (G 0) (A (G 0) x))) i := by
  apply Only.scale
  intro k
  have e := d.ok.JJM i k
  simp only [rows] at e
  rw [twice d.shape,d.clear hi,zero_add] at e
  exact e

theorem basis (d : Shifted A B x y u v C) (l : Test)
    (e : ∀ k : K, k ≠ 0 → l (A (F k) (A (G 0) (A (G 0) x))) = 0)
    (z : V) : l z = 0 := by
  have e₁ := (d.diag (i := 1) (by decide)).2
  have e₂ := (d.diag (i := 2) (by decide)).2
  exact plane e₁.on (e₂.off (j := 1) (by decide)) e₂.nz (e 1 (by decide)) (e 2 (by decide)) z

theorem redZero (d : Shifted A B x y u v C) (z : V) : C 0 (B (G 0) u) z = 0 :=
  d.basis (C 0 (B (G 0) u)) (fun _ hk => (d.diag hk).2.off hk) z

theorem markLine (d : Shifted A B x y u v C) : Along (A (G 0) x) (A U x) := by
  by_contra ind
  apply d.cut.hit.on
  apply d.basis
  intro k hk
  let M := A (F k)
  let N := B (F k)
  let H := B (G 0)
  let T := B (F 0)
  let p := A (G 0) x
  have first (z : V) : C 0 (H (N y)) (M z) = 0 :=
    notAlong (f := (C 0 (H (N y))).comp M) d.start.np ind
      ((d.ok.JM k).off hk) ((d.ok.QM d.shape k).off hk) z
  have second (z : V) : C 0 (H (N (N y))) (M (M z)) = 0 :=
    notAlong (f := ((C 0 (H (N (N y)))).comp M).comp M) d.start.np ind
      ((d.ok.JMM k).off hk) ((d.ok.QMM d.shape k).off hk) z
  obtain ⟨a,b,step⟩ := d.shape.colour k hk
  have pos : C k (H (N (N y))) (M (M p)) ≠ 0 := (d.ok.JMM k).on
  have eq (c : K) (z : V) : C c (H (N (N y))) (M z) =
      b (N y) * C c (H a) (M z) := by
    exact (shiftAdd (C := C) (B := B) (step (N y)) c (M z)).trans
      (by rw [show C c (B (G 0) (B (F 0) (N y))) (M z) = 0 from d.clear hk c z,zero_add])
  rw [eq] at pos
  have vanish (z : V) : C 0 (H a) (M (M z)) = 0 := by
    have e := second z
    rw [eq] at e
    exact (mul_eq_zero.mp e).resolve_left (left_ne_zero_of_mul pos)
  have once (z : V) : C 0 (H a) (M z) = 0 := by
    by_cases sm : Small M
    · exact sm (M p) (d.ok.JMM k).nz z _ (vanish p)
    · exact spread (f := (C 0 (H a)).comp M) sm vanish z
  let w := A (G 0) p
  have e := shiftAdd (C := C) (B := B) (step y) 0 (M w)
  change C 0 (H (N y)) (M w) = C 0 (H (T y)) (M w) + b y * C 0 (H a) (M w) at e
  rw [first,once,mul_zero,add_zero] at e
  exact e.symm

theorem outside (d : Shifted A B x y u v C) : ¬ Along (A D (A (G 0) x)) (A (G 0) x) :=
  fun h => d.start.wide d.start.blank d.start.qu d.active (h.trans d.markLine)

theorem narrow (d : Shifted A B x y u v C) (hi : i ≠ 0) (sm : Small (A (F i)))
    (z : V) : Along (A D (A (G 0) x)) (A (F i) z) :=
  d.start.narrow (d.start.colour i hi) sm (d.ok.alive i) d.active z

theorem someWide (d : Shifted A B x y u v C) :
    ∃ k : K, k ≠ 0 ∧ ¬ Small (A (F k)) := by
  by_contra! h
  have e1 := (d.diag (i := 1) (by decide)).2
  have e2 := (d.diag (i := 2) (by decide)).2
  let z := A (G 0) (A (G 0) x)
  have h1 := d.narrow (i := 1) (by decide) (h 1 (by decide)) z
  have h2 := d.narrow (i := 2) (by decide) (h 2 (by decide)) z
  exact e1.on (((h2.symm e2.nz).trans h1) _ (e2.off (j := 1) (by decide)))

end Shifted

namespace Shifted

theorem clearWide (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) (k : K) (z : V) :
    C k (B (G 0) (B (F 0) (B (F i) y))) z = 0 :=
  spread wide (d.clear hi k) z

theorem wrong (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (ne : i ≠ j) (wide : ¬ Small (A (F i))) (z : V) :
    C j (B (G 0) (B (F i) y)) z = 0 := by
  let M := A (F i)
  let N := B (F i)
  let T := B (F 0)
  let H := B (G 0)
  let p := A (G 0) x
  let S := M p
  let E := M S
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have eq (k : K) : C k (H (N (N y))) E = b (N y) * C k (H a) E := by
    have e := shiftAdd (C := C) (B := B) (step (N y)) k E
    rw [d.clearWide hi wide,zero_add] at e
    exact e
  have pos : C i (H (N (N y))) E ≠ 0 := (d.ok.JMM i).on
  rw [eq] at pos
  have erase (k : K) (nk : i ≠ k) : C k (H (N y)) E = C k (H (T y)) E := by
    have vanish : C k (H (N (N y))) E = 0 := (d.ok.JMM i).off nk
    rw [eq] at vanish
    have killed := (mul_eq_zero.mp vanish).resolve_left (left_ne_zero_of_mul pos)
    have e := shiftAdd (C := C) (B := B) (step y) k E
    change C k (H (N y)) E = C k (H (T y)) E + b y * C k (H a) E at e
    rwa [killed,mul_zero,add_zero] at e
  have ind : ¬ Along S E := by
    intro h
    have hp : Along p S := pull wide h
    have zero : C 0 (H (N y)) E = 0 := h _ ((d.ok.JM i).off hi)
    rw [erase 0 hi] at zero
    have neE : E ≠ 0 := (d.ok.JMM i).nz
    exact d.cut.live d.outside (((hp.trans h).symm neE) _ zero)
  have ej : C j (H (N y)) E = 0 := (erase j ne).trans (d.cut.off hj E)
  exact notAlong (d.ok.JM i).nz ind ((d.ok.JM i).off ne) ej z

theorem cold (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (ne : i ≠ j) (wide : ¬ Small (A (F i))) :
    C j u (A (F i) (A (F 0) x)) = 0 := by
  have e := d.wrong hi hj ne wide (A (F i) (A (F 0) x))
  rw [shifted d.shape,d.ok.RM hi,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (d.diag hi).1

theorem hot (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (ne : i ≠ j) (wide : ¬ Small (A (F i))) :
    C j u (A (F i) (A (G 0) (A (F 0) x))) ≠ 0 := by
  let M := A (F i)
  let J := A (G 0)
  let N := B (F i)
  let H := B (G 0)
  let r := A (F 0) x
  let p := J x
  let w := M (J r)
  have ng : C j (H u) w ≠ 0 := by
    intro h
    have eq : Along (M (J p)) (M (J r)) :=
      sameKer (d.head hj).2 (d.diag hi).2.nz ((d.diag hi).2.off ne) h
    exact d.start.diff ((pull d.start.jg (pull wide eq)).symm d.start.nr)
  have pos : C j (H (H (N y))) w ≠ 0 := by
    have e := twice (C := C) d.shape j (N y) w
    rw [d.clearWide hi wide,zero_add] at e
    rw [e]
    exact mul_ne_zero (d.diag hi).1 ng
  have e := shifted (C := C) d.shape j (H (N y)) w
  have zero : C j (B (F 0) (H (N y))) w = 0 := d.ok.RJM hi j
  rw [zero,zero_add] at e
  rw [e] at pos
  exact right_ne_zero_of_mul pos

theorem secondRed (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) : ¬ Along (A (F 0) x) (A (G 0) (A (F 0) x)) := by
  obtain ⟨j,hj,ne⟩ := twoOthers i
  exact fun h => d.hot hi hj ne wide ((h.map (A (F i))) _ (d.cold hi hj ne wide))


end Shifted

theorem Works.M (ok : Works A B x y C) (i : K) :
    Only (rows C (B (F i) y)) (A (F i) x) i := ok.single i

theorem Works.MM (ok : Works A B x y C) (i : K) :
    Only (rows C (B (F i) (B (F i) y))) (A (F i) (A (F i) x)) i := ok.duo i

theorem Works.MN (ok : Works A B x y C) (ne : i ≠ j) :
    ∀ k, C k (B (F i) (B (F j) y)) (A (F j) (A (F i) x)) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i,F j] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : j = k := Option.some.inj ((h (F j) (by simp)).resolve_left (by simp))
  exact ne (e.trans f.symm)

theorem Works.JPR (ok : Works A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (G 0) (B (F 0) (B (F 0) y))) (A (F 0) (A D (A (G 0) x))) = 0 := by
  intro k
  have e : C k (B (G 0) (B D (B (F 0) y))) (A (F 0) (A D (A (G 0) x))) = 0 := by
    by_contra hn
    have h := (ok [G 0,D,F 0] (by simp [F,G,D]) (by simp) k).mp hn
    simp [good,G,D] at h
  rw [s.blank] at e
  exact e

namespace Shifted

/- Two kept letters cannot both preserve the starting line. -/
theorem trap (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (red : Along x (A (F 0) x)) (keep : Along x (A (F i) x)) : False := by
  have line := red.trans (red.map (A (F 0)))
  have first := (d.ok.M 0).move (red.symm d.start.nr) d.start.nx
  have second := (d.ok.M i).move (keep.symm (d.ok.alive i)) d.start.nx
  have again := d.ok.RR.move (line.symm d.ok.RR.nz) d.start.nx
  have off (k : K) : C k (B (F i) (B (F 0) y)) x = 0 :=
    (red.symm d.start.nr) _ (((keep.symm (d.ok.alive i)).map (A (F 0))) _ (d.ok.MR hi k))
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have pos := second.on
  have zero := first.off hi.symm
  have neg := again.off hi.symm
  simp only [rows] at pos zero neg
  rw [added (step _),zero,zero_add] at pos
  have h := off i
  rw [added (step _),neg,zero_add] at h
  have nz := (mul_eq_zero.mp h).resolve_right (right_ne_zero_of_mul pos)
  have no := off 0
  rw [step,nz,zero_smul,add_zero] at no
  exact again.on no

theorem firstZero (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) : v (B (F 0) y) = 0 := by
  obtain ⟨j,hj,ne⟩ := twoOthers i
  by_contra nv
  have live := d.hot hi hj ne wide
  have off : C j u (A (F 0) (A (F 0) x)) = 0 := by
    have e : C j (B (G 0) (B (F 0) y)) (A (F 0) (A (F 0) x)) = 0 := d.cut.off hj _
    rw [shifted d.shape,show C j (B (F 0) (B (F 0) y)) (A (F 0) (A (F 0) x)) = 0 from
      d.ok.RR.off hj.symm,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left nv
  have red : Along x (A (F 0) x) := by
    apply d.start.ker
    by_contra nz
    have e : C j (B (G 0) (B (F 0) y)) (A D (A (F 0) x)) = 0 := d.cut.off hj _
    rw [shifted d.shape,d.ok.RP d.shape,zero_add] at e
    have dep := sameKer live nz ((mul_eq_zero.mp e).resolve_left nv) off
    exact d.ok.RR.on (dep _ (d.ok.RP d.shape 0))
  have dep := sameKer live d.ok.RR.nz off (d.cold hi hj ne wide)
  exact d.trap hi red ((red.trans (red.map (A (F 0)))).trans
    (dep.trans ((red.symm d.start.nr).map (A (F i)))))

theorem equal (d : Shifted A B x y u v C) :
    B (G 0) (B (F 0) y) = B (F 0) (B (F 0) y) := by
  obtain ⟨i,hi,wide⟩ := d.someWide
  rw [d.shape.step,d.firstZero hi wide,zero_smul,add_zero]

theorem plainCut (d : Shifted A B x y u v C) :
    Cut (rows C (B (F 0) (B (F 0) y))) (A (F 0) (A (G 0) x)) (A D (A (G 0) x)) := by
  have e := d.cut
  rw [d.equal] at e
  exact e

/- At the next length, the words 000, 0D0 and 0GD on the one hand
   and G00 and GD0 on the other determine the same red test whenever
   the red image of the blank line is nonzero. -/
theorem secondZero (d : Shifted A B x y u v C)
    (nz : A (F 0) (A D (A (G 0) x)) ≠ 0) :
    v (B (F 0) (B (F 0) y)) = 0 := by
  obtain ⟨i,hi,wide⟩ := d.someWide
  obtain ⟨j,hj,ne⟩ := twoOthers i
  let z := A (F i) (A (G 0) (A (F 0) x))
  have off : C j (B (F 0) (B (F 0) (B (F 0) y))) z = 0 := by
    by_cases h : A D (A (F 0) x) = 0
    · have hp : A D (A (G 0) (A (F 0) x)) ≠ 0 := fun e => d.secondRed hi wide
        (((d.start.ker _ h).symm d.start.nr).trans (d.start.ker _ e))
      have die := d.ok.RJP d.shape
      rw [d.equal] at die
      exact (d.ok.RRR.cut hp die).off hj z
    · have n := ((d.start.small _ h (A (G 0) x)).map (A (F 0))).ne nz
      exact (d.ok.RRR.cut n (d.ok.RPR d.shape)).off hj z
  have dead : C j (B (G 0) (B (F 0) (B (F 0) y))) z = 0 :=
    (d.ok.JRR.cut nz (d.ok.JPR d.shape)).off hj z
  rw [shifted d.shape,off,zero_add] at dead
  exact (mul_eq_zero.mp dead).resolve_right (d.hot hi hj ne wide)

theorem fixedT (d : Shifted A B x y u v C) :
    Along (A D (A (G 0) x)) (A (F 0) (A D (A (G 0) x))) := by
  let R := A (F 0)
  let J := A (G 0)
  let P := A D
  let r := R x
  let p := J x
  let t := P p
  by_cases nz : R t = 0
  · exact fun f _ => by change f (R t) = 0;rw [nz,map_zero]
  have e : B (G 0) (B (F 0) (B (F 0) y)) = B (F 0) (B (F 0) (B (F 0) y)) := by
    rw [d.shape.step,d.secondZero nz,zero_smul,add_zero]
  have kill (k : K) : C k (B (F 0) (B (F 0) (B (F 0) y))) t = 0 := by
    by_cases h₁ : P (J r) = 0
    · by_cases h₂ : P (R r) = 0
      · have live : P (R p) ≠ 0 := by
          intro h₃
          obtain ⟨i,hi,wide⟩ := d.someWide
          have hr : P r ≠ 0 := fun h => d.secondRed hi wide
            (((d.start.ker _ h).symm d.start.nr).trans (d.start.ker _ h₁))
          obtain ⟨l,hl⟩ := separate hr
          exact hl (notAlong (f := (l.comp P).comp R) d.start.nr d.start.diff
            ((congrArg l h₂).trans (map_zero l)) ((congrArg l h₃).trans (map_zero l)) x)
        have vanish := d.ok.JRP d.shape k
        rw [e] at vanish
        exact d.start.small _ live _ _ vanish
      · exact d.start.small _ h₂ _ _ (d.ok.RRP d.shape k)
    · have vanish := d.ok.RJP d.shape k
      rw [d.equal] at vanish
      exact d.start.small _ h₁ _ _ vanish
  have dead := d.ok.JPR d.shape 0
  rw [e] at dead
  exact sameKer d.ok.RRR.on d.active (kill 0) dead

end Shifted

namespace Shifted

theorem redOutside (d : Shifted A B x y u v C) :
    ¬ Along (A D (A (G 0) x)) (A (F 0) x) :=
  fun hit => d.ok.RR.on ((d.fixedT.trans (hit.map (A (F 0)))) _ (d.plainCut.zero 0))

theorem outsideR (d : Shifted A B x y u v C)
    (out : ¬ Along (A D (A (G 0) x)) p) :
    ¬ Along (A D (A (G 0) x)) (A (F 0) p) := by
  intro hit
  apply out
  exact sameKer (f := (C 0 (B (F 0) (B (F 0) y))).comp (A (F 0))) (p := A (F 0) x)
    d.ok.RR.on d.active (d.fixedT _ (d.plainCut.zero 0)) (hit _ (d.plainCut.zero 0))

variable {a : W n} {b : W n →ₗ[ℤ] ℤ}

theorem firstWeight (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (step : ∀ s, B (F i) s = B (F 0) s + b s • a) : b y ≠ 0 := by
  intro h
  have pos := (d.ok.JM i).on
  rw [step,h,zero_smul,add_zero] at pos
  exact pos (d.cut.off hi _)

theorem secondWeight (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i)))
    (step : ∀ s, B (F i) s = B (F 0) s + b s • a) : b (B (F i) y) ≠ 0 := by
  intro h
  have pos := (d.ok.JMM i).on
  rw [step (B (F i) y),h,zero_smul,add_zero] at pos
  exact pos (d.clearWide hi wide _ _)

/- The kept change must affect a nonred row. If not, testing the
   other row on the double letter identifies its incoming line with
   the red line, where the desired row is zero as well. -/
theorem nonred (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) (step : ∀ s, B (F i) s = B (F 0) s + b s • a)
    (zero : ∀ k : K, k ≠ 0 → ∀ z, C k a z = 0) : False := by
  obtain ⟨j,hj,ne⟩ := twoOthers i
  have off := (d.ok.MM i).off ne
  have hit := (d.ok.MM i).on
  simp only [rows] at off hit
  rw [added (step _),zero j hj,mul_zero,add_zero] at off
  rw [added (step _),zero i hi,mul_zero,add_zero] at hit
  have die := d.wrong hi hj ne wide (A (F i) (A (F i) x))
  rw [shifted d.shape,off,zero_add] at die
  have dep := sameKer (d.hot hi hj ne wide) (image_ne wide d.start.nr)
    (d.cold hi hj ne wide) ((mul_eq_zero.mp die).resolve_left (d.diag hi).1)
  exact hit (dep _ (d.ok.RM hi i))

theorem onLine (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) : Along x (A (F i) x) := by
  apply d.start.ker
  by_contra nz
  have off (k : K) : C k (B (F i) (B (F 0) y)) (A D (A (G 0) x)) = 0 :=
    d.start.small _ nz _ _ (d.ok.MP d.shape i k)
  have out := d.outsideR (d.start.wide (d.start.colour i hi) wide d.active)
  have dead (k : K) : ∀ z, C k (B (F i) (B (F 0) y)) z = 0 :=
    notAlong d.active out (off k) (d.ok.MR hi k)
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have nv : b (B (F 0) y) ≠ 0 := by
    intro h
    have kill := dead 0 (A (F 0) (A (F 0) x))
    rw [step,h,zero_smul,add_zero] at kill
    exact d.ok.RR.on kill
  apply d.nonred hi wide step
  intro k hk z
  have eq := dead k z
  have offk : C k (B (F 0) (B (F 0) y)) z = 0 := d.plainCut.off hk z
  rw [added (step _),offk,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left nv

theorem once (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) : Only (rows C (B (F i) y)) x i :=
  (d.ok.M i).move ((d.onLine hi wide).symm (d.ok.alive i)) d.start.nx

theorem again (d : Shifted A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) : Only (rows C (B (F i) (B (F i) y))) x i := by
  have h := d.onLine hi wide
  exact (d.ok.MM i).move ((h.trans (h.map (A (F i)))).symm (d.ok.MM i).nz) d.start.nx

theorem mixed (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j)
    (wi : ¬ Small (A (F i))) (wj : ¬ Small (A (F j))) (k : K) :
    C k (B (F j) (B (F i) y)) x = 0 :=
  ((d.onLine hi wi).trans ((d.onLine hj wj).map (A (F i)))).symm
    (image_ne wi (d.ok.alive j)) _ (d.ok.MN ne.symm k)

end Shifted

/- Compare the red row and row j on i, j, ii and ji. The two
   columns differ from their base columns in the same directions. -/
theorem crossed {r s a b l m c d e f g h : ℤ}
    (na : c ≠ 0) (ra : r + a * l = 0) (rb : r + b * m = 0)
    (sa : s + c * l = 0) (sb : s + d * m = 0)
    (ea : e + a * g = 0) (eb : e + b * h ≠ 0)
    (fa : f + c * g = 0) (fb : f + d * h = 0) : r = 0 := by
  by_contra nr
  have nm : m ≠ 0 := by
    intro eq
    rw [eq,mul_zero,add_zero] at rb
    exact nr rb
  have one : a * l = b * m := add_left_cancel (ra.trans rb.symm)
  have two : c * l = d * m := add_left_cancel (sa.trans sb.symm)
  have three : c * g = d * h := add_left_cancel (fa.trans fb.symm)
  have rel : c * b = a * d := by
    apply mul_right_cancel₀ nm
    calc
      c * b * m = c * (b * m) := mul_assoc _ _ _
      _ = c * (a * l) := by rw [one]
      _ = a * (c * l) := by ring
      _ = a * (d * m) := by rw [two]
      _ = a * d * m := (mul_assoc _ _ _).symm
  apply mul_ne_zero na eb
  calc
    c * (e + b * h) = c * e + c * b * h := by ring
    _ = c * e + a * d * h := by rw [rel]
    _ = c * e + a * (c * g) := by rw [three,mul_assoc]
    _ = c * (e + a * g) := by ring
    _ = 0 := by rw [ea,mul_zero]

namespace Shifted

theorem redBase (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j)
    (wi : ¬ Small (A (F i))) (wj : ¬ Small (A (F j))) : C 0 (B (F 0) y) x = 0 := by
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  obtain ⟨a',b',step'⟩ := d.shape.colour j hj
  have ra := (d.once hi wi).off hi
  have rb := (d.once hj wj).off hj
  have sa := (d.again hi wi).off hi
  have sb := d.mixed hi hj ne wi wj 0
  have ea := (d.once hi wi).off ne
  have eb := (d.once hj wj).on
  have fa := (d.again hi wi).off ne
  have fb := d.mixed hi hj ne wi wj j
  simp only [rows] at ra rb sa ea eb fa
  rw [added (step _)] at ra sa ea fa
  rw [added (step' _)] at rb sb eb fb
  exact crossed (d.secondWeight hi wi step) ra rb sa sb ea eb fa fb

theorem redVan (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j)
    (wi : ¬ Small (A (F i))) (wj : ¬ Small (A (F j))) (z : V) :
    C 0 (B (F 0) (B (F i) y)) z = 0 := by
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have one := (d.once hi wi).off hi
  have two := (d.again hi wi).off hi
  simp only [rows] at one two
  rw [added (step _),d.redBase hi hj ne wi wj,zero_add] at one
  rw [added (step _),(mul_eq_zero.mp one).resolve_left (d.firstWeight hi step),
    mul_zero,add_zero] at two
  have ind : ¬ Along x (A (F i) (A (F 0) x)) := by
    intro hit
    have line := pull wi (((d.onLine hi wi).symm (d.ok.alive i)).trans hit)
    exact d.trap hi line (d.onLine hi wi)
  exact notAlong d.start.nx ind two (d.ok.RM hi 0) z

end Shifted

namespace Shifted

theorem markWeight (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j)
    (wi : ¬ Small (A (F i))) : v (B (G 0) (B (F i) y)) ≠ 0 := by
  let w := A (F i) (A (G 0) (A (F 0) x))
  have pos : C j (B (G 0) u) w ≠ 0 := by
    intro h
    have eq := sameKer (d.head hj).2 (d.diag hi).2.nz ((d.diag hi).2.off ne) h
    exact d.start.diff ((pull d.start.jg (pull wi eq)).symm d.start.nr)
  have hit := twice (C := C) d.shape j (B (F i) y) w
  rw [d.clearWide hi wi,zero_add] at hit
  have live := mul_ne_zero (d.diag hi).1 pos
  rw [← hit,shifted d.shape,d.ok.RJM hi,zero_add] at live
  exact left_ne_zero_of_mul live

theorem redAbsent (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j)
    (wi : ¬ Small (A (F i))) (wj : ¬ Small (A (F j))) (z : V) :
    C 0 u z = 0 := by
  have first := (d.ok.JM i).off hi
  simp only [rows] at first
  rw [shifted d.shape,d.redVan hi hj ne wi wj,zero_add] at first
  have kill₁ := (mul_eq_zero.mp first).resolve_left (d.diag hi).1
  let w := A (F i) (A (G 0) (A (F 0) x))
  have second := shifted (C := C) d.shape 0 (B (G 0) (B (F i) y)) w
  rw [twice d.shape,d.clearWide hi wi,d.redZero,mul_zero,add_zero,d.ok.RJM hi,zero_add] at second
  have kill₂ := (mul_eq_zero.mp second.symm).resolve_left (d.markWeight hi hj ne wi)
  have ind : ¬ Along (A (F i) (A (G 0) x)) w :=
    fun h => d.trap hi (pull d.start.jg (pull wi h)) (d.onLine hi wi)
  exact notAlong (d.ok.JM i).nz ind kill₁ kill₂ z

theorem twoWide (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j)
    (wi : ¬ Small (A (F i))) (wj : ¬ Small (A (F j))) : False := by
  obtain ⟨m,step⟩ := ShiftOfZero d.shape hi _ (d.firstZero hi wi)
  have dead : C 0 (B (G i) (B (F 0) y)) (A (F 0) x) = 0 := by
    rw [added step,d.redAbsent hi hj ne wi wj,mul_zero,add_zero]
    exact ((d.onLine hi wi).symm (d.ok.alive i)).map (A (F 0)) _ (d.ok.MR hi 0)
  have nz : A D (A (G i) x) ≠ 0 := fun h =>
    (d.ok.HR i).on (((d.start.ker _ h).map (A (F 0))) _ dead)
  have kill : C 0 (B (G i) (B (F 0) y)) (A D (A (G 0) x)) = 0 :=
    d.start.small _ nz _ _ (d.ok.HP d.shape i 0)
  exact (d.ok.HR i).on (notAlong d.active d.redOutside kill dead _)

end Shifted

/- If just one colour map has rank two, the two nonred entries
   together distinguish every nonzero vector at the flag direction. -/
def Detects (C : Out n) (u : W n) : Prop :=
  ∀ z : V, (∀ k : K, k ≠ 0 → C k u z = 0) → z = 0

theorem Detects.remove (e : Detects C u) {a b : W n} {d : ℤ}
    (eq : b = a + d • u) {z : V} (nz : z ≠ 0)
    (ea : ∀ k : K, k ≠ 0 → C k a z = 0) (eb : ∀ k : K, k ≠ 0 → C k b z = 0) :
    b = a := by
  by_cases hd : d = 0
  · rw [eq,hd,zero_smul,add_zero]
  apply False.elim
  apply nz
  apply e
  intro k hk
  have v := eb k hk
  rw [added eq,ea k hk,zero_add] at v
  exact (mul_eq_zero.mp v).resolve_left hd

namespace Shifted

theorem flagOnly (d : Shifted A B x y u v C) {z : W n}
    (hit : Only (rows C (B (G 0) z)) t j) (off : ∀ k, C k (B (F 0) z) t = 0) :
    Only (rows C u) t j := by
  apply (Only.scale (d := v z) (g := rows C u) (p := t) (i := j) ?_).2
  intro k
  have e := hit k
  simp only [rows] at e
  rw [shifted d.shape,off,zero_add] at e
  exact e

theorem thinOnly (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (wi : ¬ Small (A (F i))) (sj : Small (A (F j))) :
    Only (rows C u) (A D (A (G 0) x)) j := by
  let r := A (F 0) x
  let J := A (G 0)
  let M := A (F j)
  by_cases e : M r = 0
  · have nz : M (J r) ≠ 0 := by
      intro ez
      obtain ⟨l,nl⟩ := separate (d.ok.alive j)
      exact nl (notAlong (f := l.comp M) d.start.nr (d.secondRed hi wi)
        ((congrArg l e).trans (map_zero l)) ((congrArg l ez).trans (map_zero l)) x)
    have h := d.ok.JJM j
    apply d.flagOnly (h.move ((d.narrow hj sj _).symm h.nz) d.active)
    exact fun k => (d.narrow hj sj (J r)).symm nz _ (d.ok.RJM hj k)
  · have h := d.ok.JM j
    apply d.flagOnly (h.move ((d.narrow hj sj _).symm h.nz) d.active)
    exact fun k => (d.narrow hj sj r).symm e _ (d.ok.RM hj k)

theorem thinDetect (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (ne : i ≠ j) (wi : ¬ Small (A (F i))) (sj : Small (A (F j))) :
    Detects C u := by
  let J := A (G 0)
  let p := J x
  let z := J (A (F 0) x)
  let t := A D p
  let H := B (G 0)
  let T := B (F 0)
  have cut := d.cut
  have e := d.thinOnly hi hj wi sj
  have outside : ¬ Along t z := by
    intro line
    have e₁ : C 0 (H (T y)) z = 0 := line _ (cut.zero 0)
    have e₂ : C 0 u z = 0 := line _ (e.off hj)
    have h := shifted (C := C) d.shape 0 (B (G 0) y) z
    rw [twice d.shape,d.redZero,mul_zero,add_zero,e₂,mul_zero,add_zero] at h
    exact d.ok.RJ.on (h.symm.trans e₁)
  have gt : C i (H u) t = 0 := by
    have a := (d.diag hj).2
    exact (d.narrow hj sj _).symm a.nz _ (a.off ne.symm)
  have gz : C i (H u) z ≠ 0 := fun h =>
    outside (sameKer (d.head hi).2 d.active gt h)
  have uz : C i u z ≠ 0 := by
    intro hz
    have h := shifted (C := C) d.shape i (B (G 0) y) z
    have off : C i (B (F 0) (B (G 0) y)) z = 0 := d.ok.RJ.off hi.symm
    have vanish : C i (B (G 0) (B (F 0) y)) z = 0 := cut.off hi z
    rw [twice d.shape,vanish,zero_add,off,hz,mul_zero,add_zero] at h
    exact mul_ne_zero (d.head hi).1 gz h
  exact fun _ h => detect uz (e.off ne.symm) e.on (h i hi) (h j hj)

theorem zeroRow (d : Shifted A B x y u v C) (inj : Detects C u) :
    v (B (F 0) y) = 0 := by
  by_contra hn
  apply d.ok.RR.nz
  apply inj
  intro k hk
  let z := A (F 0) (A (F 0) x)
  have e : C k (B (G 0) (B (F 0) y)) z = 0 := d.cut.off hk z
  have h : C k (B (F 0) (B (F 0) y)) z = 0 := d.ok.RR.off hk.symm
  rw [shifted d.shape,h,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left hn

end Shifted

namespace Shifted

theorem redImage (d : Shifted A B x y u v C) (inj : Detects C u) (hi : i ≠ 0) :
    Along (A D (A (G 0) x)) (A (F 0) (A (F i) x)) := by
  let R := A (F 0)
  let P := A D
  let a := A (F i) x
  let b := A (G i) x
  let t := P (A (G 0) x)
  let z := B (F i) (B (F 0) y)
  let z' := B (G i) (B (F 0) y)
  have hit : Only (rows C z') (R b) 0 := d.ok.HR i
  have off : ∀ k, C k z (R a) = 0 := d.ok.MR hi
  obtain ⟨m,hm⟩ := ShiftOfZero d.shape hi _ (d.zeroRow inj)
  have diff : z' = z + m • u := hm
  by_contra ind
  have na : R a ≠ 0 := by
    intro h
    exact ind (fun l _ => by change l (R a) = 0; rw [h,map_zero])
  have impossible (h : ∀ k, C k z (R b) = 0) : False := by
    have eq := inj.remove diff hit.nz (fun k _ => h k) (fun _ hk => hit.off hk.symm)
    exact hit.on (by change C 0 z' (R b) = 0; rw [eq,h])
  by_cases pa : P a = 0
  · by_cases pb : P b = 0
    · have h : Along a b := ((d.start.ker a pa).symm (d.ok.alive i)).trans (d.start.ker b pb)
      exact impossible (fun k => h.map R _ (off k))
    have cut := hit.cut d.active (fun k => d.start.small b pb _ _ (d.ok.HP d.shape i k))
    have eq := inj.remove diff na (fun k _ => off k) (fun _ hk => cut.off hk _)
    exact cut.live ind (by change C 0 z' (R a) = 0; rw [eq,off])
  · have vanish : ∀ k, C k z t = 0 := fun k => d.start.small a pa _ _ (d.ok.MP d.shape i k)
    exact impossible (fun k => notAlong d.active ind (vanish k) (off k) (R b))

theorem oneWide (d : Shifted A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (ne : i ≠ j) (wi : ¬ Small (A (F i))) (sj : Small (A (F j))) : False := by
  have inj := d.thinDetect hi hj ne wi sj
  have ind : ¬ Along (A (F j) x) (A (F i) x) :=
    fun h => d.start.wide (d.start.colour i hi) wi d.active ((d.narrow hj sj x).trans h)
  let l := C 0 (B (G 0) (B (F 0) y))
  have keep (k : K) (hk : k ≠ 0) : l (A (F 0) (A (F k) x)) = 0 :=
    d.redImage inj hk l (d.cut.zero 0)
  exact d.cut.hit.on (notAlong (f := l.comp (A (F 0))) (d.ok.alive j) ind
    (keep j hj) (keep i hi) (A (G 0) x))

theorem impossible
    (d : Shifted A B x y u v C) : False := by
  obtain ⟨r,hr,wide⟩ := d.someWide
  obtain ⟨k,hk,ne⟩ := twoOthers r
  by_cases sm : Small (A (F k))
  · exact d.oneWide hr hk ne wide sm
  · exact d.twoWide hr hk ne wide sm

end Shifted

/- Second configuration. The first marked red preserves the initial
   line. We will need only tests on three letters. -/
structure Fixed (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) : Prop where
  start : Start A x
  shape : ShapeB B u v
  ok : Works A B x y C
  held : A D (A (G 0) x) = 0

theorem noRays (g : K → Test) {z : V} (nz : z ≠ 0)
    (van : ∀ i : K, i ≠ 0 → g i z = 0)
    (diag : ∀ i : K, i ≠ 0 → ∃ (w : V) (r : ℤ),
      ∀ k : K, k ≠ 0 → (r * g k w ≠ 0 ↔ i = k)) : False := by
  obtain ⟨a,m,ha⟩ := diag 1 (by decide)
  obtain ⟨b,n,hb⟩ := diag 2 (by decide)
  have g₁ := right_ne_zero_of_mul ((ha 1 (by decide)).mpr rfl)
  have good := (hb 2 (by decide)).mpr rfl
  have g₂ := right_ne_zero_of_mul good
  have off : g 1 b = 0 := by
    by_contra hn
    have e := (hb 1 (by decide)).mp (mul_ne_zero (left_ne_zero_of_mul good) hn)
    exact (by decide : (2 : K) ≠ 1) e
  exact nz (detect g₁ off g₂ (van 1 (by decide)) (van 2 (by decide)))

namespace Fixed

theorem same (d : Fixed A B x y u v C) : Along x (A (G 0) x) :=
  d.start.ker _ d.held

theorem active (d : Fixed A B x y u v C) : A D (A (F 0) x) ≠ 0 :=
  fun e => d.start.diff (((d.start.ker _ e).symm d.start.nr).trans d.same)

theorem preserve (d : Fixed A B x y u v C) (nz : A D p ≠ 0) :
    A D (A (G 0) p) ≠ 0 := by
  intro e
  have h := (d.same.symm d.start.np).trans (d.start.ker _ e)
  exact nz (line_of_zero ((pull d.start.jg h).map (A D)) d.start.px)

theorem cut (d : Fixed A B x y u v C) :
    Cut (rows C (B (F 0) (B (F 0) y))) (A (F 0) (A (F 0) x)) (A D (A (F 0) x)) :=
  d.ok.RR.cut d.active (d.ok.RP d.shape)

theorem clear (d : Fixed A B x y u v C) (hi : i ≠ 0) (k : K) (z : V) :
    C k (B (F 0) (B (F 0) (B (F i) y))) (A (F i) z) = 0 :=
  d.cut.kill (f := (C k (B (F 0) (B (F 0) (B (F i) y)))).comp (A (F i)))
    (d.ok.RRM hi k) (d.ok.RPM d.shape i k) z

theorem firstCut (d : Fixed A B x y u v C) :
    Cut (rows C (B (G 0) (B (F 0) (B (F 0) y))))
      (A (F 0) (A (F 0) (A (G 0) x))) (A D (A (F 0) x)) := by
  apply d.ok.JRR.cut d.active
  intro k
  exact (((d.same.symm d.start.np).map (A (F 0))).map (A D)) _ (d.ok.JRP d.shape k)

theorem middleCut (d : Fixed A B x y u v C) :
    Cut (rows C (B (F 0) (B (G 0) (B (F 0) y))))
      (A (F 0) (A (G 0) (A (F 0) x))) (A D (A (G 0) (A (F 0) x))) :=
  d.ok.RJR.cut (d.preserve d.active) (d.ok.RJP d.shape)

theorem three (d : Fixed A B x y u v C) (hi : i ≠ 0) (z : V) :
    C i (B (F 0) (B (F 0) (B (F 0) y))) z = 0 := by
  by_cases e : A D (A (F 0) (A (F 0) x)) = 0
  · have nz : A (F 0) (A D (A (F 0) x)) ≠ 0 := by
      intro h
      have sm := small_of_ker d.active h
      have line := sm x d.start.nr (A (F 0) x)
      exact d.active (line_of_zero ((line.symm d.ok.RR.nz).map (A D)) e)
    exact (d.ok.RRR.cut nz (d.ok.RPR d.shape)).off hi z
  · exact (d.ok.RRR.cut e (d.ok.RRP d.shape)).off hi z

end Fixed

namespace Fixed

theorem firstZero (d : Fixed A B x y u v C) : v (B (F 0) y) = 0 := by
  by_contra nv
  let T := B (F 0)
  let H := B (G 0)
  have er (k : K) (hk : k ≠ 0) : C k u (A (F 0) x) = 0 := by
    have e : C k (B (G 0) (B (F 0) y)) (A (F 0) x) = 0 :=
      ((d.same.symm d.start.np).map (A (F 0))) _ (d.ok.JR.off hk.symm)
    have h : C k (B (F 0) (B (F 0) y)) (A (F 0) x) = 0 := d.cut.off hk _
    rw [shifted d.shape,h,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left nv
  have vanish (k : K) (hk : k ≠ 0) (z : V) : C k (B (F 0) u) z = 0 := by
    have e := d.middleCut.off hk z
    simp only [rows] at e
    rw [d.shape.step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,d.three hk,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left nv
  apply noRays (rows C u) d.start.nr er
  intro l hl
  let w := A (F l) (A (G 0) (A (G 0) x))
  let b := B (F l) y
  refine ⟨w,v (T b) + v b * v u,?_⟩
  intro k hk
  have e := d.ok.JJM l k
  simp only [rows] at e
  rw [twice d.shape,shifted d.shape,shifted d.shape,d.clear hl,vanish k hk,
    zero_add,zero_add] at e
  change (v (T b) + v b * v u) * C k u w ≠ 0 ↔ l = k
  rw [add_mul,mul_assoc]
  exact e

theorem equal (d : Fixed A B x y u v C) :
    B (G 0) (B (F 0) y) = B (F 0) (B (F 0) y) := by
  rw [d.shape.step,d.firstZero,zero_smul,add_zero]

theorem outside (d : Fixed A B x y u v C) :
    ¬ Along (A D (A (F 0) x)) (A (F 0) x) := by
  intro h
  have e := d.ok.JR.on
  simp only [rows] at e
  rw [d.equal] at e
  exact e ((h.trans (d.same.map (A (F 0)))) _ (d.cut.zero 0))

theorem head (d : Fixed A B x y u v C) (hi : i ≠ 0) :
    v y ≠ 0 ∧ C i (B (G 0) u) (A (G 0) (A (G 0) x)) ≠ 0 := by
  have e := d.ok.JJ i
  have van := d.cut.off hi (A (G 0) (A (G 0) x))
  simp only [rows] at van
  rw [twice d.shape,d.equal,van,zero_add] at e
  exact mul_ne_zero_iff.mp e

theorem flagLive (d : Fixed A B x y u v C) :
    ∃ (k : K) (z : V), k ≠ 0 ∧ C k u z ≠ 0 := by
  by_contra! h
  have van (k : K) (hk : k ≠ 0) : C k (B (G 0) u) (A (G 0) (A (F 0) x)) = 0 := by
    let z := A (G 0) (A (F 0) x)
    have e := shifted (C := C) d.shape k (B (G 0) y) z
    have t : C k (B (F 0) (B (G 0) y)) z = 0 := d.ok.RJ.off hk.symm
    have s : C k (B (F 0) (B (F 0) y)) z = 0 := d.cut.off hk z
    rw [twice d.shape,d.equal,s,zero_add,t,h k z hk,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (d.head hk).1
  apply noRays (rows C (B (G 0) u)) d.ok.RJ.nz van
  intro l hl
  let w := A (F l) (A (G 0) (A (G 0) x))
  refine ⟨w,v (B (F l) y),?_⟩
  intro k hk
  have e := d.ok.JJM l k
  simp only [rows] at e
  rw [twice d.shape,shifted d.shape,d.clear hl,h k _ hk,mul_zero,add_zero,zero_add] at e
  exact e

theorem secondZero (d : Fixed A B x y u v C) : v (B (F 0) (B (F 0) y)) = 0 := by
  obtain ⟨k,z,hk,hz⟩ := d.flagLive
  have e := d.firstCut.off hk z
  simp only [rows] at e
  rw [shifted d.shape,d.three hk,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_right hz

theorem fixedLine (d : Fixed A B x y u v C) :
    Along (A D (A (F 0) x)) (A (F 0) (A D (A (F 0) x))) := by
  apply d.firstCut.ker
  simp only [rows]
  rw [d.shape.step,d.secondZero,zero_smul,add_zero]
  exact d.ok.RPR d.shape 0

theorem keepOutside (d : Fixed A B x y u v C) (h : ¬ Along (A D (A (F 0) x)) p) :
    ¬ Along (A D (A (F 0) x)) (A (F 0) p) := by
  intro e
  let l := (C 0 (B (F 0) (B (F 0) y))).comp (A (F 0))
  have nx : l x ≠ 0 := d.cut.live d.outside
  exact h (sameKer nx d.active (d.fixedLine _ (d.cut.zero 0)) (e _ (d.cut.zero 0)))

end Fixed

namespace Fixed

theorem noShift (d : Fixed A B x y u v C) {a b : W n} {m : ℤ}
    (eq : b = a + m • u) (zero : ∀ k z, C k a z = 0) (hit : Cut (rows C b) p t) :
    False := by
  obtain ⟨k,z,hk,hz⟩ := d.flagLive
  have pos : C 0 b p ≠ 0 := hit.hit.on
  have neg : C k b z = 0 := hit.off hk z
  rw [added eq,zero,zero_add] at pos neg
  exact mul_ne_zero (left_ne_zero_of_mul pos) hz neg

theorem heldColour (d : Fixed A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) : A D (A (F i) x) = 0 := by
  let R := A (F 0)
  let e := A (F i) x
  let a := A (G i) x
  let t := A D (R x)
  let N := B (F i)
  let T := B (F 0)
  have out := d.start.wide (d.start.colour i hi) wide d.active
  by_contra pe
  by_cases pa : A D a = 0
  · have nz : A D (R a) ≠ 0 := by
      have na : a ≠ 0 := by
        intro h
        have h' : R a ≠ 0 := (d.ok.HR i).nz
        exact h' (by rw [h,map_zero])
      have line := ((d.start.ker a pa).symm na).map R
      exact (line.map (A D)).ne d.active
    have cut := (d.ok.HRR i).cut nz (d.ok.HRP d.shape i)
    have clear (k : K) (z : V) : C k (N (T (T y))) z = 0 := by
      have e₁ := d.ok.MJP d.shape i k
      rw [d.equal] at e₁
      have e₂ : C k (N (T (T y))) t = 0 :=
        d.start.small _ (d.preserve pe) _ _ e₁
      exact notAlong d.active (d.keepOutside (d.keepOutside out)) e₂ (d.ok.MRR hi k) z
    obtain ⟨m,hm⟩ := ShiftOfZero d.shape hi _ d.secondZero
    exact d.noShift hm clear cut
  · have cut := (d.ok.HR i).cut pa (d.ok.HP d.shape i)
    have clear (k : K) (z : V) : C k (N (T y)) z = 0 := by
      have e₁ : C k (N (T y)) t = 0 :=
        d.start.small _ pe _ _ (d.ok.MP d.shape i k)
      exact notAlong d.active (d.keepOutside out) e₁ (d.ok.MR hi k) z
    obtain ⟨m,hm⟩ := ShiftOfZero d.shape hi _ d.firstZero
    exact d.noShift hm clear cut

theorem firstOn (d : Fixed A B x y u v C) (i : K) :
    Only (rows C (B (G i) (B (F 0) y))) (A (F 0) x) 0 := by
  let R := A (F 0)
  let a := A (G i) x
  by_cases pa : A D a = 0
  · have h := d.ok.HR i
    exact h.move (((d.start.ker a pa).map R).symm h.nz) d.start.nr
  · have cut := (d.ok.HR i).cut d.active
      (fun k => d.start.small a pa _ _ (d.ok.HP d.shape i k))
    exact cut.only d.outside

theorem redFlag (d : Fixed A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) : Only (rows C u) (A (F 0) x) 0 := by
  obtain ⟨m,hm⟩ := ShiftOfZero d.shape hi _ d.firstZero
  have line := (d.start.ker _ (d.heldColour hi wide)).symm (d.ok.alive i)
  have off (k : K) : C k (B (F i) (B (F 0) y)) (A (F 0) x) = 0 :=
    (line.map (A (F 0))) _ (d.ok.MR hi k)
  apply (Only.scale (d := m) (g := rows C u) (p := A (F 0) x) (i := 0) ?_).2
  intro k
  have e := d.firstOn i k
  simp only [rows] at e
  rw [added hm,off,zero_add] at e
  exact e

theorem fullFlag (d : Fixed A B x y u v C) (hi : i ≠ 0) (wide : ¬ Small (A (F i)))
    (z : V) (hz : ∀ k, C k u z = 0) : z = 0 := by
  obtain ⟨k,w,hk,hw⟩ := d.flagLive
  have hit := d.redFlag hi wide
  exact detect hw (hit.off hk.symm) hit.on (hz k) (hz 0)

theorem clearMarked (d : Fixed A B x y u v C) (hi : i ≠ 0)
    (wide : ¬ Small (A (F i))) (k : K) (z : V) :
    C k (B (G 0) (B (F 0) (B (F i) y))) z = 0 := by
  have unmarked (k : K) (z : V) : C k (B (F 0) (B (F 0) (B (F i) y))) z = 0 :=
    spread wide (d.clear hi k) z
  have row : v (B (F 0) (B (F i) y)) = 0 := by
    by_contra nv
    apply image_ne wide d.ok.JR.nz
    apply d.fullFlag hi wide
    intro l
    have e := d.ok.JRM hi l
    rw [shifted d.shape,unmarked,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left nv
  rw [shifted d.shape,unmarked,row,zero_mul,add_zero]

theorem narrow (d : Fixed A B x y u v C) (hi : i ≠ 0) : Small (A (F i)) := by
  by_contra wide
  let M := A (F i)
  let N := B (F i)
  let H := B (G 0)
  have line : Along x (M x) := d.start.ker _ (d.heldColour hi wide)
  have one := line.trans (d.same.map M)
  have two := line.trans (one.map M)
  have h1 := (d.ok.JM i).move (one.symm (d.ok.JM i).nz) d.start.nx
  have h2 := (d.ok.JMM i).move (two.symm (d.ok.JMM i).nz) d.start.nx
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have eq (k : K) : C k (H (N (N y))) x = b (N y) * C k (H a) x := by
    have e := shiftAdd (C := C) (B := B) (step (N y)) k x
    rw [d.clearMarked hi wide,zero_add] at e
    exact e
  have pos : C i (H (N (N y))) x ≠ 0 := h2.on
  have neg : C 0 (H (N (N y))) x = 0 := h2.off hi
  rw [eq] at pos neg
  have vanish := (mul_eq_zero.mp neg).resolve_left (left_ne_zero_of_mul pos)
  have e := shiftAdd (B := B) (C := C) (step y) 0 x
  have z : C 0 (B (G 0) (B (F i) y)) x = 0 := h1.off hi
  rw [z,d.equal,show C 0 (B (G 0) a) x = 0 from vanish,mul_zero,add_zero] at e
  exact d.start.wide (d.start.colour i hi) wide d.active ((d.cut.ker e.symm).trans line)

end Fixed

namespace Fixed

theorem image (d : Fixed A B x y u v C) (hi : i ≠ 0) (z : V) :
    Along (A D (A (F 0) x)) (A (F i) z) :=
  d.start.narrow (d.start.colour i hi) (d.narrow hi) (d.ok.alive i) d.active z

theorem lineHit (d : Fixed A B x y u v C) (hi : i ≠ 0) :
    Only (rows C (B (G 0) (B (F i) y))) (A D (A (F 0) x)) i :=
  (d.ok.JM i).move ((d.image hi _).symm (d.ok.JM i).nz) d.active

theorem mixed (d : Fixed A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) {k : K}
    (ne : i ≠ k) : C k (B (G 0) (B (F i) (B (F j) y))) (A D (A (F 0) x)) = 0 := by
  let p := A (G 0) x
  have line := ((d.image hi p).symm (d.ok.JM i).nz).trans (d.image hj p)
  have nz := (line.map (A (F j))).ne (d.ok.JMM j).nz
  exact (d.image hj _).symm nz _ (d.ok.JMN i j k ne)

theorem vanish (d : Fixed A B x y u v C) (hj : j ≠ 0) (k : K) :
    C k (B (G 0) (B (F 0) (B (F j) y))) (A D (A (F 0) x)) = 0 := by
  obtain ⟨i,hi,ne⟩ := twoOthers k
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  let t := A D (A (F 0) x)
  let H := B (G 0)
  have eq (l : K) : C l (H (B (F i) y)) t = b y * C l (H a) t := by
    have e := shiftAdd (C := C) (B := B) (step y) l t
    have z : C l (B (F 0) (B (F 0) y)) t = 0 := d.cut.zero l
    rw [d.equal,z,zero_add] at e
    exact e
  have pos : C i (H (B (F i) y)) t ≠ 0 := (d.lineHit hi).on
  have off : C k (H (B (F i) y)) t = 0 := (d.lineHit hi).off ne.symm
  rw [eq] at pos off
  have killed := (mul_eq_zero.mp off).resolve_left (left_ne_zero_of_mul pos)
  have h := shiftAdd (B := B) (C := C) (step (B (F j) y)) k t
  rw [d.mixed hi hj ne.symm,show C k (B (G 0) a) t = 0 from killed,
    mul_zero,add_zero] at h
  exact h.symm

theorem diagonal (d : Fixed A B x y u v C) (hi : i ≠ 0) :
    Only (rows C (B (G 0) u)) (A D (A (F 0) x)) i := by
  have h := (d.ok.JJM i).move ((d.image hi _).symm (d.ok.JJM i).nz) d.active
  apply (Only.scale (d := v (B (F i) y)) (g := rows C (B (G 0) u))
    (p := A D (A (F 0) x)) (i := i) ?_).2
  intro k
  have e := h k
  simp only [rows] at e
  rw [twice d.shape,d.vanish hi,zero_add] at e
  exact e

theorem impossible (d : Fixed A B x y u v C) : False :=
  (d.diagonal (i := 1) (by decide)).on
    ((d.diagonal (i := 2) (by decide)).off (j := 1) (by decide))

end Fixed

theorem general
    (a : ShapeA A) (s : ShapeB B u v) (ok : Works A B x y C) : False := by
  have start := startCase a s ok
  by_cases e : A D (A (G 0) x) = 0
  · exact Fixed.impossible ⟨start,s,ok,e⟩
  · exact Shifted.impossible ⟨start,s,ok,e⟩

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
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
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

/- A reverse reader admits all words through length two for every valid split.
   Only three pairs of integer matrix families are needed, of which the
   last two are related by exchanging the two shared colours.
   The upper bound holds at every finite right width. -/
namespace SharpReverse

open Opposite

def Pass (p t : K → ℕ) (n : ℕ) : Prop :=
  ∃ (A : L → Mat 2) (B : L → Mat 4) (x : V) (y : W 4) (C : K → Fin 2 → W 4),
    fit 2 A ![2,1,1] p ∧ fit 4 B ![0,1,1] t ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ n →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)

namespace Early

private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,1],![0,-1]]
  | (some c,false) => (![![![0,1],![1,-2]],![![2,-1],![2,-3]],![![-2,3],![-2,1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![0,1],![1,-2]]
  | (some c,true) => (![![![0,1],![1,-2]],![![0,1],![1,-2]],![![0,1],![1,-2]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![0,0,0,1],![0,0,0,0],![0,0,0,0],![1,0,0,0]]
  | (some c,false) => (![![![0,0,0,1],![0,0,0,0],![0,0,0,0],![1,0,0,0]],![![0,-1,0,1],![0,1,0,0],![0,0,0,0],![1,0,0,0]],![![0,0,-1,1],![0,0,0,0],![0,0,1,0],![1,0,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![0,-2,-2,3],![0,1,1,-1],![0,1,1,-1],![1,0,0,0]]
  | (some c,true) => (![![![0,-2,-2,3],![0,1,1,-1],![0,1,1,-1],![1,0,0,0]],![![0,-3,-2,3],![0,2,1,-1],![0,1,1,-1],![1,0,0,0]],![![0,-2,-3,3],![0,1,1,-1],![0,1,2,-1],![1,0,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

set_option maxHeartbeats 1500000 in
theorem two (a : Fin 3) (t : K → ℕ) : Pass ![a.val,0,0] t 2 := by
  refine ⟨leftStep, rightStep, ![1,0], ![0,1,1,1],
    ![![![1,1,1,1],![-1,-1,-1,1]],![![0,-1,0,0],![0,3,0,0]],![![0,0,3,0],![0,0,-1,0]]], ?_, ?_, ?_⟩
  · refine ⟨![0,1], ![1,-1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,1],![0,0]],![![2,2],![0,0]],![![-2,-2],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,-1],![0,0]],![![1,-1],![0,0]],![![1,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![-1,0],![-1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert a c
      decide +kernel
  · refine ⟨![-2,1,1,0], ![0,1,1,-1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,0],![0,0,0,0]],![![0,1,0,0],![0,0,0,0]],![![0,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (fun _ => 0), ?_⟩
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
    | [a,b] =>
      clear len
      revert a b
      decide +kernel
    | _ :: _ :: _ :: _ => simp at len

end Early

namespace First

private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![1,1]]
  | (some c,false) => (![![![1,0],![1,1]],![![0,-1],![1,1]],![![0,0],![1,1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![1,0],![1,1]]
  | (some c,true) => (![![![1,0],![1,1]],![![1,0],![1,1]],![![1,0],![1,1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
  | (some c,false) => (![![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,-1,0,0],![0,1,0,1],![0,0,0,0],![0,0,0,0]],![![1,0,-1,0],![0,0,0,0],![0,0,1,1],![0,0,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,2,-1,-1]]
  | (some c,true) => (![![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,2,-1,-1]],![![1,-1,0,0],![0,1,0,1],![0,0,0,0],![0,2,-1,-1]],![![1,0,-1,0],![0,0,0,0],![0,0,1,1],![0,2,-1,-1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

set_option maxHeartbeats 1500000 in
theorem two (a : Fin 3) (b : Fin 2) (t : K → ℕ) : Pass ![a.val,1,b.val] t 2 := by
  refine ⟨leftStep, rightStep, ![1,0], ![1,1,1,0],
    ![![![1,1,1,0],![0,0,0,0]],![![0,2,0,1],![0,1,0,0]],![![0,0,1,-2],![0,0,1,-1]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![1,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,0],![0,0]],![![1,0],![0,0]],![![1,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,0],![0,0]],![![0,-1],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![-1,0],![-1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert a b c
      decide +kernel
  · refine ⟨![0,0,0,1], ![0,2,-1,-1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,0],![0,0,0,0]],![![0,1,0,1],![0,0,0,0]],![![0,0,1,1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (fun _ => 0), ?_⟩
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
    | [a,b] =>
      clear len
      revert a b
      decide +kernel
    | _ :: _ :: _ :: _ => simp at len

end First

namespace Second

private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![1,1]]
  | (some c,false) => (![![![1,0],![1,1]],![![0,0],![1,1]],![![0,-1],![1,1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![1,0],![1,1]]
  | (some c,true) => (![![![1,0],![1,1]],![![1,0],![1,1]],![![1,0],![1,1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
  | (some c,false) => (![![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,-1,0],![0,0,0,0],![0,0,1,1],![0,0,0,0]],![![1,-1,0,0],![0,1,0,1],![0,0,0,0],![0,0,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,2,-1,-1]]
  | (some c,true) => (![![![1,0,0,1],![0,0,0,0],![0,0,0,0],![0,2,-1,-1]],![![1,0,-1,0],![0,0,0,0],![0,0,1,1],![0,2,-1,-1]],![![1,-1,0,0],![0,1,0,1],![0,0,0,0],![0,2,-1,-1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

set_option maxHeartbeats 1500000 in
theorem two (a : Fin 3) (b : Fin 2) (t : K → ℕ) : Pass ![a.val,b.val,1] t 2 := by
  refine ⟨leftStep, rightStep, ![1,0], ![1,1,1,0],
    ![![![1,1,1,0],![0,0,0,0]],![![0,0,1,-2],![0,0,1,-1]],![![0,2,0,1],![0,1,0,0]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![1,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,0],![0,0]],![![1,0],![0,0]],![![1,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,0],![0,0]],![![0,0],![0,0]],![![0,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![-1,0],![0,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert a b c
      decide +kernel
  · refine ⟨![0,0,0,1], ![0,2,-1,-1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,0],![0,0,0,0]],![![0,0,1,1],![0,0,0,0]],![![0,1,0,1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (fun _ => 0), ?_⟩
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
    | [a,b] =>
      clear len
      revert a b
      decide +kernel
    | _ :: _ :: _ :: _ => simp at len

end Second

theorem two (p t : K → ℕ) (hp : p 0 ≤ 2 ∧ p 1 ≤ 1 ∧ p 2 ≤ 1) : Pass p t 2 := by
  let a : Fin 3 := ⟨p 0, by omega⟩
  let b : Fin 2 := ⟨p 1, by omega⟩
  let c : Fin 2 := ⟨p 2, by omega⟩
  have E : p = ![p 0,p 1,p 2] := by funext i; fin_cases i <;> rfl
  rw [E]
  by_cases h : p 1 = 1
  · rw [h]
    exact First.two a c t
  by_cases k : p 2 = 1
  · rw [k]
    exact Second.two a b t
  rw [show p 1 = 0 by omega, show p 2 = 0 by omega]
  exact Early.two a t

theorem reverse (p t : K → ℕ) (n : ℕ) (hp : p 0 ≤ 2 ∧ p 1 ≤ 1 ∧ p 2 ≤ 1)
    (ht : t 0 = 0) : Pass p t n ↔ n ≤ 2 := by
  constructor
  · rintro ⟨A,B,x,y,C,hA,hB,ok⟩
    by_contra hn
    apply Opposite.coordinate (x := x) (y := y) (C := C) hA hB rfl ht
      (by decide +kernel) (by decide +kernel)
    intro w hw hl c
    exact ok w hw (by omega) c
  · intro hn
    obtain ⟨A,B,x,y,C,hA,hB,ok⟩ := two p t hp
    exact ⟨A,B,x,y,C,hA,hB,fun w hw hl => ok w hw (hl.trans hn)⟩

end SharpReverse
