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

/- Both readers scan in the same direction. At left width two and
   arbitrary right width, three letters suffice for an obstruction.
   The position of the cut in each rank-one change is immaterial. -/
namespace ForwardPair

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

def runB (B : L → EndW n) (y : W n) (w : List L) :=
  w.foldl (fun z e => B e z) y

def Forward (A : L → EndV) (B : L → EndW n) (x : V) (y : W n) (C : Out n) :=
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
  ∀ k : K, C k (runB B y w) (go A x w) ≠ 0 ↔ good w k
structure ShapeA (A : L → EndV) : Prop where
  blank : Small (A U - A D)
  colour : ∀ i, i ≠ (0 : K) → Small (A (F i) - A D)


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

theorem forwardWide {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} (s : ShapeB B u v) (ok : Forward A B x y C)
    (h : Option K) (sm : Small (A (h,true))) : False := by
  let H : L := (h,true)
  have flagH : H.2 = true := rfl
  have terminal (q : List L) (hf : (q.filter fun e => e.1.isNone) = [])
      (hl : q.length ≤ 2) (k : K) :
      C k (B H (runB B y q)) (A H (go A x q)) ≠ 0 ↔ good q k := by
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
      cases h <;> simp [H]
    have h := ok (q ++ [H]) clean (by simp; omega) k
    rw [goodH] at h
    simpa only [go,runB,List.foldl_append,List.foldl_cons,List.foldl_nil] using h
  have nx : A H x ≠ 0 := by
    have live : C 0 (B H y) (A H x) ≠ 0 :=
      (terminal [] rfl (by decide) 0).mpr (by simp [good])
    intro h
    exact live (by rw [h,map_zero])
  let d (k : K) := (probe C (A H x) k).comp (B H)
  have readTest (q : List L) (hf : (q.filter fun e => e.1.isNone) = [])
      (hl : q.length ≤ 2) (r : K) (hr : good q r) (k : K) :
      d k (runB B y q) ≠ 0 ↔ good q k := by
    have nz : A H (go A x q) ≠ 0 := by
      intro h
      exact (terminal q hf hl r).mpr hr (by rw [h,map_zero])
    change C k (B H (runB B y q)) (A H x) ≠ 0 ↔ good q k
    rw [← terminal q hf hl k]
    exact ⟨fun h z => h (sm _ nz x _ z), fun h z => h (sm _ nx _ _ z)⟩
  have m : Marks B y d := by
    constructor
    · intro i k
      simpa [runB,good,F] using readTest [F i] rfl (by simp) i (by simp [good,F]) k
    · intro i k
      exact (readTest [G i] rfl (by simp) i (by simp [good,G]) k).mpr (by simp [good,G])
    · intro i k
      simpa [runB,good,F] using readTest [F i,F i] rfl (by simp) i (by simp [good,F]) k
    · intro i j k
      simpa [runB,good,F,G] using readTest [F j,G i] rfl (by simp) j (by simp [good,F,G]) k
    · intro i j k
      simpa [runB,good,F,G] using readTest [G j,F i] rfl (by simp) i (by simp [good,F,G]) k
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
    (C j (B H (B (F j) (B (F j) y)))).comp ((A H).comp (A (F j)))
  apply noDiagonal (fun i => A (F i) x) f
  · intro j
    exact (terminal [F j,F j] rfl (by simp) j).mpr (by simp [good,F])
  · intro i j ne
    have disappear : A H (A (F j) (A (F i) x)) = 0 := by
      by_contra hn
      have live : C i (B H (B (F j) (B (F i) y))) (A H x) ≠ 0 := sharedRow m steps j i
      have goodij := (terminal [F i,F j] rfl (by simp) i).mp
        (fun z => live (sm _ hn x _ z))
      exact ne.symm (Option.some.inj ((goodij (F j) (by simp)).resolve_left (by simp)))
    change C j (B H (B (F j) (B (F j) y))) (A H (A (F j) (A (F i) x))) = 0
    rw [disappear,map_zero]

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

theorem Only.cut (e : Only g p 0) (nz : t ≠ 0) (zero : ∀ k, g k t = 0) :
    Cut g p t := ⟨e,zero,nz⟩

theorem shifted (s : ShapeB B u v) (k : K) (z : W n) (w : V) :
    C k (B (G 0) z) w = C k (B (F 0) z) w + v z * C k u w := by
  rw [s.step,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem added {z z' : W n} {d : ℤ} (e : z' = z + d • u) (k : K) (w : V) :
    C k z' w = C k z w + d * C k u w := by
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

def Pairs (A : L → EndV) (B : L → EndW n) (x : V) (y : W n) (C : Out n) :=
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 →
  ∀ k : K, C k (runB B y w) (go A x w) ≠ 0 ↔ good w k

theorem Forward.short (ok : Forward A B x y C) : Pairs A B x y C :=
  fun w hw hl => ok w hw (by omega)

theorem Forward.after (ok : Forward A B x y C) (h : K) :
    Pairs A B (A (G h) x) (B (G h) y) C := by
  intro w hw hl k
  have e := ok (G h :: w) (by simpa [G] using hw) (by simp; omega) k
  simpa [runB,go,good,G] using e

theorem twoOthers (i : K) : ∃ j : K, j ≠ 0 ∧ i ≠ j := by
  fin_cases i
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨2,by decide,by decide⟩
  · exact ⟨1,by decide,by decide⟩

theorem third (i j : K) : ∃ k : K, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> decide

theorem Pairs.M (ok : Pairs A B x y C) (i : K) :
    Only (rows C (B (F i) y)) (A (F i) x) i := by
  intro k
  exact (ok [F i] (by simp [F]) (by simp) k).trans (by simp [good,F])

theorem Pairs.MM (ok : Pairs A B x y C) (i : K) :
    Only (rows C (B (F i) (B (F i) y))) (A (F i) (A (F i) x)) i := by
  intro k
  exact (ok [F i, F i] (by simp [F]) (by simp) k).trans (by simp [good,F])

theorem Pairs.H (ok : Pairs A B x y C) (i : K) :
    ∀ k, C k (B (G i) y) (A (G i) x) ≠ 0 := by
  intro k
  exact (ok [G i] (by simp [G]) (by simp) k).mpr (by simp [good,G])

theorem Pairs.MI (ok : Pairs A B x y C) (i : K) (j : K) :
    Only (rows C (B (G j) (B (F i) y))) (A (G j) (A (F i) x)) i := by
  intro k
  exact (ok [F i, G j] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Pairs.JM (ok : Pairs A B x y C) (i : K) :
    Only (rows C (B (F i) (B (G 0) y))) (A (F i) (A (G 0) x)) i := by
  intro k
  exact (ok [G 0, F i] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Pairs.QM (ok : Pairs A B x y C) (s : ShapeB B u v) (i : K) :
    Only (rows C (B (F i) (B (G 0) y))) (A (F i) (A U x)) i := by
  intro k
  have e : C k (B (F i) (B U y)) (A (F i) (A U x)) ≠ 0 ↔ i = k := by
    exact (ok [U, F i] (by simp [U,F]) (by simp) k).trans (by simp [good,U,F])
  rw [s.flag] at e
  exact e

theorem Pairs.MP (ok : Pairs A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F 0) (B (F i) y)) (A D (A (F i) x)) = 0 := by
  intro k
  have e : C k (B D (B (F i) y)) (A D (A (F i) x)) = 0 := by
    by_contra hn
    have h := (ok [F i, D] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Pairs.PM (ok : Pairs A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F i) (B (F 0) y)) (A (F i) (A D x)) = 0 := by
  intro k
  have e : C k (B (F i) (B D y)) (A (F i) (A D x)) = 0 := by
    by_contra hn
    have h := (ok [D, F i] (by simp [D,F]) (by simp) k).mp hn
    simp [good,D,F] at h
  rw [s.blank] at e
  exact e

theorem Pairs.RM (ok : Pairs A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F i) (B (F 0) y)) (A (F i) (A (F 0) x)) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F 0, F i] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Pairs.MN (ok : Pairs A B x y C) (ne : i ≠ j) :
    ∀ k, C k (B (F j) (B (F i) y)) (A (F j) (A (F i) x)) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, F j] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : j = k := Option.some.inj ((h (F j) (by simp)).resolve_left (by simp))
  exact ne (e.trans f.symm)

theorem Pairs.P (ok : Pairs A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (F 0) y) (A D x) = 0 := by
  intro k
  have e : C k (B D y) (A D x) = 0 := by
    by_contra hn
    have h := (ok [D] (by simp [D]) (by simp) k).mp hn
    simp [good,D] at h
  rw [s.blank] at e
  exact e

theorem Forward.RMP (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F 0) (B (F i) (B (F 0) y))) (A D (A (F i) (A (F 0) x))) = 0 := by
  intro k
  have e : C k (B D (B (F i) (B (F 0) y))) (A D (A (F i) (A (F 0) x))) = 0 := by
    by_contra hn
    have h := (ok [F 0, F i, D] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Forward.RRP (ok : Forward A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F 0) y))) (A D (A (F 0) (A (F 0) x))) = 0 := by
  intro k
  have e : C k (B D (B (F 0) (B (F 0) y))) (A D (A (F 0) (A (F 0) x))) = 0 := by
    by_contra hn
    have h := (ok [F 0, F 0, D] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Forward.RRR (ok : Forward A B x y C) :
    Only (rows C (B (F 0) (B (F 0) (B (F 0) y)))) (A (F 0) (A (F 0) (A (F 0) x))) 0 := by
  intro k
  exact (ok [F 0, F 0, F 0] (by simp [F]) (by simp) k).trans (by simp [good,F])

theorem Forward.PJR (ok : Forward A B x y C) (s : ShapeB B u v) :
    ∀ k, C k (B (F 0) (B (G 0) (B (F 0) y))) (A (F 0) (A (G 0) (A D x))) = 0 := by
  intro k
  have e : C k (B (F 0) (B (G 0) (B D y))) (A (F 0) (A (G 0) (A D x))) = 0 := by
    by_contra hn
    have h := (ok [D, G 0, F 0] (by simp [D,G,F]) (by simp) k).mp hn
    simp [good,D,G,F] at h
  rw [s.blank] at e
  exact e

theorem Forward.RJR (ok : Forward A B x y C) :
    Only (rows C (B (F 0) (B (G 0) (B (F 0) y)))) (A (F 0) (A (G 0) (A (F 0) x))) 0 := by
  intro k
  exact (ok [F 0, G 0, F 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Forward.MJN (ok : Forward A B x y C) (ne : i ≠ j) :
    ∀ k, C k (B (F j) (B (G 0) (B (F i) y))) (A (F j) (A (G 0) (A (F i) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, G 0, F j] (by simp [F,G]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : j = k := Option.some.inj ((h (F j) (by simp)).resolve_left (by simp))
  exact ne (e.trans f.symm)

theorem Forward.MPN (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) (j : K) :
    ∀ k, C k (B (F j) (B (F 0) (B (F i) y))) (A (F j) (A D (A (F i) x))) = 0 := by
  intro k
  have e : C k (B (F j) (B D (B (F i) y))) (A (F j) (A D (A (F i) x))) = 0 := by
    by_contra hn
    have h := (ok [F i, D, F j] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Forward.MRN (ok : Forward A B x y C) (hi : i ≠ 0) (j : K) :
    ∀ k, C k (B (F j) (B (F 0) (B (F i) y))) (A (F j) (A (F 0) (A (F i) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, F 0, F j] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Forward.MJM (ok : Forward A B x y C) (i : K) :
    Only (rows C (B (F i) (B (G 0) (B (F i) y)))) (A (F i) (A (G 0) (A (F i) x))) i := by
  intro k
  exact (ok [F i, G 0, F i] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Forward.JMJ (ok : Forward A B x y C) (i : K) :
    Only (rows C (B (G 0) (B (F i) (B (G 0) y)))) (A (G 0) (A (F i) (A (G 0) x))) i := by
  intro k
  exact (ok [G 0, F i, G 0] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Forward.QMJ (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) :
    Only (rows C (B (G 0) (B (F i) (B (G 0) y)))) (A (G 0) (A (F i) (A U x))) i := by
  intro k
  have e : C k (B (G 0) (B (F i) (B U y))) (A (G 0) (A (F i) (A U x))) ≠ 0 ↔ i = k := by
    exact (ok [U, F i, G 0] (by simp [U,F,G]) (by simp) k).trans (by simp [good,U,F,G])
  rw [s.flag] at e
  exact e

theorem Forward.JMH (ok : Forward A B x y C) (i : K) :
    Only (rows C (B (G i) (B (F i) (B (G 0) y)))) (A (G i) (A (F i) (A (G 0) x))) i := by
  intro k
  exact (ok [G 0, F i, G i] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Forward.QMH (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) :
    Only (rows C (B (G i) (B (F i) (B (G 0) y)))) (A (G i) (A (F i) (A U x))) i := by
  intro k
  have e : C k (B (G i) (B (F i) (B U y))) (A (G i) (A (F i) (A U x))) ≠ 0 ↔ i = k := by
    exact (ok [U, F i, G i] (by simp [U,F,G]) (by simp) k).trans (by simp [good,U,F,G])
  rw [s.flag] at e
  exact e

theorem Forward.JMM (ok : Forward A B x y C) (i : K) :
    Only (rows C (B (F i) (B (F i) (B (G 0) y)))) (A (F i) (A (F i) (A (G 0) x))) i := by
  intro k
  exact (ok [G 0, F i, F i] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

theorem Forward.QMM (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) :
    Only (rows C (B (F i) (B (F i) (B (G 0) y)))) (A (F i) (A (F i) (A U x))) i := by
  intro k
  have e : C k (B (F i) (B (F i) (B U y))) (A (F i) (A (F i) (A U x))) ≠ 0 ↔ i = k := by
    exact (ok [U, F i, F i] (by simp [U,F]) (by simp) k).trans (by simp [good,U,F])
  rw [s.flag] at e
  exact e

theorem Forward.JMR (ok : Forward A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F i) (B (G 0) y))) (A (F 0) (A (F i) (A (G 0) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [G 0, F i, F 0] (by simp [G,F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Forward.QMR (ok : Forward A B x y C) (s : ShapeB B u v) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F i) (B (G 0) y))) (A (F 0) (A (F i) (A U x))) = 0 := by
  intro k
  have e : C k (B (F 0) (B (F i) (B U y))) (A (F 0) (A (F i) (A U x))) = 0 := by
    by_contra hn
    have h := (ok [U, F i, F 0] (by simp [U,F]) (by simp) k).mp hn
    have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
    have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
    exact hi (e.trans f.symm)
  rw [s.flag] at e
  exact e

theorem Forward.JMN (ok : Forward A B x y C) (ne : i ≠ j) :
    ∀ k, C k (B (F j) (B (F i) (B (G 0) y))) (A (F j) (A (F i) (A (G 0) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [G 0, F i, F j] (by simp [G,F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : j = k := Option.some.inj ((h (F j) (by simp)).resolve_left (by simp))
  exact ne (e.trans f.symm)

theorem Forward.QMN (ok : Forward A B x y C) (s : ShapeB B u v) (ne : i ≠ j) :
    ∀ k, C k (B (F j) (B (F i) (B (G 0) y))) (A (F j) (A (F i) (A U x))) = 0 := by
  intro k
  have e : C k (B (F j) (B (F i) (B U y))) (A (F j) (A (F i) (A U x))) = 0 := by
    by_contra hn
    have h := (ok [U, F i, F j] (by simp [U,F]) (by simp) k).mp hn
    have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
    have f : j = k := Option.some.inj ((h (F j) (by simp)).resolve_left (by simp))
    exact ne (e.trans f.symm)
  rw [s.flag] at e
  exact e

theorem Forward.JMP (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F 0) (B (F i) (B (G 0) y))) (A D (A (F i) (A (G 0) x))) = 0 := by
  intro k
  have e : C k (B D (B (F i) (B (G 0) y))) (A D (A (F i) (A (G 0) x))) = 0 := by
    by_contra hn
    have h := (ok [G 0, F i, D] (by simp [G,F,D]) (by simp) k).mp hn
    simp [good,G,F,D] at h
  rw [s.blank] at e
  exact e

theorem Pairs.JH (ok : Pairs A B x y C) (i : K) :
    ∀ k, C k (B (G i) (B (G 0) y)) (A (G i) (A (G 0) x)) ≠ 0 := by
  intro k
  exact (ok [G 0, G i] (by simp [G]) (by simp) k).mpr (by simp [good,G])

/- If both kept maps land in one line, two genuine diagonal scores
   cannot come from a single rank-one change in the middle letter. -/
structure Common (A : L → EndV) (t : V) : Prop where
  nz : t ≠ 0
  im : ∀ i : K, i ≠ 0 → ∀ z, Along t (A (F i) z)

theorem Common.line (m : Common A t) (ok : Pairs A B x y C)
    (hi : i ≠ 0) : Along (A (F i) x) t := (m.im i hi x).symm (ok.M i).nz

theorem Common.alive (m : Common A t) (ok : Pairs A B x y C)
    (hi : i ≠ 0) : A (F i) t ≠ 0 :=
  ((m.im i hi x).map (A (F i))).ne (ok.MM i).nz

theorem Common.noSquare (m : Common A t) (s : ShapeB B u v) (ok : Forward A B x y C)
    (E : EndV) (alive : ∀ k : K, k ≠ 0 → A (F k) (E t) ≠ 0)
    (dead : ∀ i j : K, i ≠ 0 → j ≠ 0 →
      C j (B (F j) (B (F 0) (B (F i) y))) (A (F j) (E (A (F i) x))) = 0) : False := by
  have nz (i j : K) (hi : i ≠ 0) (hj : j ≠ 0) :
      A (F j) (E (A (F i) x)) ≠ 0 :=
    (((m.line ok.short hi).map E).map (A (F j))).ne (alive j hj)
  have change (i j : K) (hi : i ≠ 0) (hj : j ≠ 0) :
      C j (B (F j) (B (G 0) (B (F i) y))) t =
      v (B (F i) y) * C j (B (F j) u) t := by
    have e : C j (B (F j) (B (F 0) (B (F i) y))) t = 0 :=
      (m.im j hj _).symm (nz i j hi hj) _ (dead i j hi hj)
    rw [s.step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,e,zero_add]
  have yes (i : K) (hi : i ≠ 0) : v (B (F i) y) * C i (B (F i) u) t ≠ 0 := by
    rw [← change i i hi hi]
    intro h
    exact (ok.MJM i).on (m.im i hi _ _ h)
  have ne : (1 : K) ≠ 2 := by decide
  have a : (1 : K) ≠ 0 := by decide
  have b : (2 : K) ≠ 0 := by decide
  have h : v (B (F 1) y) * C 2 (B (F 2) u) t ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul (yes 1 a)) (right_ne_zero_of_mul (yes 2 b))
  have live := ((((m.line ok.short a).trans (m.im 2 b x)).map (A (G 0))).map (A (F 2))).ne
    (ok.MJM 2).nz
  rw [← change 1 2 a b] at h
  exact h ((m.im 2 b _).symm live _ (ok.MJN ne 2))

theorem Common.blank (m : Common A t) (s : ShapeB B u v) (ok : Forward A B x y C)
    (alive : ∀ k : K, k ≠ 0 → A (F k) (A D t) ≠ 0) : False :=
  m.noSquare s ok (A D) alive (fun i j _ _ => ok.MPN s i j j)

theorem Common.red (m : Common A t) (s : ShapeB B u v) (ok : Forward A B x y C)
    (line : Along t (A (F 0) t)) : A (F 0) t = 0 := by
  by_contra h
  exact m.noSquare s ok (A (F 0))
    (fun _ hk => ((line.symm h).map _).ne (m.alive ok.short hk))
    (fun _ j hi _ => ok.MRN hi j j)

theorem Common.zero (m : Common A t) (s : ShapeB B u v) (ok : Forward A B x y C)
    (line : Along t (A D t)) : A D t = 0 := by
  by_contra h
  exact m.blank s ok (fun _ hk => ((line.symm h).map _).ne (m.alive ok.short hk))

/- An active blank gives a basis with the first red letter. These
   reductions involve only the eight letters and their ordered pairs. -/
structure Active (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) : Prop where
  shape : ShapeB B u v
  ok : Pairs A B x y C
  live : A D x ≠ 0

namespace Active

theorem cut (d : Active A B x y u v C) :
    Cut (rows C (B (F 0) y)) (A (F 0) x) (A D x) :=
  (d.ok.M 0).cut d.live (d.ok.P d.shape)

theorem clear (d : Active A B x y u v C) (hi : i ≠ 0) (k : K) (z : V) :
    C k (B (F i) (B (F 0) y)) (A (F i) z) = 0 :=
  d.cut.kill (f := (C k (B (F i) (B (F 0) y))).comp (A (F i)))
    (d.ok.RM hi k) (d.ok.PM d.shape i k) z

theorem entry (d : Active A B x y u v C) (_hi : i ≠ 0) (hj : j ≠ 0)
    {a : W n} {b : W n →ₗ[ℤ] ℤ} (step : ∀ w, B (F i) w = B (F 0) w + b w • a) :
    b y * C j a (A (F i) x) ≠ 0 ↔ i = j := by
  have h := d.ok.M i j
  have z : C j (B (F 0) y) (A (F i) x) = 0 := d.cut.off hj _
  simp only [rows] at h
  rw [added (step y),z,zero_add] at h
  exact h

theorem visible (d : Active A B x y u v C) (hi : i ≠ 0)
    {a : W n} {b : W n →ₗ[ℤ] ℤ} (step : ∀ w, B (F i) w = B (F 0) w + b w • a) :
    C i a (A (F i) x) ≠ 0 :=
  right_ne_zero_of_mul ((d.entry hi hi step).mpr rfl)

theorem invisible (d : Active A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (ne : i ≠ j) {a : W n} {b : W n →ₗ[ℤ] ℤ}
    (step : ∀ w, B (F i) w = B (F 0) w + b w • a) : C j a (A (F i) x) = 0 := by
  by_contra h
  exact ne ((d.entry hi hj step).mp
    (mul_ne_zero (left_ne_zero_of_mul ((d.entry hi hi step).mpr rfl)) h))

theorem otherZero (d : Active A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0)
    (ne : i ≠ j) : C j (B (F 0) (B (F 0) y)) (A (F i) x) = 0 := by
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have h := d.clear hi j x
  rw [added (step _),d.invisible hi hj ne step,mul_zero,add_zero] at h
  exact h

theorem fixed (d : Active A B x y u v C) (hi : i ≠ 0)
    (van : C i (B (F 0) (B (F 0) y)) (A (F i) x) = 0) :
    B (F i) (B (F 0) y) = B (F 0) (B (F 0) y) := by
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have h := d.clear hi i x
  rw [added (step _),van,zero_add] at h
  rw [step,(mul_eq_zero.mp h).resolve_right (d.visible hi step),zero_smul,add_zero]

theorem outside (d : Active A B x y u v C) (hi : i ≠ 0) :
    ¬ Along (A (F 0) (A (F 0) x)) (A (F i) x) := by
  intro line
  have h := d.clear hi 0 x
  rw [d.fixed hi (line _ ((d.ok.MM 0).off hi.symm))] at h
  exact (d.ok.MM 0).on (line.symm (d.ok.M i).nz _ h)

theorem nonred (d : Active A B x y u v C) (hi : i ≠ 0) (z : V) :
    C i (B (F 0) (B (F 0) y)) z = 0 := by
  obtain ⟨j,hj,ne⟩ := twoOthers i
  exact notAlong (d.ok.MM 0).nz (d.outside hj) ((d.ok.MM 0).off hi.symm)
    (d.otherZero hj hi ne.symm) z

theorem unchanged (d : Active A B x y u v C) (hi : i ≠ 0) :
    B (F i) (B (F 0) y) = B (F 0) (B (F 0) y) :=
  d.fixed hi (d.nonred hi _)

theorem row (d : Active A B x y u v C) (hi : i ≠ 0) (z : V) :
    C 0 (B (F 0) (B (F 0) y)) (A (F i) z) = 0 := by
  have h := d.clear hi 0 z
  rwa [d.unchanged hi] at h

theorem common (d : Active A B x y u v C) : Common A (A (F 1) x) := by
  refine ⟨(d.ok.M 1).nz,fun i hi z => ?_⟩
  exact sameKer (d.ok.MM 0).on (d.ok.M 1).nz (d.row (i := 1) (by decide) x) (d.row hi z)

theorem ps (d : Active A B x y u v C) :
    Along (A (F 1) x) (A D (A (F 0) x)) :=
  sameKer (d.ok.MM 0).on d.common.nz (d.row (i := 1) (by decide) x) (d.ok.MP d.shape 0 0)

theorem rs (d : Active A B x y u v C) :
    Along (A (F 1) x) (A (F 0) (A D x)) :=
  sameKer (d.ok.MM 0).on d.common.nz (d.row (i := 1) (by decide) x) (d.ok.PM d.shape 0 0)

end Active

namespace Active

theorem smallBlank (d : Active A B x y u v C) (a : ShapeA A)
    (ok : Forward A B x y C) : Small (A D) := by
  by_contra wide
  let R := A (F 0)
  let P := A D
  let M := A (F 1)
  let r := R x
  let T := B (F 0)
  let l := C 0 (T (T y))
  let g := C 0 (T (T (T y)))
  have one : (1 : K) ≠ 0 := by decide
  have pos : l (R r) ≠ 0 := (d.ok.MM 0).on
  have mr : M r ≠ 0 := by
    intro hz
    have pr := image_ne wide (d.ok.M 0).nz
    have diff : (M - P) r ≠ 0 := by
      rw [LinearMap.sub_apply,hz,zero_sub,neg_ne_zero]
      exact pr
    have zero : l ((M - P) r) = 0 := by
      have kr : l (P r) = 0 := d.ok.MP d.shape 0 0
      rw [LinearMap.sub_apply,hz,zero_sub,map_neg,kr,neg_zero]
    have vanish (w : V) : l (P w) = 0 := by
      have e : l ((M - P) w) = 0 := a.colour 1 one _ diff w _ zero
      have kill : l (M w) = 0 := d.row one w
      rw [LinearMap.sub_apply,map_sub,kill,zero_sub,neg_eq_zero] at e
      exact e
    exact pos (spread wide vanish (R r))
  have e := ok.RMP d.shape 1 0
  rw [d.unchanged one] at e
  have vanish (w : V) : g (P w) = 0 :=
    plane (g := g.comp P) pos (d.row one r) mr (ok.RRP d.shape 0) e w
  exact ok.RRR.on (spread wide vanish _)

theorem sameLine (d : Active A B x y u v C) (a : ShapeA A)
    (ok : Forward A B x y C) : Along (A (F 1) x) (A D x) := by
  let P := A D
  let r := A (F 0) x
  let w := A (F 1) x
  have sm := d.smallBlank a ok
  have m := d.common
  have one : (1 : K) ≠ 0 := by decide
  by_cases pw : P w = 0
  · have nz := m.alive d.ok one
    have h : (A (F 1) - P) w = A (F 1) w := by rw [LinearMap.sub_apply,pw,sub_zero]
    have ne : (A (F 1) - P) w ≠ 0 := by rw [h]; exact nz
    intro l el
    have z : l ((A (F 1) - P) w) = 0 := by rw [h]; exact m.im 1 one w l el
    have eq : l ((A (F 1) - P) x) = 0 := a.colour 1 one _ ne x _ z
    have ex : l (A (F 1) x) = 0 := el
    rw [LinearMap.sub_apply,map_sub,ex,zero_sub,neg_eq_zero] at eq
    exact eq
  by_cases pr : P r = 0
  · have pp : P (P x) ≠ 0 := by
      intro h
      apply d.live
      funext k
      let l : Test := LinearMap.proj k
      exact d.cut.kill (f := l.comp P) ((congrArg l pr).trans (map_zero l))
        ((congrArg l h).trans (map_zero l)) x
    apply False.elim
    apply m.blank d.shape ok
    intro k hk
    have alive := m.alive d.ok hk
    have nk : A (F k) (P x) ≠ 0 := by
      intro h
      have eq : (A (F k) - P) (P x) = -(P (P x)) := by rw [LinearMap.sub_apply,h,zero_sub]
      have nz : (A (F k) - P) (P x) ≠ 0 := by rw [eq,neg_ne_zero]; exact pp
      have line : Along (P x) (A (F k) w) := by
        intro l el
        have z : l ((A (F k) - P) (P x)) = 0 := by
          rw [eq,map_neg,show l (P (P x)) = 0 from sm x d.live _ l el,neg_zero]
        have e : l ((A (F k) - P) w) = 0 := a.colour k hk _ nz w l z
        rw [LinearMap.sub_apply,map_sub,show l (P w) = 0 from sm x d.live w l el,sub_zero] at e
        exact e
      have dep := line.trans ((m.im k hk w).symm alive)
      exact alive (line_of_zero (dep.map (A (F k))) h)
    exact ((sm w pw x).map (A (F k))).ne nk
  · exact d.ps.trans (sm r pr x)

theorem flagLine (d : Active A B x y u v C) (a : ShapeA A)
    (ok : Forward A B x y C) :
    Along (A (F 1) x) (A (G 0) (A (F 1) x)) := by
  let R := A (F 0)
  let J := A (G 0)
  let w := A (F 1) x
  have line := d.sameLine a ok
  have kill : R w = 0 :=
    d.common.red d.shape ok (d.rs.trans ((line.symm d.live).map R))
  have sm := small_of_ker d.common.nz kill
  have dead : R (J (A D x)) = 0 := by
    by_contra h
    exact ok.RJR.on (sm _ h _ _ (ok.PJR d.shape 0))
  have k : R (J w) = 0 := line_of_zero (((line.symm d.live).map J).map R) dead
  let l := C 0 (B (F 0) y)
  exact sameKer (p := x) (f := l.comp R) (d.ok.M 0).on d.common.nz
    ((congrArg l kill).trans (map_zero l)) ((congrArg l k).trans (map_zero l))

theorem vanish (d : Active A B x y u v C) (hi : i ≠ 0) (hj : j ≠ 0) :
    C j (B (F 0) (B (F i) y)) (A (F 1) x) = 0 := by
  obtain ⟨k,hk,ne⟩ := twoOthers j
  obtain ⟨a,b,step⟩ := d.shape.colour k hk
  let w := A (F 1) x
  have m := d.common
  have zero : C j a w = 0 := m.line d.ok hk _ (d.invisible hk hj ne.symm step)
  have no : C j (B (F k) (B (F i) y)) (A (F k) (A (F i) x)) = 0 := by
    by_cases h : i = k
    · subst i
      exact (d.ok.MM k).off ne.symm
    · exact d.ok.MN h j
  have nz := ((m.line d.ok hi).map (A (F k))).ne (m.alive d.ok hk)
  have z : C j (B (F k) (B (F i) y)) w = 0 :=
    (m.im k hk _).symm nz _ no
  rw [added (step _),zero,mul_zero,add_zero] at z
  exact z

theorem impossible (d : Active A B x y u v C) (a : ShapeA A)
    (ok : Forward A B x y C) : False := by
  let w := A (F 1) x
  have diag (i j : K) (hi : i ≠ 0) (hj : j ≠ 0) :
      v (B (F i) y) * C j u w ≠ 0 ↔ i = j := by
    have along := (d.flagLine a ok).trans ((d.common.im i hi x).map (A (G 0)))
    have e := d.ok.MI i 0
    have h := e.move (along.symm e.nz) d.common.nz j
    simp only [rows] at h
    rw [shifted d.shape,d.vanish hi hj,zero_add] at h
    exact h
  have one : (1 : K) ≠ 0 := by decide
  have two : (2 : K) ≠ 0 := by decide
  have mix := mul_ne_zero (left_ne_zero_of_mul ((diag 1 1 one one).mpr rfl))
    (right_ne_zero_of_mul ((diag 2 2 two two).mpr rfl))
  exact (by decide : (1 : K) ≠ 2) ((diag 1 2 one two).mp mix)

end Active

structure Base (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) : Prop where
  left : ShapeA A
  shape : ShapeB B u v
  ok : Forward A B x y C

namespace Base

theorem nx (d : Base A B x y u v C) : x ≠ 0 := by
  intro e
  exact (d.ok.short.M 0).nz (by rw [e,map_zero])

theorem qu (d : Base A B x y u v C) : ¬ Small (A U) :=
  forwardWide d.shape d.ok none

theorem flags (d : Base A B x y u v C) (i : K) : ¬ Small (A (G i)) :=
  forwardWide d.shape d.ok (some i)

theorem px (d : Base A B x y u v C) : A D x = 0 := by
  by_contra e
  exact Active.impossible ⟨d.shape,d.ok.short,e⟩ d.left d.ok

theorem someP (d : Base A B x y u v C) : ∃ t, A D t ≠ 0 := by
  by_contra! h
  have e : A D = 0 := LinearMap.ext h
  have sm := d.left.blank
  rw [e,sub_zero] at sm
  exact d.qu sm

theorem small (d : Base A B x y u v C) : Small (A D) := small_of_ker d.nx d.px

theorem ker (d : Base A B x y u v C) (z : V) (hz : A D z = 0) : Along x z := by
  obtain ⟨w,nw⟩ := d.someP
  obtain ⟨l,nl⟩ := separate nw
  exact sameKer (f := l.comp (A D)) (p := w) nl d.nx
    (by simp [d.px]) (by simp [hz])

theorem line (d : Base A B x y u v C) (hi : i ≠ 0) (z : V) :
    Along (A (F i) x) ((A (F i) - A D) z) := by
  have e : (A (F i) - A D) x = A (F i) x := by rw [LinearMap.sub_apply,d.px,sub_zero]
  have h := d.left.colour i hi x (by rw [e]; exact (d.ok.short.M i).nz) z
  rwa [e] at h

theorem wide (d : Base A B x y u v C) (hi : i ≠ 0)
    (wi : ¬ Small (A (F i))) {b : V} (nz : A D b ≠ 0) :
    ¬ Along (A D b) (A (F i) x) := by
  intro h
  apply wi
  intro z nz' w
  have along (t : V) : Along (A D b) (A (F i) t) := by
    intro l el
    have hz := h.trans (d.line hi t) l el
    rw [LinearMap.sub_apply,map_sub,d.small b nz t l el,sub_zero] at hz
    exact hz
  exact ((along z).symm nz').trans (along w)

theorem narrow (d : Base A B x y u v C) (hi : i ≠ 0)
    (thin : Small (A (F i))) {b : V} (nz : A D b ≠ 0)
    (z : V) : Along (A D b) (A (F i) z) := by
  have h : Along (A (F i) x) (A D b) := by
    intro l el
    have hz := d.line hi b l el
    rw [LinearMap.sub_apply,map_sub,thin x (d.ok.short.M i).nz b l el,
      zero_sub,neg_eq_zero] at hz
    exact hz
  exact (h.symm nz).trans (thin x (d.ok.short.M i).nz z)

theorem preserve (d : Base A B x y u v C) (i : K) : Along x (A (G i) x) := by
  apply d.ker
  by_contra nz
  let z := A (G i) x
  let t := A D z
  have a : Active A B z (B (G i) y) u v C := ⟨d.shape,d.ok.after i,nz⟩
  have m : Common A t := by
    refine ⟨nz,?_⟩
    intro k hk
    have thin : Small (A (F k)) := by
      intro q nq w
      exact ((a.common.im k hk q).symm nq).trans (a.common.im k hk w)
    exact d.narrow hk thin nz
  have killed := m.zero d.shape d.ok (d.small z nz _)
  have st : Along t (A (F 0) t) := (m.im 1 (by decide) z).trans a.rs
  have gone := m.red d.shape d.ok st
  exact (d.ok.short.M 0).nz (line_of_zero (((d.ker t killed).symm nz).map (A (F 0))) gone)

theorem singleLine (d : Base A B x y u v C) (ne : i ≠ j)
    (ei : Along x (A (F i) x)) (ej : Along x (A (F j) x)) : False := by
  obtain ⟨k,ik,jk⟩ := third i j
  have change : ∃ (a : W n) (b : W n →ₗ[ℤ] ℤ), ∀ z, B (G i) z = B (F i) z + b z • a := by
    by_cases h : i = 0
    · subst i
      exact ⟨u,v,d.shape.step⟩
    · rcases d.shape.swap i h with ⟨l,e⟩ | ⟨a,e⟩
      · exact ⟨u,l,e⟩
      · exact ⟨a,v,e⟩
  obtain ⟨a,b,step⟩ := change
  have ok := d.ok.short
  have pos : C k (B (G i) y) x ≠ 0 := fun h => ok.H i k (d.preserve i _ h)
  have off : C k (B (F i) y) x = 0 := ei.symm (ok.M i).nz _ ((ok.M i).off ik)
  rw [added (step _),off,zero_add] at pos
  have mixed (l : K) : C l (B (F i) (B (F j) y)) x = 0 := by
    have line := ei.trans (ej.map (A (F i)))
    have nz := ((ej.symm (ok.M j).nz).map (A (F i))).ne (ok.M i).nz
    exact line.symm nz _ (ok.MN ne.symm l)
  have line := (d.preserve i).trans (ej.map (A (G i)))
  have hit := (ok.MI j i).move (line.symm (ok.MI j i).nz) d.nx
  have yes : C j (B (G i) (B (F j) y)) x ≠ 0 := hit.on
  have no : C k (B (G i) (B (F j) y)) x = 0 := hit.off jk
  rw [added (step _),mixed,zero_add] at yes no
  exact mul_ne_zero (left_ne_zero_of_mul yes) (right_ne_zero_of_mul pos) no

theorem someWide (d : Base A B x y u v C) : ∃ i : K, i ≠ 0 ∧ ¬ Small (A (F i)) := by
  by_contra! thin
  obtain ⟨b,hb⟩ := d.someP
  have m : Common A (A D b) := ⟨hb,fun _ hi => d.narrow hi (thin _ hi) hb⟩
  have kill := m.zero d.shape d.ok (d.small b hb _)
  have line (i : K) (hi : i ≠ 0) := (d.ker _ kill).trans (m.im i hi x)
  exact d.singleLine (i := 1) (j := 2) (by decide) (line 1 (by decide)) (line 2 (by decide))

end Base

/- If the flagged blank moves the starting line, it and a flagged
   red provide two independent inputs at the same right state. -/
structure Gap (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) : Prop
    extends Base A B x y u v C where
  gap : ¬ Along x (A U x)

namespace Gap

theorem span (d : Gap A B x y u v C) {l : Test}
    (j : l (A (G 0) x) = 0) (q : l (A U x) = 0) (z : V) : l z = 0 :=
  notAlong d.toBase.nx d.gap (((d.toBase.preserve 0).symm
    (image_ne (d.toBase.flags 0) d.toBase.nx)) _ j) q z

theorem fill (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) {l : Test}
    (j : l (A (F i) (A (G 0) x)) = 0) (q : l (A (F i) (A U x)) = 0)
    (z : V) : l z = 0 :=
  spread wi (d.span (l := l.comp (A (F i))) j q) z

theorem after (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) {T : EndV} {l : Test}
    (j : l (T (A (F i) (A (G 0) x))) = 0) (q : l (T (A (F i) (A U x))) = 0)
    (z : V) : l (T z) = 0 :=
  d.fill wi (l := l.comp T) j q z

theorem wrong (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (ne : i ≠ j)
    (z : V) : C j (B (F i) (B (G 0) y)) z = 0 :=
  d.fill wi ((d.ok.short.JM i).off ne) ((d.ok.short.QM d.shape i).off ne) z

theorem colourLive (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    {a : W n} {b : W n →ₗ[ℤ] ℤ} (step : ∀ w, B (F i) w = B (F 0) w + b w • a) :
    C 0 a (A (F 0) x) ≠ 0 := by
  intro e
  have wrong := d.wrong wi hi (A (F 0) x)
  rw [added (step _),e,mul_zero,add_zero] at wrong
  exact (d.ok.short.JM 0).on ((d.toBase.preserve 0).map _ _ wrong)

theorem clearRed (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    (k : K) (z : V) :
    C k (B (F 0) (B (F i) (B (G 0) y))) (A (F 0) z) = 0 :=
  d.after wi (d.ok.JMR hi k) (d.ok.QMR d.shape hi k) z

theorem clearOther (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (ne : i ≠ j)
    (k : K) (z : V) :
    C k (B (F j) (B (F i) (B (G 0) y))) (A (F j) z) = 0 :=
  d.after wi (d.ok.JMN ne k) (d.ok.QMN d.shape ne k) z

theorem self (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    (z : V) : C 0 (B (F i) (B (F i) (B (G 0) y))) z = 0 :=
  spread wi (d.after wi ((d.ok.JMM i).off hi) ((d.ok.QMM d.shape i).off hi)) z

theorem stable (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0) :
    B (F i) (B (F i) (B (G 0) y)) = B (F 0) (B (F i) (B (G 0) y)) := by
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have h := d.self wi hi (A (F 0) x)
  rw [added (step _),d.clearRed wi hi,zero_add] at h
  rw [step,(mul_eq_zero.mp h).resolve_right (d.colourLive wi hi step),zero_smul,add_zero]

theorem offFlag (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    (z : V) : C 0 (B (G i) (B (F i) (B (G 0) y))) z = 0 :=
  spread (d.toBase.flags i)
    (d.after wi ((d.ok.JMH i).off hi) ((d.ok.QMH d.shape i).off hi)) z

theorem offZero (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    (z : V) : C 0 (B (G 0) (B (F i) (B (G 0) y))) z = 0 :=
  spread (d.toBase.flags 0)
    (d.after wi ((d.ok.JMJ i).off hi) ((d.ok.QMJ d.shape i).off hi)) z

end Gap

namespace Gap

theorem unchanged (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0) :
    B (G 0) (B (F i) (B (G 0) y)) = B (F 0) (B (F i) (B (G 0) y)) := by
  let z := A (G i) (A (G 0) x)
  have pos : C 0 (B (G i) (B (G 0) y)) z ≠ 0 := d.ok.short.JH i 0
  have kv : v (B (F i) (B (G 0) y)) = 0 := by
    rcases d.shape.swap i hi with ⟨l,step⟩ | ⟨a,step⟩
    · rw [added (step _),d.wrong wi hi,zero_add] at pos
      have e := d.offZero wi hi z
      rw [shifted d.shape,← d.stable wi hi,d.self wi hi,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul pos)
    · rw [added (step _),d.wrong wi hi,zero_add] at pos
      have e := d.offFlag wi hi z
      rw [added (step _),d.self wi hi,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul pos)
  rw [d.shape.step,kv,zero_smul,add_zero]

theorem live (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0) :
    C i (B (F 0) (B (F i) (B (G 0) y))) (A (G 0) (A (F i) (A (G 0) x))) ≠ 0 := by
  rw [← d.unchanged wi hi]
  exact (d.ok.JMJ i).on

theorem thin (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    (hj : j ≠ 0) (ne : i ≠ j) : Small (A (F j)) := by
  by_contra wj
  obtain ⟨a,b,step⟩ := d.shape.colour j hj
  have zero (k : K) (z : V) :
      C k (B (F j) (B (F i) (B (G 0) y))) z = 0 :=
    spread wj (d.clearOther wi ne k) z
  have e := zero 0 (A (F 0) x)
  rw [added (step _),d.clearRed wi hi,zero_add] at e
  have hole := (mul_eq_zero.mp e).resolve_right (d.colourLive wj hj step)
  have h := zero i (A (G 0) (A (F i) (A (G 0) x)))
  rw [added (step _),hole,zero_mul,add_zero] at h
  exact d.live wi hi h

theorem redThin (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0) :
    Small (A (F 0)) :=
  fun _ nz _ => sameKer (d.live wi hi) nz (d.clearRed wi hi i _) (d.clearRed wi hi i _)

theorem otherLive (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    (hj : j ≠ 0) (ne : i ≠ j) :
    C i (B (F 0) (B (F i) (B (G 0) y))) (A (F j) x) ≠ 0 := by
  intro zero
  let R := A (F 0)
  let r := R x
  let z := A (F j) x
  have eq : Along r z := sameKer (d.live wi hi) (d.ok.short.M 0).nz
    (d.clearRed wi hi i x) zero
  have dead : A D r = 0 := by
    by_contra pr
    have line := d.toBase.narrow hj (d.thin wi hi hj ne) pr x
    have along := line.trans (eq.symm (d.ok.short.M j).nz)
    exact (d.ok.short.MM 0).on ((along.trans (d.redThin wi hi _ (d.ok.short.M 0).nz _))
      _ (d.ok.short.MP d.shape 0 0))
  exact d.toBase.singleLine (i := 0) (j := j) hj.symm
    (d.toBase.ker r dead) ((d.toBase.ker r dead).trans eq)

end Gap

namespace Gap

theorem held (d : Gap A B x y u v C) (wi : ¬ Small (A (F i))) (hi : i ≠ 0)
    (hj : j ≠ 0) (ne : i ≠ j) : Along x (A (F i) x) := by
  apply d.toBase.ker
  have line := (d.toBase.preserve 0).symm (image_ne (d.toBase.flags 0) d.toBase.nx)
  have e : C i (B (F 0) (B (F i) (B (G 0) y))) (A D (A (F i) x)) = 0 :=
    ((line.map (A (F i))).map (A D)) _ (d.ok.JMP d.shape i i)
  by_contra live
  exact d.otherLive wi hi hj ne (d.toBase.narrow hj (d.thin wi hi hj ne) live x _ e)

theorem impossible (d : Gap A B x y u v C) : False := by
  obtain ⟨i,hi,wi⟩ := d.toBase.someWide
  obtain ⟨j,hj,ne⟩ := twoOthers i
  have thin := d.thin wi hi hj ne
  let z := A (F j) x
  have pz : A D z ≠ 0 := fun h =>
    d.toBase.singleLine ne (d.held wi hi hj ne) (d.toBase.ker z h)
  have rel : Along (A D z) z := d.toBase.narrow hj thin pz x
  obtain ⟨a,b,step⟩ := d.shape.colour j hj
  have pos : C j (B (F j) (B (F j) y)) z ≠ 0 :=
    fun h => (d.ok.short.MM j).on (thin x (d.ok.short.M j).nz z _ h)
  have off : C j (B (F 0) (B (F j) y)) z = 0 := rel _ (d.ok.short.MP d.shape j j)
  rw [added (step _),off,zero_add] at pos
  have mute : C j (B (F 0) (B (F i) (B (G 0) y))) z = 0 := by
    rw [← d.stable wi hi]
    exact spread wi (d.after wi ((d.ok.JMM i).off ne) ((d.ok.QMM d.shape i).off ne)) z
  have e := d.clearOther wi ne j x
  rw [added (step _),show C j (B (F 0) (B (F i) (B (G 0) y))) (A (F j) x) = 0
    from mute,zero_add] at e
  have killed := (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul pos)
  have h := d.clearOther wi ne i x
  rw [added (step _),killed,zero_mul,add_zero] at h
  exact d.otherLive wi hi hj ne h

end Gap

theorem Base.fixedBlank (d : Base A B x y u v C) : Along x (A U x) := by
  by_contra h
  exact Gap.impossible ⟨d,h⟩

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

theorem Pairs.MR (ok : Pairs A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F i) y)) (A (F 0) (A (F i) x)) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, F 0] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Forward.RHJ (ok : Forward A B x y C) (i : K) :
    Only (rows C (B (G 0) (B (G i) (B (F 0) y)))) (A (G 0) (A (G i) (A (F 0) x))) 0 := by
  intro k
  exact (ok [F 0, G i, G 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Forward.RHR (ok : Forward A B x y C) (i : K) :
    Only (rows C (B (F 0) (B (G i) (B (F 0) y)))) (A (F 0) (A (G i) (A (F 0) x))) 0 := by
  intro k
  exact (ok [F 0, G i, F 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Forward.RRJ (ok : Forward A B x y C) :
    Only (rows C (B (G 0) (B (F 0) (B (F 0) y)))) (A (G 0) (A (F 0) (A (F 0) x))) 0 := by
  intro k
  exact (ok [F 0, F 0, G 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Forward.RMR (ok : Forward A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F i) (B (F 0) y))) (A (F 0) (A (F i) (A (F 0) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F 0, F i, F 0] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Forward.RMJ (ok : Forward A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (G 0) (B (F i) (B (F 0) y))) (A (G 0) (A (F i) (A (F 0) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F 0, F i, G 0] (by simp [F,G]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Forward.MIR (ok : Forward A B x y C) (hi : i ≠ 0) (j : K) :
    ∀ k, C k (B (F 0) (B (G j) (B (F i) y))) (A (F 0) (A (G j) (A (F i) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, G j, F 0] (by simp [F,G]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Forward.MIP (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) (j : K) :
    ∀ k, C k (B (F 0) (B (G j) (B (F i) y))) (A D (A (G j) (A (F i) x))) = 0 := by
  intro k
  have e : C k (B D (B (G j) (B (F i) y))) (A D (A (G j) (A (F i) x))) = 0 := by
    by_contra hn
    have h := (ok [F i, G j, D] (by simp [F,G,D]) (by simp) k).mp hn
    simp [good,F,G,D] at h
  rw [s.blank] at e
  exact e

theorem Forward.MIJ (ok : Forward A B x y C) (i : K) (j : K) :
    Only (rows C (B (G 0) (B (G j) (B (F i) y)))) (A (G 0) (A (G j) (A (F i) x))) i := by
  intro k
  exact (ok [F i, G j, G 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

theorem Pairs.JJ (ok : Pairs A B x y C) :
    ∀ k, C k (B (G 0) (B (G 0) y)) (A (G 0) (A (G 0) x)) ≠ 0 := by
  intro k
  exact (ok [G 0, G 0] (by simp [G]) (by simp) k).mpr (by simp [good,G])

/- In fact the kept red cannot preserve the initial line either.
   We choose a nonzero vector t in the image of the blank. -/
theorem Base.notOn (d : Base A B x y u v C) {b : V} (nz : A D b ≠ 0) :
    ¬ Along (A D b) x := by
  intro h
  have eq : (A U - A D) x = A U x := by rw [LinearMap.sub_apply,d.px,sub_zero]
  have nx := image_ne d.qu d.nx
  have ne : (A U - A D) x ≠ 0 := by rw [eq]; exact nx
  have line (z : V) : Along (A D b) (A U z) := by
    intro l el
    have e := d.left.blank x ne z
    rw [eq] at e
    have hz := ((h.trans d.fixedBlank).trans e) l el
    rw [LinearMap.sub_apply,map_sub,d.small b nz z l el,sub_zero] at hz
    exact hz
  exact d.qu (fun z hz w => ((line z).symm hz).trans (line w))

structure Red (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) (t : V) : Prop
    extends Base A B x y u v C where
  fixed : Along x (A (F 0) x)
  nt : t ≠ 0
  reached : ∃ b, A D b = t

namespace Red

theorem nx (d : Red A B x y u v C t) : x ≠ 0 := d.toBase.nx

theorem back (d : Red A B x y u v C t) : Along (A (F 0) x) x :=
  d.fixed.symm (d.ok.short.M 0).nz

theorem off (d : Red A B x y u v C t) : ¬ Along t x := by
  obtain ⟨b,rfl⟩ := d.reached
  exact d.toBase.notOn d.nt

theorem image (d : Red A B x y u v C t) (z : V) : Along t (A D z) := by
  obtain ⟨b,rfl⟩ := d.reached
  exact d.toBase.small b d.nt z

theorem nz (d : Red A B x y u v C t) (hi : i ≠ 0) : A D (A (F i) x) ≠ 0 :=
  fun e => d.toBase.singleLine hi (d.toBase.ker _ e) d.fixed

theorem outsideFlag (d : Red A B x y u v C t) (hi : i ≠ 0) (k : K) :
    A D (A (G k) (A (F i) x)) ≠ 0 := by
  intro h
  let L := A (G k)
  have nx := image_ne (d.toBase.flags k) d.nx
  have line : Along (L x) (L (A (F i) x)) :=
    ((d.toBase.preserve k).symm nx).trans (d.toBase.ker _ h)
  apply d.toBase.flags k
  intro z nz w
  have all (b : V) : Along (L x) (L b) := by
    intro l el
    have outside : ¬ Along x (A (F i) x) := fun h =>
      d.nz hi (line_of_zero (h.map (A D)) d.toBase.px)
    exact notAlong (f := l.comp L) d.nx outside el (line _ el) b
  exact ((all z).symm nz).trans (all w)

theorem flag (d : Red A B x y u v C t) (i : K) : Along x (A (G i) x) :=
  d.toBase.preserve i

theorem through (d : Red A B x y u v C t) (h : Along x p) : Along x (A (F 0) p) :=
  d.fixed.trans (h.map (A (F 0)))

theorem marked (d : Red A B x y u v C t) (h : Along x p) (j : K) :
    Along x (A (G j) p) := (d.flag j).trans (h.map (A (G j)))

theorem anchor (d : Red A B x y u v C t) (hi : i ≠ 0) :
    v y ≠ 0 ∧ C i u x ≠ 0 := by
  have pos : C i (B (G 0) y) x ≠ 0 := fun h => d.ok.short.H 0 i (d.flag 0 _ h)
  have off : C i (B (F 0) y) x = 0 := d.back _ ((d.ok.short.M 0).off hi.symm)
  rw [shifted d.shape,off,zero_add] at pos
  exact mul_ne_zero_iff.mp pos

theorem noShift (d : Red A B x y u v C t) {z : W n}
    (l : Along x p) (r : Along x q)
    (first : Only (rows C (B (F 0) z)) p 0) (second : Only (rows C (B (G 0) z)) q 0) :
    v z = 0 := by
  have one : (1 : K) ≠ 0 := by decide
  have e : C 1 (B (G 0) z) x = 0 := r.symm second.nz _ (second.off one.symm)
  have h : C 1 (B (F 0) z) x = 0 := l.symm first.nz _ (first.off one.symm)
  rw [shifted d.shape,h,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_right (d.anchor one).2

theorem baseZero (d : Red A B x y u v C t) : v (B (F 0) y) = 0 :=
  d.noShift (d.through d.fixed) (d.marked d.fixed 0) (d.ok.short.MM 0) (d.ok.short.MI 0 0)

theorem nextZero (d : Red A B x y u v C t) : v (B (F 0) (B (F 0) y)) = 0 :=
  d.noShift (d.through (d.through d.fixed)) (d.marked (d.through d.fixed) 0)
    d.ok.RRR d.ok.RRJ

theorem rightZero (d : Red A B x y u v C t) (i : K) :
    v (B (G i) (B (F 0) y)) = 0 :=
  d.noShift (d.through (d.marked d.fixed i)) (d.marked (d.marked d.fixed i) 0)
    (d.ok.RHR i) (d.ok.RHJ i)

end Red

namespace Red

theorem vu (d : Red A B x y u v C t) : v u ≠ 0 := by
  have one : (1 : K) ≠ 0 := by decide
  have hit := d.ok.short.JM 0
  have h : C 1 (B (F 0) (B (G 0) y)) x = 0 :=
    (d.through (d.flag 0)).symm hit.nz _ (hit.off one.symm)
  have e : C 1 (B (G 0) (B (G 0) y)) x ≠ 0 :=
    fun z => d.ok.short.JJ 1 (d.marked (d.flag 0) 0 _ z)
  rw [shifted d.shape,h,zero_add] at e
  have ne := left_ne_zero_of_mul e
  rw [d.shape.step,map_add,map_smul,smul_eq_mul,d.baseZero,zero_add] at ne
  exact right_ne_zero_of_mul ne

theorem tu (d : Red A B x y u v C t) (hi : i ≠ 0) : C i (B (F 0) u) x = 0 := by
  have hit := d.ok.short.JM 0
  have other := d.ok.short.MM 0
  have e : C i (B (F 0) (B (G 0) y)) x = 0 :=
    (d.through (d.flag 0)).symm hit.nz _ (hit.off hi.symm)
  have h : C i (B (F 0) (B (F 0) y)) x = 0 :=
    (d.through d.fixed).symm other.nz _ (other.off hi.symm)
  rw [d.shape.step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,h,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (d.anchor hi).1

theorem sameRight (d : Red A B x y u v C t) (hi : i ≠ 0)
    (h : v (B (F i) (B (F 0) y)) = 0) :
    B (G i) (B (F 0) y) = B (F i) (B (F 0) y) := by
  rcases d.shape.swap i hi with ⟨l,e⟩ | ⟨a,e⟩
  · have z := d.rightZero i
    rw [e,map_add,map_smul,smul_eq_mul,h,zero_add] at z
    rw [e,(mul_eq_zero.mp z).resolve_right d.vu,zero_smul,add_zero]
  · rw [e,d.baseZero,zero_smul,add_zero]

theorem killed (d : Red A B x y u v C t) (hi : i ≠ 0) (k : K) :
    C k (B (F 0) (B (F i) y)) t = 0 :=
  (d.image _).symm (d.nz hi) _ (d.ok.short.MP d.shape i k)

theorem twiceKilled (d : Red A B x y u v C t) (hi : i ≠ 0) (k : K) :
    C k (B (F 0) (B (F i) (B (F 0) y))) t = 0 :=
  (d.image _).symm (d.nz hi) _ (((d.back.map (A (F i))).map (A D)) _ (d.ok.RMP d.shape i k))

theorem blocked (d : Red A B x y u v C t) (hi : i ≠ 0) :
    Along t (A (F 0) (A (F i) x)) := by
  by_contra ind
  let z := A (F i) x
  let J := A (G 0)
  have first (k : K) (w : V) : C k (B (F 0) (B (F i) y)) w = 0 :=
    notAlong d.nt ind (d.killed hi k) (d.ok.short.MR hi k) w
  have second (k : K) (w : V) : C k (B (F 0) (B (F i) (B (F 0) y))) w = 0 :=
    notAlong d.nt ind (d.twiceKilled hi k)
      (((d.back.map (A (F i))).map (A (F 0))) _ (d.ok.RMR hi k)) w
  have pos := (d.ok.short.MI i 0).on
  simp only [rows] at pos
  rw [shifted d.shape,first,zero_add] at pos
  have e : C i (B (G 0) (B (F i) (B (F 0) y))) (J z) = 0 :=
    ((d.back.map (A (F i))).map J) _ (d.ok.RMJ hi i)
  rw [shifted d.shape,second,zero_add] at e
  have eq := d.sameRight hi ((mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul pos))
  have h := (d.ok.RHR i).on
  simp only [rows] at h
  rw [eq,second] at h
  exact h rfl

theorem witness (d : Red A B x y u v C t) :
    ∃ l : Test, l t = 0 ∧ l (A (F 0) x) ≠ 0 := by
  by_contra! h
  exact d.off ((show Along t (A (F 0) x) from h).trans d.back)

theorem common (d : Red A B x y u v C t) (hi : i ≠ 0) :
    Along (A (F 1) x) (A (F i) x) := by
  obtain ⟨l,ht,nr⟩ := d.witness
  exact sameKer (p := x) (f := l.comp (A (F 0))) nr (d.ok.short.M 1).nz
    (d.blocked (i := 1) (by decide) l ht) (d.blocked hi l ht)

theorem outside (d : Red A B x y u v C t) :
    ¬ Along t (A (F 1) x) := by
  obtain ⟨i,hi,wi⟩ := d.toBase.someWide
  obtain ⟨b,rfl⟩ := d.reached
  exact fun h => d.toBase.wide hi wi d.nt (h.trans (d.common hi))

end Red

namespace Red

theorem flagBlocked (d : Red A B x y u v C t) (j : K) :
    Along t (A (F 0) (A (G j) (A (F 1) x))) := by
  by_contra ind
  let z := A (F 1) x
  let w := A (G 0) (A (G j) z)
  have nz : w ≠ 0 := image_ne (d.toBase.flags 0)
    (image_ne (d.toBase.flags j) (d.ok.short.M 1).nz)
  have diag (i : K) (hi : i ≠ 0) (k : K) :
      v (B (G j) (B (F i) y)) * C k u w ≠ 0 ↔ i = k := by
    have line := (d.common hi).symm (d.ok.short.M i).nz
    have dead : C k (B (F 0) (B (G j) (B (F i) y))) w = 0 :=
      notAlong d.nt ind
        ((d.image _).symm (d.outsideFlag hi j) _ (d.ok.MIP d.shape i j k))
        (((line.map (A (G j))).map (A (F 0))) _ (d.ok.MIR hi j k)) w
    have h := (d.ok.MIJ i j).move ((line.map (A (G j))).map (A (G 0))) nz k
    simp only [rows] at h
    rw [shifted d.shape,dead,zero_add] at h
    exact h
  have one : (1 : K) ≠ 0 := by decide
  have two : (2 : K) ≠ 0 := by decide
  have mix := mul_ne_zero (left_ne_zero_of_mul ((diag 1 one 1).mpr rfl))
    (right_ne_zero_of_mul ((diag 2 two 2).mpr rfl))
  exact (by decide : (1 : K) ≠ 2) ((diag 1 one 2).mp mix)

theorem flaggedLine (d : Red A B x y u v C t) (hi : i ≠ 0) (j : K) :
    Along (A (F 1) x) (A (G j) (A (F i) x)) := by
  obtain ⟨l,ht,nr⟩ := d.witness
  have line := sameKer (p := x) (f := l.comp (A (F 0))) nr (d.ok.short.M 1).nz
    (d.blocked (i := 1) (by decide) l ht) (d.flagBlocked j l ht)
  exact line.trans ((d.common hi).map (A (G j)))

theorem markedKill (d : Red A B x y u v C t) (hi : i ≠ 0) (k : K) :
    C k (B (G 0) (B (F i) (B (F 0) y))) (A (F 1) x) = 0 := by
  have e := ((d.back.map (A (F i))).map (A (G 0))) _ (d.ok.RMJ hi k)
  exact (d.flaggedLine hi 0).symm (d.ok.short.MI i 0).nz _ e

theorem changed (d : Red A B x y u v C t) (hi : i ≠ 0) :
    v (B (F i) (B (F 0) y)) ≠ 0 := by
  intro h
  have e := d.markedKill hi 0
  rw [d.shape.step,h,zero_smul,add_zero] at e
  have pos := (d.ok.RHR i).on
  simp only [rows] at pos
  rw [d.sameRight hi h] at pos
  exact pos (notAlong d.nt d.outside (d.twiceKilled hi 0) e _)

theorem direction (d : Red A B x y u v C t) (hi : i ≠ 0) :
    ∃ b : W n →ₗ[ℤ] ℤ, ∀ z, B (G i) z = B (F i) z + b z • u := by
  rcases d.shape.swap i hi with h | ⟨l,e⟩
  · exact h
  · have z := d.rightZero i
    rw [e,d.baseZero,zero_smul,add_zero] at z
    exact False.elim (d.changed hi z)

theorem erased (d : Red A B x y u v C t) (hi : i ≠ 0) :
    C i u (A (F 1) x) = 0 := by
  obtain ⟨b,step⟩ := d.direction hi
  have hit := d.ok.RHR i
  have vanish : C i (B (F 0) (B (G i) (B (F 0) y))) x = 0 :=
    (d.through (d.marked d.fixed i)).symm hit.nz _ (hit.off hi.symm)
  rw [step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    d.tu hi,smul_zero,add_zero] at vanish
  have gone := notAlong d.nt d.off (d.twiceKilled hi i) vanish (A (F 1) x)
  have e := d.markedKill hi i
  rw [shifted d.shape,gone,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (d.changed hi)

end Red

namespace Red

theorem single (d : Red A B x y u v C t) (hi : i ≠ 0) :
    Only (rows C (B (F i) y)) (A (F 1) x) i :=
  (d.ok.short.M i).move ((d.common hi).symm (d.ok.short.M i).nz) (d.ok.short.M 1).nz

theorem base (d : Red A B x y u v C t) (hi : i ≠ 0) (k : K) :
    C k (B (F i) (B (F 0) y)) (A (F 1) x) = 0 :=
  (d.common hi).symm (d.ok.short.M i).nz _ ((d.back.map (A (F i))) _ (d.ok.short.RM hi k))

theorem nonzero (d : Red A B x y u v C t) (hi : i ≠ 0) (hj : j ≠ 0)
    {a : W n} {b : W n →ₗ[ℤ] ℤ} (step : ∀ w, B (F i) w = B (F 0) w + b w • a) :
    C j a (A (F 1) x) ≠ 0 := by
  intro dead
  have vanish := d.base hi j
  rw [added (step _),dead,mul_zero,add_zero] at vanish
  have same (k : K) (hk : k ≠ 0) :
      C j (B (F k) y) (A (F 1) x) = C j (B (F 0) y) (A (F 1) x) := by
    obtain ⟨l,m,e⟩ := d.shape.colour k hk
    have nm : m (B (F 0) y) ≠ 0 := by
      intro h
      have z := d.changed hk
      rw [e,h,zero_smul,add_zero] at z
      exact z d.nextZero
    have h := d.base hk j
    rw [added (e _),vanish,zero_add] at h
    rw [added (e _),(mul_eq_zero.mp h).resolve_left nm,mul_zero,add_zero]
  obtain ⟨k,hk,ne⟩ := twoOthers j
  have h : C j (B (F k) y) (A (F 1) x) = 0 := (d.single hk).off ne.symm
  exact (d.single hj).on ((same j hj).trans ((same k hk).symm.trans h))

theorem diag (d : Red A B x y u v C t) (hi : i ≠ 0) (hj : j ≠ 0) :
    C j (B (F 0) (B (F i) y)) (A (F 1) x) ≠ 0 ↔ i = j := by
  have h := d.ok.short.MI i 0
  have e := h.move ((d.flaggedLine hi 0).symm h.nz) (d.ok.short.M 1).nz j
  simp only [rows] at e
  rw [shifted d.shape,d.erased hj,mul_zero,add_zero] at e
  exact e

theorem unchanged (d : Red A B x y u v C t) (hi : i ≠ 0) (hj : j ≠ 0) :
    B (F j) (B (F i) y) = B (F 0) (B (F i) y) := by
  obtain ⟨k,hk,ne⟩ := twoOthers i
  obtain ⟨a,b,step⟩ := d.shape.colour j hj
  obtain ⟨l,e⟩ := d.direction hj
  have hit := d.ok.short.MI i j
  have off : C k (B (G j) (B (F i) y)) (A (F 1) x) = 0 :=
    (d.flaggedLine hi j).symm hit.nz _ (hit.off ne)
  have zero : C k (B (F 0) (B (F i) y)) (A (F 1) x) = 0 := by
    by_contra hn
    exact ne ((d.diag hi hk).mp hn)
  rw [added (e _),d.erased hk,mul_zero,add_zero,added (step _),zero,zero_add] at off
  rw [step,(mul_eq_zero.mp off).resolve_right (d.nonzero hj hk step),zero_smul,add_zero]

theorem impossible (d : Red A B x y u v C t) : False := by
  have one : (1 : K) ≠ 0 := by decide
  have two : (2 : K) ≠ 0 := by decide
  have ne : (1 : K) ≠ 2 := by decide
  have mixed := d.ok.short.MN ne 1
  rw [d.unchanged one two] at mixed
  have line := sameKer ((d.diag one one).mpr rfl) d.nt (d.killed one 1) mixed
  have hit := (d.ok.short.MM 2).on
  simp only [rows] at hit
  rw [d.unchanged two two] at hit
  exact hit ((line.trans ((d.common two).map (A (F 2)))) _ (d.killed two 2))

end Red

theorem noRed (d : Base A B x y u v C) (h : Along x (A (F 0) x)) : False := by
  obtain ⟨b,hb⟩ := d.someP
  exact Red.impossible (t := A D b) ⟨d,h,hb,b,rfl⟩

theorem Forward.MRR (ok : Forward A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F i) y))) (A (F 0) (A (F 0) (A (F i) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, F 0, F 0] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Forward.MRP (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F i) y))) (A D (A (F 0) (A (F i) x))) = 0 := by
  intro k
  have e : C k (B D (B (F 0) (B (F i) y))) (A D (A (F 0) (A (F i) x))) = 0 := by
    by_contra hn
    have h := (ok [F i, F 0, D] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Forward.MJR (ok : Forward A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (G 0) (B (F i) y))) (A (F 0) (A (G 0) (A (F i) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, G 0, F 0] (by simp [F,G]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)

theorem Pairs.HR (ok : Pairs A B x y C) (i : K) :
    Only (rows C (B (F 0) (B (G i) y))) (A (F 0) (A (G i) x)) 0 := by
  intro k
  exact (ok [G i, F 0] (by simp [G,F]) (by simp) k).trans (by simp [good,G,F])

/- If a kept nonred colour fixes the initial line, appending two
   unmarked reds or a red and a blank kills a basis on the left. -/
namespace Base

theorem twoReds (d : Base A B x y u v C) (hi : i ≠ 0) (fix : Along x (A (F i) x))
    (k : K) (z : V) : C k (B (F 0) (B (F 0) (B (F i) y))) z = 0 := by
  have nr : A D (A (F 0) x) ≠ 0 := fun h =>
    d.singleLine hi fix (d.ker _ h)
  have cut := (d.ok.short.MM 0).cut nr (d.ok.short.MP d.shape 0)
  have line := (fix.symm (d.ok.short.M i).nz).map (A (F 0))
  exact cut.kill ((line.map (A (F 0))) _ (d.ok.MRR hi k))
    ((line.map (A D)) _ (d.ok.MRP d.shape i k)) z

theorem onlyChange (d : Base A B x y u v C) (hi : i ≠ 0) (fix : Along x (A (F i) x))
    {a : W n} {b : W n →ₗ[ℤ] ℤ} {T : EndW n}
    (step : ∀ w, T w = B (F 0) w + b w • a)
    (test : Only (rows C (T (B (F 0) (B (F i) y)))) x i) : C 0 a x = 0 := by
  have pos := test.on
  have neg := test.off hi
  simp only [rows] at pos neg
  rw [added (step _),d.twoReds hi fix,zero_add] at pos neg
  exact (mul_eq_zero.mp neg).resolve_left (left_ne_zero_of_mul pos)

theorem rowLive (d : Base A B x y u v C) (hi : i ≠ 0) (fix : Along x (A (F i) x)) :
    v (B (F i) y) ≠ 0 := by
  intro h
  have eq : B (G 0) (B (F i) y) = B (F 0) (B (F i) y) := by
    rw [d.shape.step,h,zero_smul,add_zero]
  have line := (d.preserve 0).trans (fix.map (A (G 0)))
  have lj := (d.preserve 0).trans (line.map (A (G 0)))
  have li := fix.trans (line.map (A (F i)))
  have ej := (d.ok.MIJ i 0).move (lj.symm (d.ok.MIJ i 0).nz) d.nx
  have ei := (d.ok.MJM i).move (li.symm (d.ok.MJM i).nz) d.nx
  rw [eq] at ej ei
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have gu := d.onlyChange hi fix d.shape.step ej
  have ca := d.onlyChange hi fix step ei
  have pos : C 0 (B (G 0) y) x ≠ 0 := fun e => d.ok.short.H 0 0 (d.preserve 0 _ e)
  have neg : C 0 (B (F i) y) x = 0 :=
    fix.symm (d.ok.short.M i).nz _ ((d.ok.short.M i).off hi)
  rw [added (step y),ca,mul_zero,add_zero] at neg
  rw [shifted d.shape,gu,mul_zero,add_zero] at pos
  exact pos neg

theorem noFixed (d : Base A B x y u v C) (hi : i ≠ 0) (fix : Along x (A (F i) x)) :
    False := by
  have nv := d.rowLive hi fix
  let R := A (F 0)
  let r := R x
  have line := (d.preserve 0).trans (fix.map (A (G 0)))
  have back := line.symm (d.ok.short.MI i 0).nz
  have dead : C 0 (B (F 0) (B (G 0) (B (F i) y))) r = 0 :=
    (back.map R) _ (d.ok.MJR hi 0)
  rw [d.shape.step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,d.twoReds hi fix,zero_add] at dead
  have kill := (mul_eq_zero.mp dead).resolve_left nv
  have pos : C 0 (B (F 0) (B (G i) y)) r ≠ 0 :=
    fun e => (d.ok.short.HR i).on ((d.preserve i).map R _ e)
  have zero : C 0 (B (F 0) (B (F i) y)) r = 0 :=
    ((fix.symm (d.ok.short.M i).nz).map R) _ (d.ok.short.MR hi 0)
  rcases d.shape.swap i hi with ⟨b,step⟩ | ⟨a,step⟩
  · rw [step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,zero,kill,mul_zero,add_zero] at pos
    exact pos rfl
  · have yes : C 0 (B (G i) y) x ≠ 0 := fun e => d.ok.short.H i 0 (d.preserve i _ e)
    have no : C 0 (B (F i) y) x = 0 :=
      fix.symm (d.ok.short.M i).nz _ ((d.ok.short.M i).off hi)
    rw [added (step y),no,zero_add] at yes
    have e := d.ok.short.MI i i
    have eq := d.ok.short.MM i
    have off : C 0 (B (G i) (B (F i) y)) x = 0 :=
      ((d.preserve i).trans (fix.map (A (G i)))).symm e.nz _ (e.off hi)
    have van : C 0 (B (F i) (B (F i) y)) x = 0 :=
      (fix.trans (fix.map (A (F i)))).symm eq.nz _ (eq.off hi)
    rw [added (step _),van,zero_add] at off
    exact mul_ne_zero nv (right_ne_zero_of_mul yes) off

end Base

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

theorem Only.scale {d : ℤ} (e : ∀ k, d * g k p ≠ 0 ↔ i = k) :
    d ≠ 0 ∧ Only g p i := by
  have nd := left_ne_zero_of_mul ((e i).mpr rfl)
  refine ⟨nd,fun k => ?_⟩
  rw [← e k]
  exact ⟨mul_ne_zero nd,right_ne_zero_of_mul⟩

theorem Forward.MPR (ok : Forward A B x y C) (s : ShapeB B u v) (i : K) :
    ∀ k, C k (B (F 0) (B (F 0) (B (F i) y))) (A (F 0) (A D (A (F i) x))) = 0 := by
  intro k
  have e : C k (B (F 0) (B D (B (F i) y))) (A (F 0) (A D (A (F i) x))) = 0 := by
    by_contra hn
    have h := (ok [F i, D, F 0] (by simp [F,D]) (by simp) k).mp hn
    simp [good,F,D] at h
  rw [s.blank] at e
  exact e

theorem Forward.MMR (ok : Forward A B x y C) (hi : i ≠ 0) :
    ∀ k, C k (B (F 0) (B (F i) (B (F i) y))) (A (F 0) (A (F i) (A (F i) x))) = 0 := by
  intro k
  by_contra hn
  have h := (ok [F i, F i, F 0] (by simp [F]) (by simp) k).mp hn
  have e : i = k := Option.some.inj ((h (F i) (by simp)).resolve_left (by simp))
  have f : 0 = k := Option.some.inj ((h (F 0) (by simp)).resolve_left (by simp))
  exact hi (e.trans f.symm)


abbrev Van (C : Out n) (z : W n) := ∀ k : K, ∀ w : V, C k z w = 0
abbrev Quiet (C : Out n) (z : W n) := ∀ k : K, k ≠ 0 → ∀ w : V, C k z w = 0

def Free (A : L → EndV) (t z : V) := ¬ Along t (A (F 0) z)

structure Case (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) (t : V) : Prop
    extends Base A B x y u v C where
  nt : t ≠ 0
  reached : ∃ b, A D b = t

theorem addAfter {z z' a : W n} {d : ℤ} (e : z' = z + d • a)
    (T : EndW n) (k : K) (w : V) :
    C k (T z') w = C k (T z) w + d * C k (T a) w := by
  rw [e,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]

namespace Case

theorem nz (d : Case A B x y u v C t) (i : K) : A D (A (F i) x) ≠ 0 := by
  intro e
  have h := d.toBase.ker _ e
  by_cases hi : i = 0
  · subst i
    exact noRed d.toBase h
  · exact d.toBase.noFixed hi h

theorem nx (d : Case A B x y u v C t) : ¬ Along t x := by
  obtain ⟨b,rfl⟩ := d.reached
  exact d.toBase.notOn d.nt

theorem stable (d : Case A B x y u v C t) : A D t ≠ 0 := by
  intro e
  exact d.nx ((d.toBase.ker _ e).symm d.nt)

theorem pnz (d : Case A B x y u v C t) (i h : K) :
    A D (A (G h) (A (F i) x)) ≠ 0 := by
  intro e
  have back := (d.toBase.preserve h).symm (image_ne (d.toBase.flags h) d.toBase.nx)
  have same := pull (d.toBase.flags h) (back.trans (d.toBase.ker _ e))
  exact d.nz i (line_of_zero (same.map (A D)) d.toBase.px)

theorem image (d : Case A B x y u v C t) (z : V) : Along t (A D z) := by
  obtain ⟨b,rfl⟩ := d.reached
  exact d.toBase.small b d.nt z

theorem thin (d : Case A B x y u v C t) (hi : i ≠ 0) (e : Along t (A (F i) x))
    (z : V) : Along t (A (F i) z) := by
  intro l el
  have h := e.trans (d.toBase.line hi z) l el
  rw [LinearMap.sub_apply,map_sub,d.image z l el,sub_zero] at h
  exact h

theorem wide (d : Case A B x y u v C t) (hi : i ≠ 0) (e : ¬ Along t (A (F i) x)) :
    ¬ Small (A (F i)) := by
  intro sm
  obtain ⟨b,rfl⟩ := d.reached
  exact e (d.toBase.narrow hi sm d.nt x)

theorem onT (d : Case A B x y u v C t) (i : K) (k : K) : C k (B (F 0) (B (F i) y)) t = 0 :=
  (d.image _).symm (d.nz i) _ (d.ok.short.MP d.shape i k)

theorem onFlag (d : Case A B x y u v C t) (i h : K) (k : K) :
    C k (B (F 0) (B (G h) (B (F i) y))) t = 0 :=
  (d.image _).symm (d.pnz i h) _ (d.ok.MIP d.shape i h k)

theorem onRt (d : Case A B x y u v C t) (i : K) (k : K) :
    C k (B (F 0) (B (F 0) (B (F i) y))) (A (F 0) t) = 0 :=
  (((d.image _).symm (d.nz i)).map (A (F 0))) _ (d.ok.MPR d.shape i k)

theorem cut (d : Case A B x y u v C t) :
    Cut (rows C (B (F 0) (B (F 0) y))) (A (F 0) (A (F 0) x)) t :=
  (d.ok.short.MM 0).cut d.nt (d.onT 0)

theorem freeRed (d : Case A B x y u v C t) : Free A t (A (F 0) x) :=
  fun h => d.cut.hit.on (h _ (d.cut.zero 0))

theorem common (d : Case A B x y u v C t)
    (a : Along t (A (F 0) p)) (b : Along t (A (F 0) q)) (np : p ≠ 0) :
    Along p q := by
  let l := (C 0 (B (F 0) (B (F 0) y))).comp (A (F 0))
  have ne : l (A (F 0) x) ≠ 0 := d.cut.hit.on
  exact sameKer ne np (a _ (d.cut.zero 0)) (b _ (d.cut.zero 0))

theorem freeVan (d : Case A B x y u v C t) (hi : i ≠ 0) (e : Free A t (A (F i) x)) :
    Van C (B (F 0) (B (F i) y)) :=
  fun k => notAlong d.nt e (d.onT i k) (d.ok.short.MR hi k)

theorem flagVan (d : Case A B x y u v C t) (hi : i ≠ 0) (h : K)
    (e : Free A t (A (G h) (A (F i) x))) :
    Van C (B (F 0) (B (G h) (B (F i) y))) :=
  fun k => notAlong d.nt e (d.onFlag i h k) (d.ok.MIR hi h k)

theorem freeTwice (d : Case A B x y u v C t) (hi : i ≠ 0) (e : Free A t (A (F i) x)) :
    Van C (B (F 0) (B (F 0) (B (F i) y))) := by
  intro k z
  let l := C k (B (F 0) (B (F 0) (B (F i) y)))
  have g (a : V) : l (A (F 0) a) = 0 :=
    notAlong (f := l.comp (A (F 0))) d.nt e (d.onRt i k) (d.ok.MRR hi k) a
  by_cases sm : Small (A (F 0))
  · have nz : A D (A (F 0) (A (F i) x)) ≠ 0 := by
      have nr : A (F 0) (A (F i) x) ≠ 0 := by
        intro h
        exact e (fun f _ => by rw [h,map_zero])
      exact ((sm _ nr x).map (A D)).ne (d.nz 0)
    have h : l t = 0 := (d.image _).symm nz _ (d.ok.MRP d.shape i k)
    exact notAlong d.nt e h (g (A (F i) x)) z
  · exact spread sm g z

theorem probes (d : Case A B x y u v C t) (hi : i ≠ 0)
    (quiet : Quiet C (B (F 0) (B (F i) y))) :
    v (B (F i) y) ≠ 0 ∧ ∀ k : K, k ≠ 0 →
      (C k u (A (G 0) (A (F i) x)) ≠ 0 ↔ i = k) := by
  have e (k : K) (hk : k ≠ 0) :
      v (B (F i) y) * C k u (A (G 0) (A (F i) x)) ≠ 0 ↔ i = k := by
    have w := d.ok.short.MI i 0 k
    simp only [rows] at w
    rw [shifted d.shape,quiet k hk,zero_add] at w
    exact w
  have nv := left_ne_zero_of_mul ((e i hi).mpr rfl)
  refine ⟨nv,fun k hk => ?_⟩
  rw [← e k hk]
  exact ⟨mul_ne_zero nv,right_ne_zero_of_mul⟩

theorem freeEntry (d : Case A B x y u v C t) (hi : i ≠ 0) (e : Free A t (A (F i) x)) :
    v (B (F i) y) ≠ 0 ∧ Only (rows C u) (A (G 0) (A (F i) x)) i := by
  apply Only.scale
  intro k
  have h := d.ok.short.MI i 0 k
  simp only [rows] at h
  rw [shifted d.shape,d.freeVan hi e,zero_add] at h
  exact h

theorem cross (d : Case A B x y u v C t) (hi : i ≠ 0) (e : Free A t (A (F i) x))
    (k : K) : C k (B (F 0) u) t = 0 := by
  have h := d.onFlag i 0 k
  rw [addAfter (d.shape.step _),d.freeTwice hi e,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (d.freeEntry hi e).1

end Case

namespace Case

theorem freeT (d : Case A B x y u v C t)
    (blocked : Along t (A (F 0) p)) (outside : ¬ Along t p) : Free A t t := by
  intro h
  exact outside (d.common h blocked d.nt)

theorem secondFree (d : Case A B x y u v C t) (hi : i ≠ 0)
    (blocked : Along t (A (F 0) (A (F i) x))) (outside : ¬ Along t (A (F i) x)) :
    Free A t (A (F i) (A (F i) x)) := by
  intro h
  let R := A (F 0)
  let a := A (F i) x
  have dep := (d.toBase.line hi a).map R
  apply d.freeT blocked outside
  intro l el
  have hz := dep l (blocked l el)
  rw [LinearMap.sub_apply,map_sub,map_sub,show l (R (A (F i) a)) = 0 from h l el,
    zero_sub,neg_eq_zero] at hz
  exact (((d.image _).symm (d.nz i)).map R) _ hz

theorem deadTwice (d : Case A B x y u v C t) (hi : i ≠ 0)
    (blocked : Along t (A (F 0) (A (F i) x))) (k : K) :
    C k (B (F 0) (B (F 0) (B (F i) y))) (A (F 0) (A (F i) (A (F i) x))) = 0 := by
  let R := A (F 0)
  let a := A (F i) x
  let l := C k (B (F 0) (B (F 0) (B (F i) y)))
  have off : l (R a) = 0 := by
    by_cases h : R a = 0
    · rw [h,map_zero]
    have nz := ((blocked.symm h).map (A D)).ne d.stable
    exact (((d.image _).symm nz).trans blocked) _ (d.ok.MRP d.shape i k)
  have e := (d.toBase.line hi a).map R l off
  have gone : l (R (A D a)) = 0 := d.ok.MPR d.shape i k
  rw [LinearMap.sub_apply,map_sub,map_sub,gone,sub_zero] at e
  exact e

theorem untouched (d : Case A B x y u v C t) (hi : i ≠ 0)
    (blocked : Along t (A (F 0) (A (F i) x))) (outside : ¬ Along t (A (F i) x))
    (hj : j ≠ 0) (z : V) (nz : C j (B (F 0) (B (F i) y)) z ≠ 0) :
    B (F i) (B (F i) y) = B (F 0) (B (F i) y) := by
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have first := d.onT i j
  have eg : ∀ w, C j (B (F 0) (B (F 0) y)) w = 0 := d.cut.off hj
  rw [addAfter (step _),eg,zero_add] at first nz
  have kill := (mul_eq_zero.mp first).resolve_left (left_ne_zero_of_mul nz)
  have live : C j (B (F 0) a) (A (F 0) (A (F i) (A (F i) x))) ≠ 0 :=
    fun h => d.secondFree hi blocked outside (sameKer (right_ne_zero_of_mul nz) d.nt kill h)
  have e := d.ok.MMR hi j
  rw [addAfter (step _),d.deadTwice hi blocked,zero_add] at e
  rw [step,(mul_eq_zero.mp e).resolve_right live,zero_smul,add_zero]

theorem offDiag (d : Case A B x y u v C t) (hi : i ≠ 0)
    (blocked : Along t (A (F 0) (A (F i) x))) (outside : ¬ Along t (A (F i) x))
    (hj : j ≠ 0) (ne : i ≠ j) (z : V) : C j (B (F 0) (B (F i) y)) z = 0 := by
  by_contra hz
  have eq := d.untouched hi blocked outside hj z hz
  have hit := d.ok.short.MM i
  rw [eq] at hit
  exact hz (plane hit.on (d.onT i i) d.nt (hit.off ne) (d.onT i j) z)
end Case

namespace Case

theorem bothTwice (d : Case A B x y u v C t)
    (hi : i ≠ 0) (e : Free A t (A (F i) x))
    (blocked : Along t (A (F 0) (A (F j) x))) (outside : ¬ Along t (A (F j) x)) :
    Van C (B (F 0) (B (F 0) (B (F j) y))) := by
  intro k
  have h := d.onFlag j 0 k
  rw [addAfter (d.shape.step _),d.cross hi e,mul_zero,add_zero] at h
  exact notAlong d.nt (d.freeT blocked outside) h (d.onRt j k)


theorem lastFlag (d : Case A B x y u v C t) {s : W n}
    (van : Van C (B (F 0) s)) (hit : Only (rows C (B (G 0) s)) p i) :
    v s ≠ 0 ∧ Only (rows C u) p i := by
  apply Only.scale
  intro k
  have eq := hit k
  simp only [rows] at eq
  rw [shifted d.shape,van,zero_add] at eq
  exact eq

theorem lastWrong (d : Case A B x y u v C t) {s : W n}
    (van : Quiet C (B (F 0) s)) (hit : Only (rows C (B (G 0) s)) p i)
    (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) : C j u p = 0 := by
  have pos := hit.on
  have zero := hit.off ne
  simp only [rows] at pos zero
  rw [shifted d.shape,van i hi,zero_add] at pos
  rw [shifted d.shape,van j hj,zero_add] at zero
  exact (mul_eq_zero.mp zero).resolve_left (left_ne_zero_of_mul pos)

end Case

/- If both kept states are blocked then they agree in direction.
   The same must hold after a marked red. -/
structure Locked (A : L → EndV) (B : L → EndW n) (x : V)
    (y u : W n) (v : W n →ₗ[ℤ] ℤ) (C : Out n) (t : V) : Prop
    extends Case A B x y u v C t where
  blk : ∀ i, i ≠ (0 : K) → Along t (A (F 0) (A (F i) x))

namespace Locked

theorem same (d : Locked A B x y u v C t) (hi : i ≠ 0) (hj : j ≠ 0) :
    Along (A (F i) x) (A (F j) x) :=
  d.toCase.common (d.blk i hi) (d.blk j hj) (d.ok.short.M i).nz

theorem outside (d : Locked A B x y u v C t) (hi : i ≠ 0) :
    ¬ Along t (A (F i) x) := by
  obtain ⟨j,hj,w⟩ := d.toBase.someWide
  obtain ⟨b,rfl⟩ := d.reached
  exact fun e => d.toBase.wide hj w d.nt (e.trans (d.same hi hj))

theorem shiftedFree (d : Locked A B x y u v C t) (hi : i ≠ 0)
    (h : Free A t (A (G 0) (A (F i) x))) :
    Only (rows C u) (A (G 0) (A (G 0) (A (F i) x))) i :=
  (d.toCase.lastFlag (d.toCase.flagVan hi 0 h) (d.ok.MIJ i 0)).2

theorem fixed (d : Locked A B x y u v C t) (hi : i ≠ 0) :
    Along (A (F i) x) (A (G 0) (A (F i) x)) := by
  apply d.toCase.common (d.blk i hi) _ (d.ok.short.M i).nz
  by_contra h
  obtain ⟨j,hj,ne⟩ := twoOthers i
  have also : Free A t (A (G 0) (A (F j) x)) := fun b =>
    h (b.trans (((d.same hj hi).map (A (G 0))).map (A (F 0))))
  have second := d.shiftedFree hj also
  have first := d.shiftedFree hi h
  exact second.on ((((d.same hi hj).map (A (G 0))).map (A (G 0))) _ (first.off ne))

theorem twice (d : Locked A B x y u v C t) (hi : i ≠ 0) :
    Along (A (F i) x) (A (G 0) (A (G 0) (A (F i) x))) :=
  (d.fixed hi).trans ((d.fixed hi).map (A (G 0)))

theorem silent (d : Locked A B x y u v C t) (hi : i ≠ 0) (hj : j ≠ 0) :
    C i u (A (F j) x) = 0 := by
  by_contra pos
  obtain ⟨k,hk,ne⟩ := twoOthers i
  have dep := (d.same hj hk).trans (d.fixed hk)
  have eq := (d.ok.short.MI k 0).off ne.symm
  simp only [rows] at eq
  rw [shifted d.shape,d.toCase.offDiag hk (d.blk k hk) (d.outside hk) hi ne.symm,zero_add] at eq
  have zero := (mul_eq_zero.mp eq).resolve_right (dep.live (d.ok.short.MI k 0).nz pos)
  have van : Van C (B (F 0) (B (G 0) (B (F k) y))) := by
    intro l
    apply notAlong d.nt (d.toCase.freeT (d.blk k hk) (d.outside hk)) (d.toCase.onFlag k 0 l)
    rw [addAfter (d.shape.step _),zero,zero_mul,add_zero]
    exact d.toCase.onRt k l
  have hit := (d.toCase.lastFlag van (d.ok.MIJ k 0)).2
  exact pos (((d.same hj hk).trans (d.twice hk)).symm hit.nz _ (hit.off ne.symm))

theorem entry (d : Locked A B x y u v C t) (hi : i ≠ 0) (hj : j ≠ 0) :
    v (B (F j) y) * C i (B (F 0) u) (A (F 0) t) ≠ 0 ↔ j = i := by
  let l := C i (B (F 0) (B (G 0) (B (F j) y)))
  let z := A (G 0) (A (G 0) (A (F j) x))
  have eq := d.ok.MIJ j 0 i
  simp only [rows] at eq
  rw [shifted d.shape,d.twice hj _ (d.silent hi hj),mul_zero,add_zero] at eq
  have e : l (A (F 0) t) ≠ 0 ↔ j = i := by
    rw [← eq]
    constructor
    · intro yes no
      have out : ¬ Along t z := fun h =>
        d.outside hj (h.trans ((d.twice hj).symm (d.ok.MIJ j 0).nz))
      exact yes (notAlong d.nt out (d.toCase.onFlag j 0 i) no _)
    · intro yes no
      exact yes (notAlong d.nt (d.toCase.freeT (d.blk j hj) (d.outside hj))
        (d.toCase.onFlag j 0 i) no _)
  dsimp only [l] at e
  rw [addAfter (d.shape.step _),d.toCase.onRt j i,zero_add] at e
  exact e

theorem impossible (d : Locked A B x y u v C t) : False := by
  have one : (1 : K) ≠ 0 := by decide
  have two : (2 : K) ≠ 0 := by decide
  have ne : (1 : K) ≠ 2 := by decide
  exact ne ((d.entry two one).mp (mul_ne_zero
    (left_ne_zero_of_mul ((d.entry one one).mpr rfl))
    (right_ne_zero_of_mul ((d.entry two two).mpr rfl))))

end Locked

variable {a : W n} {b : W n →ₗ[ℤ] ℤ}

namespace Case

theorem editCut (d : Case A B x y u v C t)
    (step : ∀ s, B (F i) s = B (F 0) s + b s • a) (van : Van C (B (F 0) (B (F i) y))) :
    Cut (rows C (B (F 0) a)) (A (F 0) (A (F 0) x)) t := by
  let z := A (F 0) (A (F 0) x)
  have change (k : K) (w : V) : b y * C k (B (F 0) a) w =
      - C k (B (F 0) (B (F 0) y)) w := by
    have eq := van k w
    rw [addAfter (step y)] at eq
    exact eq_neg_of_add_eq_zero_right eq
  have pos : b y * C 0 (B (F 0) a) z ≠ 0 := by
    rw [change,neg_ne_zero]
    exact d.cut.hit.on
  have nb := left_ne_zero_of_mul pos
  refine ⟨?_,?_,d.nt⟩
  · intro k
    simp only [rows]
    rw [← mul_ne_zero_iff_left nb,change,neg_ne_zero]
    exact d.cut.hit k
  · intro k
    exact (mul_eq_zero.mp ((change k t).trans (by rw [d.onT 0 k,neg_zero]))).resolve_left nb

theorem selfEdit (d : Case A B x y u v C t)
    (step : ∀ s, B (F i) s = B (F 0) s + b s • a) (van : Van C (B (F 0) (B (F i) y))) :
    b (B (F i) y) ≠ 0 := by
  have hit := (d.ok.short.MM i).on
  simp only [rows] at hit
  rw [added (step _),van,zero_add] at hit
  exact left_ne_zero_of_mul hit

end Case

theorem Forward.MMJ (ok : Forward A B x y C) (i : K) :
    Only (rows C (B (G 0) (B (F i) (B (F i) y)))) (A (G 0) (A (F i) (A (F i) x))) i := by
  intro k
  exact (ok [F i, F i, G 0] (by simp [F,G]) (by simp) k).trans (by simp [good,F,G])

namespace Case

/- A free kept state becomes blocked on its second occurrence.
   Therefore a marked red after one occurrence and after two
   occurrences gives two independent tests of the other row. -/
theorem square (d : Case A B x y u v C t)
    (hi : i ≠ 0) (e : Free A t (A (F i) x)) :
    Along t (A (F 0) (A (F i) (A (F i) x))) ∧ Quiet C (B (F 0) (B (F i) (B (F i) y))) := by
  obtain ⟨a,b,step⟩ := d.shape.colour i hi
  have van := d.freeVan hi e
  have cut := d.editCut step van
  constructor
  · have eq := d.ok.MMR hi 0
    rw [addAfter (step _),d.freeTwice hi e,zero_add] at eq
    exact cut.ker ((mul_eq_zero.mp eq).resolve_left (d.selfEdit step van))
  · intro k hk z
    rw [addAfter (step _),d.freeTwice hi e,
      show C k (B (F 0) a) z = 0 from cut.off hk z,mul_zero,add_zero]

theorem otherZero (d : Case A B x y u v C t)
    (hi : i ≠ 0) (e : Free A t (A (F i) x)) (hj : j ≠ 0) (ne : i ≠ j) :
    ∀ z, C j u z = 0 := by
  obtain ⟨blocked,quiet⟩ := d.square hi e
  have first := (d.freeEntry hi e).2
  have second := d.lastWrong quiet (d.ok.MMJ i) hi hj ne
  apply notAlong first.nz _ (first.off ne) second
  intro hit
  have same := pull (d.toBase.flags 0) hit
  exact e (blocked.trans ((same.symm (d.ok.short.MM i).nz).map (A (F 0))))

/- The other colour must then be blocked before and after the
   marked red. This forces the double marked test to vanish. -/
theorem noFree (d : Case A B x y u v C t) (hi : i ≠ 0)
    (e : Free A t (A (F i) x)) : False := by
  obtain ⟨j,hj,ne⟩ := twoOthers i
  have kill := d.otherZero hi e hj ne
  have one := (d.ok.short.MI j 0).on
  have two := (d.ok.MIJ j 0).on
  simp only [rows] at one two
  rw [shifted d.shape,kill,mul_zero,add_zero] at one two
  have first : Along t (A (F 0) (A (F j) x)) := by
    by_contra h
    exact one (d.freeVan hj h _ _)
  have second : Along t (A (F 0) (A (G 0) (A (F j) x))) := by
    by_contra h
    exact two (d.flagVan hj 0 h _ _)
  have outside : ¬ Along t (A (F j) x) :=
    fun dep => one (dep.trans (d.common first second (d.ok.short.M j).nz) _ (d.onT j j))
  have same : Free A t (A (G 0) (A (F i) x)) := by
    intro h
    have line := pull (d.toBase.flags 0) (d.common second h (d.ok.short.MI j 0).nz)
    exact e (first.trans (line.map (A (F 0))))
  have zero : Van C (B (F 0) u) := by
    intro k z
    have eq := d.flagVan hi 0 same k z
    rw [addAfter (d.shape.step _),d.freeTwice hi e,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left (d.freeEntry hi e).1
  rw [addAfter (d.shape.step _),d.bothTwice hi e first outside,zero,mul_zero,add_zero] at two
  exact two rfl

theorem impossible (d : Case A B x y u v C t) : False := by
  have allBlocked (i : K) (hi : i ≠ 0) : Along t (A (F 0) (A (F i) x)) := by
    by_contra h
    exact d.noFree hi h
  exact Locked.impossible ⟨d,allBlocked⟩

end Case

theorem general (d : Base A B x y u v C) : False := by
  obtain ⟨b,hb⟩ := d.someP
  have h : Case A B x y u v C (A D b) := ⟨d,hb,b,rfl⟩
  exact h.impossible

theorem coordinate {A : L → Mat 2} {B : L → Mat n} {x : V} {y : W n}
    {C : K → Fin 2 → W n} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit n B s t)
    (zr : s 0 = 0) (zp : t 0 = 0)
    (one : ∀ i, i ≠ (0 : K) → r i = 1) (two : ∀ i, i ≠ (0 : K) → s i = 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,v,b'⟩ := rightShape b zr zp two
  exact general (A := fun e => action (A e)) (B := fun e => action (B e))
    (x := x) (y := y) (C := output C) (u := u) (v := v) ⟨leftShape a one,b',ok⟩

end ForwardPair

/- Exact threshold for the two-by-four forward readers with ranks 211 / 011.
   The four small certificates do not use the cut positions on the left.
   The upper bound even holds for arbitrary finite right width. -/
namespace SharpThree

open ForwardPair

def Pass (p t : K → ℕ) (n : ℕ) : Prop :=
  ∃ (A : L → Mat 2) (B : L → Mat 4) (x : V) (y : W 4) (C : K → Fin 2 → W 4),
    fit 2 A ![2,1,1] p ∧ fit 4 B ![0,1,1] t ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ n →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)

namespace Ex000

private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![0,0]]
  | (some c,false) => (![![![-1,-1],![-1,-1]],![![1,0],![-1,0]],![![0,0],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![-3,1],![0,0]]
  | (some c,true) => (![![![-4,0],![-1,-1]],![![-2,1],![-1,0]],![![-3,1],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![1,0,0,1],![0,1,0,0],![0,0,1,0],![0,0,0,0]]
  | (some c,false) => (![![![1,0,0,1],![0,1,0,0],![0,0,1,0],![0,0,0,0]],![![1,0,0,0],![0,1,0,1],![0,0,1,0],![0,0,0,0]],![![1,0,0,0],![0,1,0,0],![0,0,1,1],![0,0,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]
  | (some c,true) => (![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem two (p : K → ℕ) : Pass p ![0,0,0] 2 := by
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![-1,0,0,-1],![-1,0,0,-1]],![![0,1,0,1],![0,0,0,0]],![![0,0,1,1],![0,0,-1,-1]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![-3,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,1],![0,0]],![![1,-1],![0,0]],![![0,1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![-1,-1],![0,0]],![![1,0],![0,0]],![![1,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (fun _ => 0), ?_⟩
      intro i j
      simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      revert c i j
      decide +kernel
  · refine ⟨![-1,0,0,1], ![0,0,0,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,0],![0,0,0,0]],![![0,0,0,1],![0,0,0,0]],![![0,0,0,1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![0,0],![-1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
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

end Ex000

namespace Ex001

private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![0,0]]
  | (some c,false) => (![![![1,0],![1,0]],![![0,0],![1,-1]],![![0,0],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![-3,1],![0,0]]
  | (some c,true) => (![![![-2,1],![1,0]],![![-3,1],![1,-1]],![![-3,1],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![0,1,-1,1],![-1,1,1,0],![-1,0,1,0],![1,-1,0,0]]
  | (some c,false) => (![![![0,1,-1,1],![-1,1,1,0],![-1,0,1,0],![1,-1,0,0]],![![0,0,-1,0],![-1,1,1,0],![-1,1,1,1],![1,-1,0,0]],![![0,2,-2,0],![-1,0,2,1],![-1,0,1,0],![1,-1,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]]
  | (some c,true) => (![![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]],![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]],![![0,2,-3,-2],![-1,0,2,1],![-1,0,1,0],![1,-1,1,2]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem two (p : K → ℕ) : Pass p ![0,0,1] 2 := by
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![1,0,1,2],![0,0,0,0]],![![1,0,2,2],![-1,0,-2,-2]],![![1,1,0,1],![-1,-1,0,-1]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![-3,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,1],![0,0]],![![0,1],![0,0]],![![0,1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,0],![0,0]],![![1,-1],![0,0]],![![1,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (fun _ => 0), ?_⟩
      intro i j
      simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      revert c i j
      decide +kernel
  · refine ⟨![-1,0,0,1], ![0,1,0,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,0],![0,0,0,0]],![![0,1,0,1],![0,0,0,0]],![![0,-1,1,1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![0,0],![-1,0],![1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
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

end Ex001

namespace Ex010

private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![0,0]]
  | (some c,false) => (![![![1,0],![1,0]],![![0,0],![1,-1]],![![0,0],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![-3,1],![0,0]]
  | (some c,true) => (![![![-2,1],![1,0]],![![-3,1],![1,-1]],![![-3,1],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![0,1,-1,1],![-1,1,1,0],![-1,0,1,0],![1,-1,0,0]]
  | (some c,false) => (![![![0,1,-1,1],![-1,1,1,0],![-1,0,1,0],![1,-1,0,0]],![![0,2,-2,0],![-1,0,2,1],![-1,0,1,0],![1,-1,0,0]],![![0,0,-1,0],![-1,1,1,0],![-1,1,1,1],![1,-1,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]]
  | (some c,true) => (![![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]],![![0,2,-3,-2],![-1,0,2,1],![-1,0,1,0],![1,-1,1,2]],![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem two (p : K → ℕ) : Pass p ![0,1,0] 2 := by
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![1,0,1,2],![0,0,0,0]],![![1,1,0,1],![-1,-1,0,-1]],![![1,0,2,2],![-1,0,-2,-2]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![-3,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,1],![0,0]],![![0,1],![0,0]],![![0,1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,0],![0,0]],![![1,-1],![0,0]],![![1,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (fun _ => 0), ?_⟩
      intro i j
      simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      revert c i j
      decide +kernel
  · refine ⟨![-1,0,0,1], ![0,1,0,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,0],![0,0,0,0]],![![0,-1,1,1],![0,0,0,0]],![![0,1,0,1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![0,0],![1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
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

end Ex010

namespace Ex011

private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![0,0]]
  | (some c,false) => (![![![-1,-1],![-1,-1]],![![1,0],![-1,0]],![![0,0],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![-3,1],![0,0]]
  | (some c,true) => (![![![-4,0],![-1,-1]],![![-2,1],![-1,0]],![![-3,1],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![1,-1,0,0],![0,0,0,0],![0,0,0,0],![-1,-1,1,0]]
  | (some c,false) => (![![![1,-1,0,0],![0,0,0,0],![0,0,0,0],![-1,-1,1,0]],![![1,1,-1,0],![0,-2,1,0],![0,0,0,0],![-1,-1,1,0]],![![0,0,0,0],![0,0,0,0],![1,-1,0,0],![-1,-1,1,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![1,3,0,0],![0,-6,0,0],![0,2,0,0],![-1,-1,1,0]]
  | (some c,true) => (![![![1,3,0,0],![0,-6,0,0],![0,2,0,0],![-1,-1,1,0]],![![1,1,1,0],![0,-2,-2,0],![0,0,1,0],![-1,-1,1,0]],![![4,0,0,0],![-6,0,0,0],![3,-1,0,0],![-1,-1,1,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem two (p : K → ℕ) : Pass p ![0,1,1] 2 := by
  refine ⟨leftStep, rightStep, ![1,0], ![3,1,4,0],
    ![![![-2,-1,0,0],![-2,-1,0,0]],![![0,-1,-2,0],![0,0,0,0]],![![1,0,-1,1],![-1,0,1,-1]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![-3,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,1],![0,0]],![![1,-1],![0,0]],![![0,1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![-1,-1],![0,0]],![![1,0],![0,0]],![![1,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (fun _ => 0), ?_⟩
      intro i j
      simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      revert c i j
      decide +kernel
  · refine ⟨![2,-3,1,0], ![0,2,0,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,0],![0,0,0,0]],![![0,-2,1,0],![0,0,0,0]],![![1,-1,0,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![0,0],![1,0],![2,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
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

end Ex011

theorem two (p t : K → ℕ) (ht : t 0 = 0 ∧ t 1 ≤ 1 ∧ t 2 ≤ 1) : Pass p t 2 := by
  have E : t = ![0, t 1, t 2] := by
    funext i
    fin_cases i
    · exact ht.1
    · rfl
    · rfl
  rw [E]
  have h₁ : t 1 = 0 ∨ t 1 = 1 := by omega
  have h₂ : t 2 = 0 ∨ t 2 = 1 := by omega
  rcases h₁ with r | r <;> rcases h₂ with s | s <;> rw [r,s]
  · exact Ex000.two p
  · exact Ex001.two p
  · exact Ex010.two p
  · exact Ex011.two p

theorem forward (p t : K → ℕ) (n : ℕ) (ht : t 0 = 0 ∧ t 1 ≤ 1 ∧ t 2 ≤ 1) :
    Pass p t n ↔ n ≤ 2 := by
  constructor
  · rintro ⟨A,B,x,y,C,hA,hB,ok⟩
    by_contra hn
    apply ForwardPair.coordinate (x := x) (y := y) (C := C) hA hB rfl ht.1
      (by decide +kernel) (by decide +kernel)
    intro w hw hl c
    exact ok w hw (by omega) c
  · intro hn
    obtain ⟨A,B,x,y,C,hA,hB,ok⟩ := two p t ht
    exact ⟨A,B,x,y,C,hA,hB,fun w hw hl => ok w hw (hl.trans hn)⟩

end SharpThree
