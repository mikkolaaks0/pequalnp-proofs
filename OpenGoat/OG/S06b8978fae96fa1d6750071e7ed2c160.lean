import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp

namespace NarrowBlank

open Function

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev V := Fin 2 → ℚ
abbrev W (N : ℕ) := Fin N → ℚ
abbrev X := Fin 3 → ℚ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ
abbrev Z (n : ℕ) := Fin n → ℤ
abbrev EndV := V →ₗ[ℚ] V
abbrev EndW (N : ℕ) := W N →ₗ[ℚ] W N
abbrev Output (N : ℕ) := W N →ₗ[ℚ] V →ₗ[ℚ] X

section Geometry
variable {E F : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

def Along (x y : E) := ∃ a : ℚ, y = a • x

variable {x y z : E}

theorem Along.refl (x : E) : Along x x := ⟨1,(one_smul _ _).symm⟩

theorem Along.trans (h : Along x y) (t : Along y z) : Along x z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := t
  exact ⟨b*a,(mul_smul _ _ _).symm⟩

theorem Along.symm (h : Along x y) (ny : y ≠ 0) : Along y x := by
  obtain ⟨a,rfl⟩ := h
  have n : a ≠ 0 := fun e => ny (by rw [e,zero_smul])
  exact ⟨a⁻¹,(inv_smul_smul₀ n _).symm⟩

theorem Along.map (h : Along x y) (f : E →ₗ[ℚ] F) : Along (f x) (f y) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,map_smul _ _ _⟩

theorem Along.pull {f : E →ₗ[ℚ] F} (h : Along (f x) (f y)) (inj : Injective f) :
    Along x y := by
  obtain ⟨a,e⟩ := h
  exact ⟨a,inj (by rw [map_smul,e])⟩

theorem Along.zero (h : Along x y) (e : x = 0) : y = 0 := by
  obtain ⟨a,rfl⟩ := h
  rw [e,smul_zero]

theorem Along.kill (h : Along x y) {f : E →ₗ[ℚ] F} (e : f x = 0) : f y = 0 :=
  (h.map f).zero e

theorem Along.move (h : Along x y) {f : E →ₗ[ℚ] F} (n : f y ≠ 0) :
    f x ≠ 0 := fun e => n (h.kill e)

theorem nonzero {f : E →ₗ[ℚ] F} (h : Injective f) (n : x ≠ 0) :
    f x ≠ 0 := fun e => n (h (e.trans (map_zero f).symm))

theorem live {f : E →ₗ[ℚ] F} (n : f x ≠ 0) : x ≠ 0 :=
  fun e => n (by rw [e,map_zero])

private theorem nonline {p q : V} (np : p ≠ 0) (h : ¬ Along p q) :
    p 0 * q 1 - p 1 * q 0 ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  apply h
  by_cases n : p 0 = 0
  · have m : p 1 ≠ 0 := by
      intro z
      apply np
      funext i
      fin_cases i
      · exact n
      · exact z
    have q0 : q 0 = 0 := by
      rw [n,zero_mul] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left m
    refine ⟨q 1 / p 1,?_⟩
    funext i
    fin_cases i <;> simp [n,q0,m]
  refine ⟨q 0 / p 0,?_⟩
  funext i
  fin_cases i
  · simp [n]
  change q 1 = q 0 / p 0 * p 1
  field_simp
  nlinarith

theorem plane {p q : V} (np : p ≠ 0) (h : ¬ Along p q) (z : V) :
    ∃ a b : ℚ, z = a • p + b • q := by
  have nd := nonline np h
  refine ⟨(z 0*q 1-z 1*q 0) / (p 0*q 1-p 1*q 0),
    (p 0*z 1-p 1*z 0) / (p 0*q 1-p 1*q 0),?_⟩
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,← add_div]
  rw [eq_div_iff nd]
  fin_cases i <;> simp <;> ring

theorem vanish {p q : V} {f : V →ₗ[ℚ] E} (np : p ≠ 0) (h : ¬ Along p q)
    (fp : f p = 0) (fq : f q = 0) (z : V) : f z = 0 := by
  obtain ⟨a,b,rfl⟩ := plane np h z
  rw [map_add,map_smul,map_smul,fp,fq,smul_zero,smul_zero,add_zero]

theorem kernel {p q t : V} {f : V →ₗ[ℚ] E} (hit : f t ≠ 0) (np : p ≠ 0)
    (fp : f p = 0) (fq : f q = 0) : Along p q := by
  by_contra no
  exact hit (vanish np no fp fq t)

theorem thin {f : V →ₗ[ℚ] E} (h : ¬Injective f) {p : V} (hp : f p ≠ 0)
    (q : V) : Along (f p) (f q) := by
  obtain ⟨t,nt,ft⟩ : ∃ t, t ≠ 0 ∧ f t = 0 := by
    by_contra fail
    apply h
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    exact Classical.byContradiction fun n => fail ⟨z,n,hz⟩
  obtain ⟨a,b,rfl⟩ := plane nt (fun dep => hp (dep.kill ft)) q
  exact ⟨b,by rw [map_add,map_smul,map_smul,ft,smul_zero,zero_add]⟩

theorem cover {f : EndV} (h : Injective f) : Surjective f :=
  (LinearMap.injective_iff_surjective).mp h

end Geometry

def Pure (z : X) (i : K) := ∀ j, z j ≠ 0 ↔ i = j

variable {i j k l : K}

theorem Pure.on {z : X} (h : Pure z i) : z i ≠ 0 := (h i).mpr rfl

theorem Pure.nz {z : X} (h : Pure z i) : z ≠ 0 :=
  fun e => h.on (by rw [e]; rfl)

theorem Pure.off {z : X} (h : Pure z i) (ne : i ≠ j) : z j = 0 :=
  Classical.byContradiction fun n => ne ((h j).mp n)

theorem Pure.apart {z t : X} (h : Pure z i) (g : Pure t j) (ne : i ≠ j)
    (dep : Along z t) : False := by
  obtain ⟨a,rfl⟩ := dep
  exact g.on (by rw [Pi.smul_apply,h.off ne,smul_zero])

theorem Pure.dep {z t : X} (h : Pure z i) (g : Pure t i) : Along z t := by
  refine ⟨t i / z i,?_⟩
  funext k
  by_cases e : i = k
  · subst k
    simp [h.on]
  rw [Pi.smul_apply,g.off e,h.off e,smul_zero]

theorem Pure.back {z t : X} {r : ℚ} (e : t = r • z) (h : Pure t i) :
    Pure z i := by
  have nr : r ≠ 0 := fun f => h.nz (by rw [e,f,zero_smul])
  intro k
  have q := h k
  rw [e,Pi.smul_apply,smul_eq_mul] at q
  exact ⟨fun n => q.mp (mul_ne_zero nr n),fun f => right_ne_zero_of_mul (q.mpr f)⟩

theorem three (i : K) : ∃ j k : K, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

theorem last (i j : K) : ∃ k : K, i ≠ k ∧ j ≠ k := by
  obtain ⟨s,t,hs,ht,st⟩ := three i
  by_cases e : j = s
  · exact ⟨t,ht,by rw [e]; exact st⟩
  exact ⟨s,hs,e⟩

def Active (f : V →ₗ[ℚ] X) (i : K) := ¬ ∃ p, Pure (f p) i

theorem someActive (f : V →ₗ[ℚ] X) : ∃ i, Active f i := by
  by_contra fail
  have all (i : K) : ∃ p, Pure (f p) i :=
    Classical.byContradiction fun n => fail ⟨i,n⟩
  obtain ⟨p,hp⟩ := all 0
  obtain ⟨q,hq⟩ := all 1
  obtain ⟨t,ht⟩ := all 2
  obtain ⟨a,b,rfl⟩ := plane (live hp.nz)
    (fun e => hp.apart hq (by decide) (e.map f)) t
  exact ht.on (by rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    hp.off (j := 2) (by decide),hq.off (j := 2) (by decide),smul_zero,smul_zero,add_zero])


variable {N : ℕ}

abbrev I := Option K
variable {s : I}

theorem diff (h : i ≠ j) : some i ≠ some j := fun e => h (Option.some.inj e)

theorem Pure.forward {z t : X} (e : Along z t) (h : Pure z i) (nt : t ≠ 0) :
    Pure t i := by
  obtain ⟨_,eq⟩ := e.symm nt
  exact Pure.back eq h

theorem distinctImage {f : V →ₗ[ℚ] X} {p q : V} (a : Pure (f p) i)
    (b : Pure (f q) j) (ij : i ≠ j) : Injective f := by
  by_contra fail
  exact a.apart b ij (thin fail a.nz _)

theorem imageOff {f : V →ₗ[ℚ] X} {p q : V} (a : Pure (f p) i)
    (b : Pure (f q) j) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (z : V) :
    f z k = 0 := by
  obtain ⟨r,t,rfl⟩ := plane (live a.nz) (fun d => a.apart b ij (d.map f)) z
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    a.off ik,b.off jk,smul_zero,smul_zero,add_zero]

theorem missThird {f : V →ₗ[ℚ] X} {p q : V} (a : Pure (f p) i)
    (b : Pure (f q) j) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Active f k :=
  fun ⟨z,t⟩ => t.on (imageOff a b ij ik jk z)

structure Reader (N : ℕ) where
  A : I → EndV
  H : I → EndV
  B : I → EndW N
  U : I → W N
  v : I → W N →ₗ[ℚ] ℚ
  c : K → W N
  q : K → W N →ₗ[ℚ] ℚ
  a : V
  r : I → V →ₗ[ℚ] ℚ
  x : V
  y : W N
  C : Output N

namespace Reader
variable (d : Reader N)

def G (s : I) : EndW N := d.B s + (d.v s).smulRight (d.U s)
theorem flag (s : I) (z : W N) : d.G s z = d.B s z + d.v s z • d.U s := rfl
def E (s : I) := d.A s d.x
def Y (s : I) := d.H s d.x
def b (s : I) := d.B s d.y
def Mix (i j : K) := d.B i (d.b j)
abbrev Wide (i : K) := Injective (d.A i)
abbrev Acts (s : I) (i : K) := Active (d.C (d.U s)) i
abbrev Free (s : I) := ¬Along (d.E s) (d.Y s)
abbrev Zq (s : I) := X ⧸ LinearMap.range (d.C (d.U s))
def view (s : I) : W N →ₗ[ℚ] V →ₗ[ℚ] d.Zq s where
  toFun z := (LinearMap.range (d.C (d.U s))).mkQ.comp (d.C z)
  map_add' := by intro z t; ext p; simp
  map_smul' := by intro a z; ext p; simp

def D (s : I) := (d.view s).comp (d.B s)
def obs : W N →ₗ[ℚ] (∀ s : K, V →ₗ[ℚ] d.Zq s) := LinearMap.pi (fun s : K => d.D s)

theorem erase (s : I) (z : W N) : d.view s (d.G s z) = d.D s z := by
  apply LinearMap.ext
  intro p
  have e : d.view s (d.U s) p = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩
  rw [flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,e,smul_zero,add_zero]
  rfl

theorem response (s : I) {z : W N} {p : V} (h : Pure (d.C z p) i) :
    d.view s z p ≠ 0 ↔ d.Acts s i := by
  constructor
  · rintro live ⟨t,ht⟩
    obtain ⟨c,e⟩ := ht.dep h
    apply live
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨c • t,by rw [map_smul,e]⟩
  · intro act e
    obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
    exact act ⟨t,by rw [ht]; exact h⟩

theorem silence (s : I) {z : W N} {p : V} (h : d.C z p = 0) : d.view s z p = 0 := by
  change (LinearMap.range (d.C (d.U s))).mkQ (d.C z p) = 0
  rw [h,map_zero]


structure Clean (i : K) (P : EndV) (z : W N) : Prop where
  yes : ∀ s, Pure (d.C (d.G s z) (P (d.Y s))) i
  own : Pure (d.C (d.B i z) (P (d.E i))) i
  no : ∀ s, s ≠ some i → d.C (d.B s z) (P (d.E s)) = 0

structure Mixed (P : EndV) (z : W N) : Prop where
  kept : ∀ s, d.C (d.B s z) (P (d.E s)) = 0
  mark : ∀ s, d.C (d.G s z) (P (d.Y s)) = 0

structure Exact : Prop where
  late : ∀ s, s = none ∨ s = some 0 → ∀ z, d.H s z = d.A s z + d.r s z • d.a
  lastA : d.A (some 2) = d.A none
  lastH : d.H (some 2) = d.H none
  red : d.U (some 0) = d.U none
  shared : ∀ i : K, i ≠ 0 → i ≠ 2 → d.v i = d.v none
  redRow : ∃ h : ℚ, ∀ z, d.v (some 0) z = d.v none z + h * d.q 0 z
  early : ∀ i : K, i ≠ 2 → ∃ h : ℚ, d.U i = d.U none + h • d.c i
  small : ¬d.Wide 2
  shape : ∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ), ∀ z, d.A i z = d.A (some 2) z + b z • a
  blankFirst : ∀ l : K, d.C (d.B none (d.G l d.y)) (d.H l (d.E none)) = 0
  endBlank : ∀ s : K, d.C (d.B s (d.B none d.y)) (d.A none (d.E s)) = 0 ∧
    d.C (d.G s (d.B none d.y)) (d.A none (d.Y s)) = 0
  change : ∀ i : K, i ≠ 2 → ∀ z, d.B i z = d.B none z + d.q i z • d.c i
  single : ∀ i : K, Pure (d.C (d.b i) (d.E i)) i
  first : ∀ (s : K) (l : I), Pure (d.C (d.B s (d.G l d.y)) (d.H l (d.E s))) s
  one : ∀ i : K, d.Clean i (d.A i) (d.b i)
  mid : ∀ (i : K) (l : I) (s : K),
    Pure (d.C (d.G s (d.G l (d.b i))) (d.A i (d.H l (d.Y s)))) i ∧
    (s ≠ i → d.C (d.B s (d.G l (d.b i))) (d.A i (d.H l (d.E s))) = 0) ∧
    (s = i → Pure (d.C (d.B s (d.G l (d.b i))) (d.A i (d.H l (d.E s)))) i)
  head : ∀ i l : K, d.Clean i ((d.A i).comp (d.H l)) (d.G l (d.b i))
  tail : ∀ (i : K) (l : I) (s : K),
    Pure (d.C (d.G s (d.B i (d.G l d.y))) (d.H l (d.A i (d.Y s)))) i
  tailOff : ∀ (i : K) (l : I) (s : K), s ≠ i →
    d.C (d.B s (d.B i (d.G l d.y))) (d.H l (d.A i (d.E s))) = 0
  twice : ∀ i : K, d.Clean i ((d.A i).comp (d.A i)) (d.B i (d.b i))
  wrong : ∀ l i : K, l ≠ i → d.Mixed ((d.A i).comp (d.A l)) (d.B l (d.b i))
  blankTail : ∀ i l : K,
    Pure (d.C (d.G none (d.B i (d.G l d.y))) (d.H l (d.A i (d.Y none)))) i ∧
    d.C (d.B none (d.B i (d.G l d.y))) (d.H l (d.A i (d.E none))) = 0
  edge : ∀ i s : K,
    d.C (d.B s (d.B none (d.b i))) (d.A i (d.A none (d.E s))) = 0 ∧
    d.C (d.G s (d.B none (d.b i))) (d.A i (d.A none (d.Y s))) = 0

variable {d} {P : EndV} {z : W N}

theorem Exact.alive (h : d.Exact) (i : K) : d.E i ≠ 0 := live (h.single i).nz

theorem Exact.twiceLive (h : d.Exact) (i : K) : d.A i (d.E i) ≠ 0 :=
  live (h.one i).own.nz

theorem Clean.on (h : d.Clean i P z) (act : d.Acts s i) :
    d.D s z (P (d.Y s)) ≠ 0 := by
  rw [← d.erase]
  exact (d.response s (h.yes s)).mpr act

theorem Clean.self (h : d.Clean i P z) (act : d.Acts i i) :
    d.D i z (P (d.E i)) ≠ 0 := (d.response i h.own).mpr act

theorem Clean.off (h : d.Clean i P z) (ne : s ≠ some i) :
    d.D s z (P (d.E s)) = 0 := d.silence s (h.no s ne)

theorem Exact.free (h : d.Exact) (act : d.Acts s i) (ne : s ≠ some i) : d.Free s :=
  fun dep => (h.one i).on act ((dep.map _).kill ((h.one i).off ne))

structure Ready (d : Reader N) (s : I) : Prop where
  nonzero : d.E s ≠ 0
  free : d.Free s


theorem Mixed.zero (g : d.Mixed P z) (ready : d.Ready s)
    (v : V) : d.D s z (P v) = 0 := by
  have a : d.D s z (P (d.Y s)) = 0 := by
    rw [← d.erase]
    exact d.silence s (g.mark s)
  exact vanish (f := (d.D s z).comp P) ready.nonzero ready.free
    (d.silence s (g.kept s)) a v

theorem Clean.zero (g : d.Clean i P z) (ready : d.Ready s)
    (off : ¬d.Acts s i) (v : V) : d.D s z (P v) = 0 := by
  have a : d.D s z (P (d.Y s)) = 0 := by
    rw [← d.erase]
    exact Classical.byContradiction fun n => off ((d.response s (g.yes s)).mp n)
  have b : d.D s z (P (d.E s)) = 0 := by
    by_cases ne : s = some i
    · subst s
      exact Classical.byContradiction fun n => off ((d.response i g.own).mp n)
    exact g.off ne
  exact vanish (f := (d.D s z).comp P) ready.nonzero ready.free b a v

theorem contrast {p q : V} (dep : Along p q)
    (no : d.C (d.B s z) p = 0) (yes : Pure (d.C (d.G s z) q) i) :
    d.v s z ≠ 0 ∧ Pure (d.C (d.U s) p) i := by
  have eq := dep.kill no
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,eq,
    zero_add] at yes
  have nz : d.v s z ≠ 0 := fun e => yes.nz (by rw [e,zero_smul])
  obtain ⟨r,t⟩ := dep
  rw [t,map_smul,smul_smul] at yes
  exact ⟨nz,Pure.back rfl yes⟩

theorem nonzeroPair (h : d.Exact) (i : K) (l : I) : d.H l (d.E i) ≠ 0 :=
  live (h.first i l).nz

theorem Exact.same (h : d.Exact) : d.E (some 2) = d.E none := congrArg (fun M : EndV => M d.x) h.lastA

theorem Exact.start (h : d.Exact) : d.E none ≠ 0 := by
  rw [← h.same]
  exact h.alive 2

theorem Exact.blankReady (h : d.Exact) : d.Ready none := by
  obtain ⟨i,act⟩ := someActive (d.C (d.U none))
  exact ⟨h.start,h.free act (by simp)⟩

theorem Exact.lastReady (h : d.Exact) : d.Ready (some 2) := by
  refine ⟨h.alive 2,?_⟩
  intro dep
  have y : d.Y (some 2) = d.Y none := congrArg (fun M : EndV => M d.x) h.lastH
  rw [h.same,y] at dep
  exact h.blankReady.free dep

theorem Exact.flagWide (h : d.Exact) (l : K) : Injective (d.H l) := by
  by_contra fail
  have n : d.H l (d.E none) ≠ 0 := by
    rw [← h.same]
    exact nonzeroPair h 2 l
  obtain ⟨i,act⟩ := someActive (d.C (d.U none))
  have a := (thin fail n (d.Y none)).map (d.A i)
  exact act ⟨_,(contrast a ((h.head i l).no none (by simp))
    ((h.head i l).yes none)).2⟩

theorem Exact.side (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (z : d.A i (d.E s) ≠ 0) : Pure (d.C (d.U s) (d.E i)) i := by
  have a := (contrast (thin si z (d.Y s)) ((h.one i).no s ne)
    ((h.one i).yes s)).2
  obtain ⟨_,e⟩ := (thin si (h.alive i) (d.E s)).map (d.C (d.U s))
  exact Pure.back e a


theorem Exact.ax (h : d.Exact) (i : K) :
    d.A i (d.E (some 2)) ≠ 0 := by
  intro dead
  obtain ⟨a,b,e⟩ := h.shape i
  have zero := e (d.E (some 2))
  rw [dead] at zero
  have u := eq_neg_of_add_eq_zero_left zero.symm
  have dep : Along a (d.A (some 2) (d.E (some 2))) :=
    ⟨-b (d.E (some 2)),by rw [neg_smul];exact u⟩
  have back := (thin h.small (h.alive 2) (d.E (some 2))).trans
    (dep.symm (h.twiceLive 2))
  obtain ⟨m,ma⟩ := back
  have eq : Along (d.E (some 2)) (d.E i) :=
    ⟨1 + b d.x * m, by change d.A i d.x = _; rw [e d.x,ma,add_smul,one_smul,mul_smul]; rfl⟩
  exact h.twiceLive i (eq.kill dead)

theorem Exact.base (h : d.Exact) (si : ¬d.Wide i) :
    Pure (d.C (d.U none) (d.E i)) i :=
  h.side si (by simp) (by rw [← h.same]; exact h.ax i)

theorem Exact.across (h : d.Exact) (si : ¬d.Wide i) :
    d.A (some 2) (d.E i) ≠ 0 := by
  intro z
  obtain ⟨a,b,e⟩ := h.shape i
  have dep : Along a (d.A i (d.E i)) :=
    ⟨b (d.E i),by rw [e,z,zero_add]⟩
  have back := (thin si (h.alive i) (d.E i)).trans (dep.symm (h.twiceLive i))
  obtain ⟨m,ma⟩ := back
  have eq : Along (d.E i) (d.E (some 2)) := by
    refine ⟨1 - b d.x * m,?_⟩
    change a = m • d.E i at ma
    rw [sub_smul,one_smul,mul_smul,← ma]
    exact (eq_sub_iff_add_eq.mpr (e d.x).symm)
  exact h.twiceLive 2 (eq.kill z)

theorem conserve {p q : V} (dep : Along p q)
    (no : Pure (d.C (d.B s z) p) i) (yes : Pure (d.C (d.G s z) q) i)
    (act : d.Acts s i) (nz : d.v s z ≠ 0) : d.C (d.U s) p = 0 := by
  obtain ⟨r,e⟩ := dep
  rw [e,map_smul] at yes
  have marked := Pure.back rfl yes
  by_contra fail
  apply act
  refine ⟨p,Pure.forward ?_ no fail⟩
  obtain ⟨c,eq⟩ := no.dep marked
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at eq
  have rel : d.v s z • d.C (d.U s) p = (c-1) • d.C (d.B s z) p := by
    rw [sub_smul,one_smul,← eq,add_sub_cancel_left]
  exact ⟨(d.v s z)⁻¹*(c-1),by rw [mul_smul,← rel,inv_smul_smul₀ nz]⟩

theorem Exact.lock (h : d.Exact) (eq : Along (d.E i) (d.Y i)) :
    Injective (d.C (d.U i)) ∧ d.Acts i i := by
  obtain ⟨j,k,ij,ik,jk⟩ := three i
  have a := (contrast (eq.map (d.A j)) ((h.one j).no i (diff ij)) ((h.one j).yes i)).2
  have b := (contrast (eq.map (d.A k)) ((h.one k).no i (diff ik)) ((h.one k).yes i)).2
  have inj := distinctImage a b jk
  exact ⟨inj,missThird a b jk ij.symm ik.symm⟩


theorem Exact.vanishBlank (h : d.Exact) (dep : Along (d.E i) (d.Y i))
    (nx : Along (d.E i) d.x) (j : K) : d.v i (d.B none (d.b j)) = 0 := by
  have a := ((dep.map (d.A none)).map (d.A j)).kill (h.edge j i).1
  have b := (h.edge j i).2
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a,zero_add] at b
  have nz : d.A j (d.A none (d.Y i)) ≠ 0 := by
    have y : d.Y i ≠ 0 := nonzero (h.flagWide i) (live (h.alive i))
    have n : d.A j (d.A none d.x) ≠ 0 := by rw [← h.lastA]; exact h.ax j
    exact (((dep.symm y).trans nx).map (d.A none)).move n
  exact Classical.byContradiction fun t => smul_ne_zero t (nonzero (h.lock dep).1 nz) b

theorem Exact.unready (h : d.Exact) (dep : Along (d.E i) (d.Y i))
    (nx : Along (d.E i) d.x) (ij : i ≠ j) :
    d.v none (d.b j) ≠ 0 ∧ d.v none (d.b i) = 0 := by
  have a := (contrast ((dep.map (d.H none)).map (d.A j))
    ((h.mid j none i).2.1 ij) (h.mid j none i).1).1
  rw [d.flag,map_add,map_smul,h.vanishBlank dep nx,zero_add] at a
  refine ⟨fun e => a (by rw [e,zero_smul]),?_⟩
  have z : d.v i (d.G none (d.b i)) = 0 := by
    by_contra n
    have m := (h.mid i none i).2.2 rfl
    exact nonzero (h.lock dep).1 (live m.nz) (conserve
      ((dep.map (d.H none)).map (d.A i)) m (h.mid i none i).1 (h.lock dep).2 n)
  rw [d.flag,map_add,map_smul,h.vanishBlank dep nx,zero_add] at z
  exact Classical.byContradiction fun n => smul_ne_zero n (fun e => a (by rw [e,smul_zero])) z

theorem Exact.twoReady (h : d.Exact) (wj : d.Wide j) (ij : i ≠ j) :
    d.Ready i := by
  refine ⟨h.alive i,?_⟩
  intro dep
  obtain ⟨k,ik,jk⟩ := last i j
  have a := contrast (dep.map (d.A j)) ((h.one j).no i (diff ij)) ((h.one j).yes i)
  have b := contrast (dep.map (d.A k)) ((h.one k).no i (diff ik)) ((h.one k).yes i)
  have inj := distinctImage a.2 b.2 jk
  have c := contrast ((dep.map (d.A j)).map (d.A j)) ((h.twice j).no i (diff ij))
    ((h.twice j).yes i)
  have e : Along (d.E i) (d.A j (d.E i)) := ((a.2.dep c.2).pull inj).pull wj
  have t := contrast ((dep.map (d.A j)).map (d.H i)) (h.tailOff j i i ij)
    (h.tail j i i)
  have g : Along (d.E i) (d.H i (d.E i)) :=
    (e.trans ((a.2.dep t.2).pull inj)).trans
      ((e.symm (nonzero wj (h.alive i))).map _)
  have nx : Along (d.E i) d.x :=
    (((g.symm (nonzero (h.flagWide i) (h.alive i))).trans dep)).pull (h.flagWide i)
  have eq := contrast ((dep.map (d.A j)).map (d.H j)) (h.tailOff j j i ij)
    (h.tail j j i)
  have back : Along (d.E j) (d.Y j) :=
    ((nx.map (d.A j)).symm (h.alive j)).trans (((a.2.dep eq.2).pull inj).trans
      (((e.symm (nonzero wj (h.alive i))).trans nx).map (d.H j)))
  have xj : Along (d.E j) d.x := by
    have gx := e.trans (nx.map (d.A j))
    exact (gx.symm (h.alive j)).trans nx
  exact (h.unready dep nx ij).1 (h.unready back xj ij.symm).2

theorem Exact.firstHidden (h : d.Exact) (si : ¬d.Wide i) (wj : d.Wide j)
    (ji : j ≠ i) : d.v j (d.b i) ≠ 0 := by
  intro off
  have eq : d.G j (d.b i) = d.B j (d.b i) := by rw [flag,off,zero_smul,add_zero]
  have yes := (h.head i j).yes i
  have own := (h.head i j).own
  rw [eq] at yes own
  have a : d.A i (d.A j (d.E i)) = 0 := by
    by_contra nz
    exact own.nz ((thin si nz (d.H j (d.E i))).kill ((h.wrong j i ji).kept i))
  have b : d.A i (d.A j (d.Y i)) = 0 := by
    by_contra nz
    exact yes.nz ((thin si nz (d.H j (d.Y i))).kill ((h.wrong j i ji).mark i))
  obtain ⟨p,hp⟩ := cover wj d.x
  have no := vanish (f := (d.A i).comp (d.A j)) (h.alive i) (h.twoReady wj ji.symm).free a b p
  rw [LinearMap.comp_apply,hp] at no
  exact h.alive i no

theorem Exact.mix (h : d.Exact) (ready : d.Ready s) (ne : j ≠ i) (v : V) :
    d.D s (d.G j (d.b i)) (d.A i (d.A j v)) =
      d.v j (d.b i) • d.D s (d.U j) (d.A i (d.A j v)) := by
  have z : d.D s (d.B j (d.b i)) (d.A i (d.A j v)) = 0 :=
    (h.wrong j i ne).zero ready v
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,z,zero_add]

theorem Exact.mixWide (h : d.Exact) (ready : d.Ready s) (ne : j ≠ i)
    (wj : d.Wide j) (v : V) : d.D s (d.G j (d.b i)) (d.A i v) =
      d.v j (d.b i) • d.D s (d.U j) (d.A i v) := by
  obtain ⟨p,rfl⟩ := cover wj v
  exact h.mix ready ne p

theorem Exact.signal (h : d.Exact) (ready : d.Ready s) (ai : d.Acts s i)
    (ne : j ≠ i) (wj : d.Wide j) :
    d.v j (d.b i) ≠ 0 ∧ d.D s (d.U j) (d.A i (d.H j (d.Y s))) ≠ 0 := by
  have t := (h.head i j).on ai
  rw [LinearMap.comp_apply,h.mixWide ready ne wj] at t
  exact ⟨fun e => t (by rw [e,zero_smul]),fun e => t (by rw [e,smul_zero])⟩

theorem Exact.signalOwn (h : d.Exact) (ready : d.Ready i) (ai : d.Acts i i)
    (ne : j ≠ i) (wj : d.Wide j) :
    d.D i (d.U j) (d.A i (d.H j (d.E i))) ≠ 0 := by
  have t := (h.head i j).self ai
  rw [LinearMap.comp_apply,h.mixWide ready ne wj] at t
  exact fun e => t (by rw [e,smul_zero])

theorem Exact.signalOff (h : d.Exact) (ready : d.Ready s) (ai : d.Acts s i)
    (ne : j ≠ i) (wj : d.Wide j) (si : s ≠ some i) :
    d.D s (d.U j) (d.A i (d.H j (d.E s))) = 0 := by
  have t := (h.head i j).off si
  rw [LinearMap.comp_apply,h.mixWide ready ne wj] at t
  exact Classical.byContradiction fun n => smul_ne_zero (h.signal ready ai ne wj).1 n t


theorem Exact.inactive (h : d.Exact) (ready : d.Ready s) (off : ¬d.Acts s i)
    (j : K) (z : V) : d.v j (d.b i) • d.D s (d.U j) (d.A i (d.A j z)) = 0 := by
  obtain ⟨p,hp⟩ := cover (h.flagWide j) (d.A j z)
  have miss := (h.head i j).zero ready off p
  rw [LinearMap.comp_apply,hp] at miss
  by_cases e : j = i
  · subst j
    have old : d.D s (d.B i (d.b i)) (d.A i (d.A i z)) = 0 :=
      (h.twice i).zero ready off z
    rwa [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,old,zero_add] at miss
  rwa [h.mix ready e] at miss

theorem Exact.still (h : d.Exact) (ready : d.Ready s) (off : ¬d.Acts s i)
    (si : ¬d.Wide i) (ne : j ≠ i) (wj : d.Wide j) :
    d.D s (d.U j) (d.E i) = 0 := by
  obtain ⟨v,hv⟩ := cover wj d.x
  have t := h.inactive ready off j v
  rw [hv] at t
  exact Classical.byContradiction fun n => smul_ne_zero (h.firstHidden si wj ne) n t

theorem Exact.offset (h : d.Exact) (ready : d.Ready s) (ai : d.Acts s i) (wi : d.Wide i)
    (ji : j ≠ i) (si : s ≠ some i) :
    d.v j (d.b i) • d.D s (d.U j) (d.A i (d.E j)) = 0 ↔
      Along (d.H j (d.E s)) (d.E j) := by
  rw [show d.v j (d.b i) • d.D s (d.U j) (d.A i (d.E j)) =
      d.D s (d.G j (d.b i)) (d.A i (d.E j)) from (h.mix ready ji d.x).symm]
  constructor
  · intro zero
    exact (kernel ((h.head i j).on ai) (nonzero wi (nonzero (h.flagWide j) ready.nonzero))
      ((h.head i j).off si) zero).pull wi
  · intro dep
    exact (dep.map (d.A i)).kill ((h.head i j).off si)

private theorem point {f : V →ₗ[ℚ] X} {p q : V} (p0 : p ≠ 0) (e : f p = 0)
    (hq : Pure (f q) i) (ik : i ≠ k) (v : V) : f v k = 0 := by
  have ne : ¬Along p q := fun dep => hq.nz (dep.kill e)
  obtain ⟨a,b,rfl⟩ := plane p0 ne v
  rw [map_add,map_smul,map_smul,e,smul_zero,zero_add,Pi.smul_apply,hq.off ik,smul_zero]

theorem Exact.atCorner (h : d.Exact) (ji : j ≠ i)
    (wi : d.Wide i) (wj : d.Wide j) (e : d.v j (d.b i) = 0) :
    ∀ k, i ≠ k → ∀ p, d.C (d.U i) p k = 0 := by
  have eq : d.G j (d.b i) = d.B j (d.b i) := by rw [flag,e,zero_smul,add_zero]
  have yes := (h.head i j).yes i
  have own := (h.head i j).own
  rw [eq] at yes own
  have m := (h.wrong j i ji).mark i
  have a := (h.wrong j i ji).kept i
  have inj : Injective ((d.A i).comp (d.A j)) := wi.comp wj
  have xp : d.x ≠ 0 := live (h.alive i)
  have yp : d.Y i ≠ 0 := nonzero (h.flagWide i) xp
  have nz : d.v i (d.B j (d.b i)) ≠ 0 := by
    intro no
    rw [d.flag,no,zero_smul,add_zero] at m
    exact own.nz (vanish (nonzero inj (h.alive i))
      (fun t => (h.twoReady wj ji.symm).free (t.pull inj)) a m _)
  intro k ik p
  have l := point (nonzero inj (h.alive i)) a own ik p
  have r := point (nonzero inj yp) m yes ik p
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,l,zero_add] at r
  exact Classical.byContradiction fun t => smul_ne_zero nz t r

theorem Exact.inactiveWide (h : d.Exact) (ready : d.Ready s) (off : ¬d.Acts s i)
    (wi : d.Wide i) (wj : d.Wide j) (z : V) :
    d.v j (d.b i) • d.D s (d.U j) z = 0 := by
  obtain ⟨p,rfl⟩ := cover wi z
  obtain ⟨q,rfl⟩ := cover wj p
  exact h.inactive ready off j q

theorem Exact.shut (h : d.Exact) (ready : d.Ready s) (off : ¬d.Acts s i)
    (wi : d.Wide i) (wj : d.Wide j) (n : d.v j (d.b i) ≠ 0) (z : V) :
    d.D s (d.U j) z = 0 := by
  by_contra hit
  exact smul_ne_zero n hit (h.inactiveWide ready off wi wj z)

theorem Exact.edgeZero (h : d.Exact) (ready : d.Ready k) (i : K) (z : V) :
    d.D k (d.B none (d.b i)) (d.A i (d.A none z)) = 0 := by
  let f := (d.D k (d.B none (d.b i))).comp ((d.A i).comp (d.A none))
  have a : f (d.E k) = 0 := d.silence k (h.edge i k).1
  have b : d.D k (d.B none (d.b i)) (d.A i (d.A none (d.Y k))) = 0 := by
    rw [← d.erase]
    exact d.silence k (h.edge i k).2
  exact vanish (f := f) ready.nonzero ready.free a b z

theorem Exact.chan (h : d.Exact) (l : K) (le : l ≠ 2) (off : d.U l ≠ d.U none)
    {s : I} {p : V} (zero : d.D s (d.U l) p = 0)
    (blank : d.D s (d.U none) p = 0) : d.D s (d.c l) p = 0 := by
  obtain ⟨r,e⟩ := h.early l le
  have n : r ≠ 0 := fun t => off (by rw [e,t,zero_smul,add_zero])
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,blank,zero_add] at zero
  exact Classical.byContradiction fun t => smul_ne_zero n t zero

theorem Exact.unchanged (h : d.Exact) (l : K) (le : l ≠ 2) (s : I) (p : V)
    (z : W N) (zero : d.D s (d.c l) p = 0) :
    d.D s (d.B l z) p = d.D s (d.B none z) p := by
  rw [h.change l le,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    zero,smul_zero,add_zero]

theorem Exact.chanBack (h : d.Exact) (l : K) (le : l ≠ 2) {s : I} {p : V} {z : W N}
    (n : d.q l z ≠ 0) (zero : d.D s (d.B l z) p = 0)
    (blank : d.D s (d.B none z) p = 0) : d.D s (d.c l) p = 0 := by
  rw [h.change l le,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,blank,zero_add] at zero
  exact Classical.byContradiction fun t => smul_ne_zero n t zero

theorem Exact.chanRed (h : d.Exact) {z : W N}
    (diff : d.v (some 0) z ≠ d.v none z) : d.q 0 z ≠ 0 := by
  obtain ⟨r,e⟩ := h.redRow
  intro t
  exact diff (by rw [e,t,mul_zero,add_zero])

theorem Exact.eqRed (h : d.Exact) {z : W N}
    (e : d.q 0 z = 0) : d.v (some 0) z = d.v none z :=
  Classical.byContradiction fun n => h.chanRed n e

structure Twin (d : Reader N) (i j k : K) : Prop extends d.Exact where
  si : ¬d.Wide i
  sj : ¬d.Wide j
  wk : d.Wide k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  j2 : j = 2

namespace Twin
variable {d : Reader N}

theorem bottom (h : d.Twin i j k) : d.E j = d.E none := by rw [h.j2,h.same]

theorem ne (h : d.Twin i j k) : ¬Along (d.E i) (d.E j) :=
  fun dep => (h.toExact.base h.si).apart (h.toExact.base h.sj) h.ij (dep.map _)

theorem blankActive (h : d.Twin i j k) : d.Acts none k :=
  missThird (h.toExact.base h.si) (h.toExact.base h.sj) h.ij h.ik h.jk

theorem hiddenI (h : d.Twin i j k) : ¬d.Acts none i :=
  fun a => a ⟨_,h.toExact.base h.si⟩

theorem hiddenJ (h : d.Twin i j k) : ¬d.Acts none j :=
  fun a => a ⟨_,h.toExact.base h.sj⟩

theorem across (h : d.Twin i j k) : d.A j (d.E i) ≠ 0 := by
  rw [h.j2]
  exact h.toExact.across h.si

theorem held (h : d.Twin i j k) : Along (d.E j) (d.H i (d.E j)) := by
  have one := h.toExact.base h.sj
  have two := h.toExact.base h.si
  have hit : d.A j (d.E none) ≠ 0 := by rw [← h.bottom];exact h.twiceLive j
  have cmp := (thin h.sj hit (d.Y none)).map (d.H i)
  have test := (contrast cmp (h.blankTail j i).2 (h.blankTail j i).1).2
  have dep := (one.dep test).pull (distinctImage one two h.ij.symm)
  exact dep.trans (((thin h.sj (h.alive j) (d.E none)).symm hit).map _)

theorem sees (h : d.Twin i j k) : d.D none (d.U i) (d.A k (d.E i)) ≠ 0 := by
  intro z
  have dep := (h.toExact.offset h.toExact.blankReady h.blankActive h.wk h.ik
    (by simp)).mp (by rw [z,smul_zero])
  rw [← h.bottom] at dep
  exact h.ne ((h.held.trans dep).symm (h.alive i))

theorem reaches (h : d.Twin i j k) (n : d.A j (d.E i) ≠ 0) :
    d.v i (d.b j) ≠ 0 := by
  intro e
  have a : d.A j (d.A i (d.Y j)) ≠ 0 :=
    ((thin h.si (h.alive i) (d.Y j)).symm (live ((h.one i).yes j).nz)).move n
  have b := (h.head j i).yes j
  rw [d.flag i (d.b j),e,zero_smul,add_zero] at b
  exact b.nz ((thin h.sj a (d.H i (d.Y j))).kill ((h.wrong i j h.ij).mark j))

theorem low (h : d.Twin i j k) (ready : d.Ready s) (off : ¬d.Acts s j) :
    d.D s (d.U i) (d.E j) = 0 := by
  have z := h.toExact.inactive ready off i d.x
  have e : d.D s (d.U i) (d.A j (d.E i)) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero (h.reaches h.across) t z
  exact ((thin h.sj (h.alive j) (d.E i)).symm h.across).kill e

theorem sameU (h : d.Twin i j k) : d.U i = d.U none := by
  by_cases i0 : i = 0
  · rw [i0,h.red]
  exfalso
  have ie : i ≠ 2 := by rw [← h.j2];exact h.ij
  have n : d.v i (d.b i) ≠ 0 := by
    rw [h.shared i i0 ie]
    intro e
    have q := (h.mid i none i).2.2 rfl
    rw [flag,e,zero_smul,add_zero] at q
    have hit : d.A i (d.A none (d.E i)) ≠ 0 := by
      rw [← h.lastA]
      exact ((thin h.small (h.alive 2) (d.E i)).symm
        (h.toExact.across h.si)).move (h.toExact.ax i)
    exact q.nz ((thin h.si hit (d.H none (d.E i))).kill (h.edge i i).1)
  have f : d.D none (d.U i) (d.A i (d.E i)) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero n t
      (h.toExact.inactive h.toExact.blankReady h.hiddenI i d.x)
  have dead := ((thin h.si (h.alive i) (d.E i)).symm (h.twiceLive i)).kill f
  exact h.sees (vanish (h.alive i) h.ne dead
    (h.low h.toExact.blankReady h.hiddenJ) _)

theorem different (h : d.Twin i j k) : d.U k ≠ d.U none := by
  intro eq
  have ready := h.toExact.blankReady
  have dead := vanish (h.alive i) h.ne
    (h.toExact.still ready h.hiddenI h.si h.ik.symm h.wk)
    (h.toExact.still ready h.hiddenJ h.sj h.jk.symm h.wk)
  have z := h.sees
  rw [congrArg (d.D none) (h.sameU.trans eq.symm)] at z
  exact z (dead _)

theorem impossible (h : d.Twin i j k) : False := by
  have act : d.Acts i k := by
    change Active (d.C (d.U i)) k
    rw [h.sameU]
    exact h.blankActive
  have off : ¬d.Acts i j := by
    change ¬Active (d.C (d.U i)) j
    rw [h.sameU]
    exact h.hiddenJ
  have ready := h.toExact.twoReady h.wk h.ik
  have blank := h.low ready off
  rw [congrArg (d.D i) h.sameU] at blank
  have k2 : k ≠ 2 := by rw [← h.j2];exact h.jk.symm
  have zero := h.toExact.chan k k2 h.different
    (h.toExact.still ready off h.sj h.jk.symm h.wk) blank
  have edge : d.D i (d.B none d.y) (d.A j (d.E i)) = 0 := by
    rw [h.j2,h.lastA]
    exact d.silence i (h.endBlank i).1
  have f : d.D i (d.b k) (d.E j) = 0 := by
    rw [b,h.toExact.unchanged k k2 i _ _ zero]
    exact ((thin h.sj (h.alive j) (d.E i)).symm h.across).kill edge
  have rel := kernel ((h.one k).on act) (h.alive j) f ((h.one k).off (diff h.ik))
  exact h.sees (rel.kill (h.low h.toExact.blankReady h.hiddenJ))

end Twin

theorem Exact.fails (h : d.Exact) (ij : i ≠ j) (sj : ¬d.Wide j)
    (act : d.Acts i j) : d.A j (d.E i) = 0 := by
  by_contra n
  exact act ⟨_,h.side sj (diff ij) n⟩

theorem Exact.failsFlag (h : d.Exact) (ij : i ≠ j) (sj : ¬d.Wide j)
    (act : d.Acts i j) (l : K) : d.A j (d.H l (d.E i)) = 0 := by
  by_contra n
  have cmp := thin sj n (d.H l (d.Y i))
  exact act ⟨_,(contrast cmp ((h.head j l).no i (diff ij)) ((h.head j l).yes i)).2⟩

theorem Exact.failsRed (h : d.Exact) (ij : i ≠ j) (j2 : j = 2)
    (act : d.Acts i j) : d.A j (d.A (some 0) (d.E i)) = 0 := by
  subst j
  have a := h.fails ij h.small act
  have b := h.failsFlag ij h.small act 2
  have c := h.failsFlag ij h.small act 0
  rw [h.lastH,h.late none (Or.inl rfl),← h.lastA,a,zero_add,map_smul] at b
  have n : d.r none (d.E i) ≠ 0 := by
    intro z
    have q := nonzeroPair h i (some 2)
    exact q (by rw [h.lastH,h.late none (Or.inl rfl),← h.lastA,a,z,zero_smul,add_zero])
  have zero : d.A (some 2) d.a = 0 := Classical.byContradiction fun t => smul_ne_zero n t b
  rwa [h.late (some 0) (Or.inr rfl),map_add,map_smul,zero,smul_zero,add_zero] at c

structure Fork (d : Reader N) (i j k : K) : Prop extends d.Exact where
  wi : d.Wide i
  sj : ¬d.Wide j
  wk : d.Wide k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  j2 : j = 2

namespace Fork
variable {d : Reader N}

theorem flip (h : d.Fork i j k) : d.Fork k j i :=
  ⟨h.toExact,h.wk,h.sj,h.wi,h.jk.symm,h.ik.symm,h.ij.symm,h.j2⟩

theorem ready (h : d.Fork i j k) : d.Ready i := h.toExact.twoReady h.wk h.ik

theorem ie (h : d.Fork i j k) : i ≠ 2 := by rw [← h.j2];exact h.ij
theorem ke (h : d.Fork i j k) : k ≠ 2 := by rw [← h.j2];exact h.jk.symm

theorem bottom (h : d.Fork i j k) : d.E j = d.E none := by rw [h.j2,h.same]

theorem plain (h : d.Fork i j k) : ¬d.Acts none j :=
  fun a => a ⟨_,h.toExact.base h.sj⟩

theorem redPure (h : d.Fork i j k) (late : i = 0) : Pure (d.C (d.U i) (d.E j)) j := by
  rw [late,h.red]
  exact h.toExact.base h.sj

theorem cross (h : d.Fork i j k) : d.v k (d.b i) ≠ 0 := by
  intro e
  have off := h.toExact.atCorner h.ik.symm h.wi h.wk e j h.ij
  have a : d.Acts i j := fun ⟨_,t⟩ => t.on (off _)
  have cut : ∀ i j k : K, i ≠ j → i ≠ k → j ≠ k → j = 2 → i = 0 ∨ k = 0 := by decide
  rcases cut i j k h.ij h.ik h.jk h.j2 with l|l
  · exact a ⟨_,h.redPure l⟩
  have az : d.A j (d.A k (d.E i)) = 0 := by rw [l];exact h.toExact.failsRed h.ij h.j2 a
  have dep := kernel (h.twiceLive j) (nonzero h.wk (h.alive i)) az
    (h.toExact.failsFlag h.ij h.sj a k)
  have q := (h.head i k).own.nz
  rw [d.flag,e,zero_smul,add_zero] at q
  exact q ((dep.map (d.A i)).kill ((h.wrong k i h.ik.symm).kept i))

theorem low (h : d.Fork i j k) (ready : d.Ready s) (off : ¬d.Acts s j) :
    d.D s (d.U k) (d.E j) = 0 := h.toExact.still ready off h.sj h.jk.symm h.wk
theorem inactivePair (h : d.Fork i j k) (ready : d.Ready s)
    (off : ¬d.Acts s k) (z : V) : d.D s (d.B k (d.b k)) z = 0 := by
  obtain ⟨p,rfl⟩ := cover h.wk z
  obtain ⟨q,rfl⟩ := cover h.wk p
  exact (h.twice k).zero ready off q

theorem mixedPair (h : d.Fork i j k) (ready : d.Ready s)
    (z : V) : d.D s (d.B i (d.b k)) z = 0 := by
  obtain ⟨p,rfl⟩ := cover h.wk z
  obtain ⟨q,rfl⟩ := cover h.wi p
  exact (h.wrong i k h.ik).zero ready q

theorem collinear (h : d.Fork i j k) (ready : d.Ready s)
    (ai : d.Acts s i) (ne : s ≠ some i) (one : d.D s (d.b i) (d.E j) = 0)
    (ci : d.D s (d.c i) (d.E j) = 0) (ck : d.D s (d.c k) (d.E j) = 0) :
    Along (d.E j) (d.E s) ∧ Along (d.E j) (d.A i (d.E j)) := by
  have two : d.D s (d.B i (d.b i)) (d.E j) = 0 := by
    rw [h.toExact.unchanged i h.ie s _ _ ci,← h.toExact.unchanged k h.ke s _ _ ck]
    exact h.flip.mixedPair ready _
  have f := kernel ((h.one i).on ai) (h.alive j) one ((h.one i).off ne)
  have g : Along (d.E j) (d.A i (d.A i (d.E s))) :=
    kernel ((h.twice i).on ai) (h.alive j) two ((h.twice i).off ne)
  have e := (f.symm (nonzero h.wi ready.nonzero)).trans g
  exact ⟨f.trans ((e.pull h.wi).symm (nonzero h.wi ready.nonzero)),
    g.trans ((f.symm (nonzero h.wi ready.nonzero)).map (d.A i))⟩

theorem aligned (h : d.Fork i j k) (ready : d.Ready s)
    (ai : d.Acts s i) (off : ¬d.Acts s j) (ne : s ≠ some i) :
    Along (d.E j) (d.A i (d.H k (d.E s))) :=
  kernel (h.toExact.signal ready ai h.ik.symm h.wk).2 (h.alive j)
    (h.low ready off) (h.toExact.signalOff ready ai h.ik.symm h.wk ne)

theorem own (h : d.Fork i j k) (ai : d.Acts i i) (off : ¬d.Acts i j) :
    ¬Along (d.E j) (d.A i (d.H k (d.E i))) :=
  fun dep => h.toExact.signalOwn h.ready ai h.ik.symm h.wk
    (dep.kill (h.low h.ready off))

end Fork

structure Solo (d : Reader N) (s : I) (i j k : K) : Prop where
  ready : d.Ready s
  yes : d.Acts s i
  no : ¬d.Acts s k
  dark : ¬d.Acts s j

namespace Fork
variable {d : Reader N}

theorem anotherAct (h : d.Fork i j k) (off : ¬d.Acts s j) (no : ¬d.Acts s k) :
    d.Acts s i := by
  obtain ⟨l,a⟩ := someActive (d.C (d.U s))
  have all : ∀ i j k l : K, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
  rcases all i j k l h.ij h.ik h.jk with e|e|e
  · exact e ▸ a
  · exact False.elim (off (e ▸ a))
  · exact False.elim (no (e ▸ a))

theorem another (h : d.Fork i j k) (ready : d.Ready s) (dark : ¬d.Acts s j)
    (off : ¬d.Acts s k) : d.Solo s i j k :=
  ⟨ready,h.anotherAct dark off,off,dark⟩

theorem inactiveSelf (h : d.Fork i j k) (p : d.Solo s i j k) :
    d.v k (d.b k) = 0 := by
  by_contra n
  exact smul_ne_zero n (h.toExact.signal p.ready p.yes h.ik.symm h.wk).2
    (h.toExact.inactiveWide p.ready p.no h.wk h.wk _)

theorem split (h : d.Fork i j k) (p : d.Solo s i j k) :
    (i = 0 ∨ k = 0) ∧ d.U i ≠ d.U k := by
  constructor
  · by_cases i0 : i = 0
    · exact Or.inl i0
    right
    by_contra k0
    have e := h.inactiveSelf p
    rw [h.shared k k0 h.ke,← h.shared i i0 h.ie] at e
    exact h.flip.cross e
  intro e
  have n := (h.toExact.signal p.ready p.yes h.ik.symm h.wk).2
  rw [← e] at n
  exact n (h.toExact.shut p.ready p.no h.wk h.wi h.flip.cross _)

theorem omitted (h : d.Fork i j k) (p : d.Solo s i j k) :
    d.D s (d.c i) (d.E j) = 0 ∧ d.D s (d.c k) (d.E j) = 0 := by
  have z := h.inactiveSelf p
  have cut := h.split p
  have a := h.flip.low p.ready p.dark
  have b := h.low p.ready p.dark
  have pa := h.mixedPair p.ready (d.E j)
  have pb := h.inactivePair p.ready p.no (d.E j)
  rcases cut.1 with e|e
  · subst i
    have miss : d.U k ≠ d.U none := fun t => cut.2 (h.red.trans t.symm)
    have blank : d.D s (d.U none) (d.E j) = 0 := by
      rw [h.red] at a
      exact a
    have ck := h.toExact.chan k h.ke miss b blank
    rw [h.toExact.unchanged k h.ke s _ _ ck] at pb
    have q := h.toExact.chanRed (z := d.b k)
      (fun r => h.flip.cross (r.trans (by rw [h.shared k h.ik.symm h.ke] at z;exact z)))
    exact ⟨h.toExact.chanBack 0 (by decide) q pa pb,ck⟩
  subst k
  have miss : d.U i ≠ d.U none := fun t => cut.2 (t.trans h.red.symm)
  have blank : d.D s (d.U none) (d.E j) = 0 := by
    rw [h.red] at b
    exact b
  have ci := h.toExact.chan i h.ie miss a blank
  rw [h.toExact.unchanged i h.ie s _ _ ci] at pa
  have q := h.toExact.chanRed (z := d.b (some 0)) (fun r =>
    h.flip.cross (by rw [h.shared i h.ik h.ie,← r,z]))
  exact ⟨ci,h.toExact.chanBack 0 (by decide) q pb pa⟩

theorem displaced (h : d.Fork i j k) (p : d.Solo s i j k) (ne : s ≠ some i) :
    Along (d.E j) (d.E s) ∧ Along (d.E j) (d.A i (d.E j)) ∧
      Along (d.E j) (d.H k (d.E j)) := by
  obtain ⟨ci,ck⟩ := h.omitted p
  have one : d.D s (d.b i) (d.E j) = 0 := by
    rw [b,h.toExact.unchanged i h.ie s _ _ ci,← h.toExact.unchanged k h.ke s _ _ ck]
    obtain ⟨v,hv⟩ := cover h.wk (d.E j)
    rw [← hv]
    exact (h.one k).zero p.ready p.no v
  obtain ⟨r,t⟩ := h.collinear p.ready p.yes ne one ci ck
  have u := ((t.symm (nonzero h.wi (h.alive j))).trans (h.aligned p.ready p.yes p.dark ne)).pull h.wi
  exact ⟨r,t,u.trans ((r.symm p.ready.nonzero).map _)⟩

theorem soloOwn (h : d.Fork i j k) (p : d.Solo i i j k)
    (n : d.v i (d.b i) = 0) : Along (d.E j) (d.A i (d.E j)) := by
  have t := (d.response i ((h.mid i none i).2.2 rfl)).mpr p.yes
  change d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at t
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at t
  have hit : d.D i (d.B none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 := by
    by_cases i0 : i = 0
    · have off := h.toExact.shut p.ready p.no h.wk h.wi h.flip.cross
      have u : d.U i = d.U none := by rw [i0,h.red]
      rwa [← u,off,smul_zero,add_zero] at t
    rw [h.shared i i0 h.ie] at n
    rwa [n,zero_smul,add_zero] at t
  have dead := h.flip.mixedPair p.ready (d.E j)
  rw [h.toExact.unchanged k h.ke i _ _ (h.omitted p).2] at dead
  have edge := h.toExact.edgeZero p.ready i d.x
  have eq : d.A none d.x = d.E j := h.bottom.symm
  rw [eq] at edge
  exact kernel hit (h.alive j) dead edge

theorem commonFlag (h : d.Fork i j k) (one : Along (d.E j) (d.A i (d.E j)))
    (two : Along (d.E j) (d.A k (d.E j)))
    (flagged : Along (d.E j) (d.H k (d.E j))) : False := by
  have n := h.alive j
  have a : d.C (d.B j (d.B k d.y)) (d.E j) = 0 :=
    (two.symm (nonzero h.wk n)).kill ((h.one k).no j (diff h.jk))
  have b : d.C (d.B j (d.B k (d.b i))) (d.E j) = 0 :=
    ((one.trans (two.map _)).symm (nonzero h.wi (nonzero h.wk n))).kill
      ((h.wrong k i h.ik.symm).kept j)
  have c : d.C (d.B j (d.G k (d.b i))) (d.E j) = 0 :=
    ((one.trans (flagged.map _)).symm (nonzero h.wi (nonzeroPair h.toExact j k))).kill
      ((h.head i k).no j (diff h.ij.symm))
  rw [d.flag,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    b,zero_add] at c
  have zero : d.C (d.B j (d.U k)) (d.E j) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero h.cross t c
  have endFlag := (h.first j k).nz
  apply endFlag
  apply flagged.kill
  rw [d.flag,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    a,zero,smul_zero,add_zero]

theorem compareZero (h : d.Fork i j k) {p : V} {z : W N}
    (nz : d.C (d.c k) p ≠ 0) (a : d.C (d.B k z) p = 0)
    (b : d.C (d.B none z) p = 0) : d.q k z = 0 := by
  rw [h.change k h.ke,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,b,zero_add] at a
  exact Classical.byContradiction fun n => smul_ne_zero n nz a

theorem compareLive (h : d.Fork i j k) {p : V} {z : W N}
    (a : Pure (d.C (d.B k z) p) k) (b : d.C (d.B none z) p = 0) :
    d.q k z ≠ 0 ∧ Pure (d.C (d.c k) p) k := by
  rw [h.change k h.ke,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,b,zero_add] at a
  exact ⟨fun n => a.nz (by rw [n,zero_smul]),Pure.back rfl a⟩

theorem lateAct (h : d.Fork i j k) (late : k = 0) (l : K) :
    d.Acts k l ↔ d.Acts none l := by
  unfold Acts
  rw [late,h.red]

theorem zone (h : d.Fork i j k) (late : k = 0) (no : ¬d.Acts k k) :
    Injective (d.C (d.U k)) := by
  have got : ∃ p, Pure (d.C (d.U k) p) k := Classical.byContradiction fun t => no t
  obtain ⟨_,hp⟩ := got
  exact distinctImage (h.flip.redPure late) hp h.jk

theorem compareClean (h : d.Fork i j k) (tk : Along (d.E j) (d.E k))
    (tp : Along (d.E j) (d.E none)) (cut : d.C (d.c k) (d.E j) ≠ 0)
    {M : EndV} {z : W N} (good : d.Clean i M z)
    (wide : Injective M) (keep : Along (d.E j) (M (d.E j))) : d.q k z = 0 := by
  have n : d.E none ≠ 0 := h.start
  apply h.compareZero cut
  · exact ((keep.trans (tk.map M)).symm (nonzero wide (h.alive k))).kill
      (good.no k (diff h.ik.symm))
  exact ((keep.trans (tp.map M)).symm (nonzero wide n)).kill (good.no none (by simp))

theorem double (h : d.Fork i j k) (p : d.Solo none i j k) (late : k = 0) : False := by
  have off : ¬d.Acts k j := fun t => h.plain ((h.lateAct late j).mp t)
  have no : ¬d.Acts k k := fun t => p.no ((h.lateAct late k).mp t)
  have a := h.another h.flip.ready off no
  obtain ⟨tk,fix,flag⟩ := h.displaced a (diff h.ik.symm)
  have tp : Along (d.E j) (d.E none) := by rw [h.bottom]; exact Along.refl _
  have n := h.start
  have a : Pure (d.C (d.B k (d.G k d.y)) (d.E j)) k := by
    obtain ⟨_,e⟩ := (flag.trans (tk.map (d.H k))).map (d.C (d.B k (d.G k d.y)))
    exact Pure.back e (h.first k k)
  have b : d.C (d.B none (d.G k d.y)) (d.E j) = 0 :=
    ((flag.trans (tp.map _)).symm (nonzero (h.flagWide k) n)).kill (h.blankFirst k)
  have cut := (h.compareLive a b).2
  have one := h.flip.redPure late
  have hit := (tk.symm (h.alive k)).move (h.twiceLive j)
  have cmp := (thin h.sj hit (d.Y k)).map (d.H i)
  have test := (contrast cmp (h.tailOff j i k h.jk.symm) (h.tail j i k)).2
  have dep := (one.dep test).pull (h.zone late no)
  have f := dep.trans (((thin h.sj (h.alive j) (d.E k)).symm hit).map (d.H i))
  have vk := h.cross
  have z0 := h.compareClean tk tp cut.nz (h.one i) h.wi fix
  have vi : d.v i (d.b i) ≠ 0 := by
    have ne : i ≠ 0 := fun t => h.ik (t.trans late.symm)
    have w : d.v k (d.b i) = d.v none (d.b i) := by
      rw [late] at z0 ⊢
      exact h.toExact.eqRed z0
    rw [h.shared i ne h.ie,← w]
    exact vk
  have z := h.compareClean tk tp cut.nz (h.twice i)
    (h.wi.comp h.wi) (fix.trans (fix.map _))
  have g := h.compareClean tk tp cut.nz (h.head i i)
    (h.wi.comp (h.flagWide i)) (fix.trans (f.map _))
  rw [d.flag,map_add,map_smul,z,zero_add] at g
  have qu : d.q k (d.U i) = 0 := Classical.byContradiction fun t => smul_ne_zero vi t g
  have b : d.C (d.B none (d.b k)) (d.A k (d.E k)) = 0 :=
    (((tp.symm n).trans tk).map _).kill ((h.one k).no none (by simp))
  have ck := (h.compareLive (h.one k).own b).2
  have kill := ((fix.trans (tk.map _)).symm (nonzero h.wi (h.alive k))).trans tk
  have kill' := ((fix.trans (tp.map _)).symm (nonzero h.wi n)).trans tk
  have mixed : d.q k (d.B i (d.b k)) = 0 := h.compareZero ck.nz
    ((kill.map (d.A k)).kill ((h.wrong i k h.ik).kept k))
    ((kill'.map (d.A k)).kill ((h.wrong i k h.ik).kept none))
  have pure := (h.head k i).own
  have eq := ((tp.symm n).trans tk).map ((d.A k).comp (d.H i))
  have good := (h.compareLive pure (eq.kill ((h.head k i).no none (by simp)))).1
  exact good (by rw [d.flag,map_add,map_smul,mixed,qu,smul_zero,add_zero])

theorem shifted (h : d.Fork i j k) (late : k = 0)
    (p : d.Solo k k j i) : d.G i (d.b i) = d.B none (d.b i) := by
  have i0 : i ≠ 0 := by rw [← late];exact h.ik
  have v := h.flip.inactiveSelf p
  have w := v
  rw [h.shared i i0 h.ie] at w
  have visible := (h.toExact.signal p.ready p.yes h.ik h.wi).2
  have dead := h.toExact.shut p.ready p.no h.wi h.wk h.cross
  have z : d.U k = d.U none := by rw [late,h.red]
  rw [congrArg (d.D k) z] at dead
  have spot : ∃ t, d.D k (d.c i) t ≠ 0 := by
    obtain ⟨m,e⟩ := h.early i h.ie
    rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,dead,zero_add] at visible
    exact ⟨_,fun no => visible (by rw [no,smul_zero])⟩
  obtain ⟨t,nt⟩ := spot
  have no : d.D k (d.B none (d.b i)) t = 0 := by
    obtain ⟨q,rfl⟩ := cover h.wi t
    obtain ⟨r,rfl⟩ := cover (h.flagWide 2) q
    have e : d.D k (d.G none (d.b i)) (d.A i (d.H none r)) = 0 := by
      have a : d.D k (d.G none (d.b i)) (d.A i (d.H none (d.E k))) = 0 :=
        d.silence k ((h.mid i none k).2.1 h.ik.symm)
      have b : d.D k (d.G none (d.b i)) (d.A i (d.H none (d.Y k))) = 0 := by
        rw [← d.erase]
        exact Classical.byContradiction fun n => p.no ((d.response k (h.mid i none k).1).mp n)
      exact vanish (f := (d.D k (d.G none (d.b i))).comp ((d.A i).comp (d.H none)))
        p.ready.nonzero p.ready.free a b _
    rw [d.flag,w,zero_smul,add_zero] at e
    rw [h.lastH]
    exact e
  have zero := h.flip.inactivePair p.ready p.no t
  have qi : d.q i (d.b i) = 0 :=
    Classical.byContradiction fun n => nt (h.toExact.chanBack i h.ie n zero no)
  rw [d.flag,v,zero_smul,add_zero,h.change i h.ie,qi,zero_smul,add_zero]

theorem past (h : d.Fork i j k) (late : k = 0) (act : d.Acts i j) :
    d.A none (d.E k) ≠ 0 := by
  intro dead
  rw [← h.lastA,← h.j2] at dead
  have b : d.A j (d.A k (d.E i)) = 0 := by rw [late];exact h.toExact.failsRed h.ij h.j2 act
  have dep := kernel (h.twiceLive j) (nonzero h.wk (h.alive i)) b dead
  have f : Along (d.E i) d.x := dep.pull h.wk
  exact h.alive j (f.kill (h.toExact.fails h.ij h.sj act))

theorem apartRed (h : d.Fork i j k) (p : d.Solo none k j i)
    (r : d.Solo k k j i) : ¬ Along (d.E j) (d.E k) := by
  intro t
  have a := h.flip.aligned p.ready p.yes p.dark (by simp)
  have link := (show Along (d.E j) (d.E none) from by rw [h.bottom]; exact Along.refl _)
  exact h.flip.own r.yes r.dark (a.trans ((((link.symm h.start).trans t).map (d.H i)).map _))

theorem odd (h : d.Fork i j k) (p : d.Solo none k j i)
    (r : d.Solo k k j i) (late : k = 0) (act : d.Acts i j) : False := by
  have flag := (h.flip.displaced p (by simp)).2.2
  have t := h.past late act
  have a : Along (d.E j) (d.A none (d.E k)) := by
    rw [← h.lastA,← h.j2]
    exact thin h.sj (h.alive j) _
  have f : ¬Along (d.A i (d.A none (d.E k))) (d.A i (d.H i (d.E k))) := by
    intro dep
    have link := ((flag.symm (nonzeroPair h.toExact j i)).trans a).trans (dep.pull h.wi)
    exact h.apartRed p r (link.pull (h.flagWide i))
  have same := h.shifted late r
  have zero := (h.head i i).no k (diff h.ik.symm)
  rw [same,LinearMap.comp_apply] at zero
  have gone := vanish (nonzero h.wi t) f (h.edge i k).1 zero
  have liveScore := (h.head i i).yes k
  rw [same] at liveScore
  have m := (h.edge i k).2
  have inj : Injective (d.C (d.U k)) := by
    have got : ∃ t, Pure (d.C (d.U k) t) i := Classical.byContradiction fun z => r.no z
    obtain ⟨_,u⟩ := got
    exact distinctImage (h.flip.redPure late) u h.ij.symm
  have y : d.A none (d.Y k) ≠ 0 := by
    rw [← h.lastA]
    exact live ((h.one 2).yes k).nz
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,gone,zero_add] at m
  have v : d.v k (d.B none (d.b i)) = 0 :=
    Classical.byContradiction fun n => smul_ne_zero n (nonzero inj (nonzero h.wi y)) m
  rw [d.flag,v,zero_smul,add_zero] at liveScore
  exact liveScore.nz (gone _)

theorem justRed (h : d.Fork i j k) (late : k = 0)
    (p : d.Solo none k j i) : False := by
  have r : d.Solo k k j i :=
    ⟨h.flip.ready,(h.lateAct late k).mpr p.yes,
      fun a => p.no ((h.lateAct late i).mp a),fun a => p.dark ((h.lateAct late j).mp a)⟩
  have dark : ¬d.Acts i j := fun act => h.odd p r late act
  obtain ⟨_,fix,flag⟩ := h.flip.displaced p (by simp)
  by_cases a : d.Acts i k
  · have line := h.flip.aligned h.ready a dark (diff h.ik)
    have link := ((fix.trans (flag.map (d.A k))).symm
      (nonzero h.wk (nonzeroPair h.toExact j i))).trans line
    have rel := (link.pull h.wk).pull (h.flagWide i)
    have one : Along (d.E j) (d.A none (d.E i)) := by
      rw [← h.lastA,← h.j2]
      exact thin h.sj (h.alive j) _
    have n : d.A none (d.E i) ≠ 0 := by
      rw [← h.lastA,← h.j2]
      exact (rel.symm (h.alive i)).move (h.twiceLive j)
    have same := h.shifted late r
    have own := (h.head i i).own
    rw [same] at own
    exact own.nz ((((one.symm n).trans (flag.trans (rel.map (d.H i)))).map
      (d.A i)).kill (h.edge i i).1)
  exact h.flip.commonFlag fix (h.soloOwn (h.another h.ready dark a)
    (h.flip.inactiveSelf p)) flag

theorem impossible (h : d.Fork i j k) (late : k = 0) : False := by
  have ready := h.toExact.blankReady
  by_cases a : d.Acts none i
  · by_cases b : d.Acts none k
    · have off : ¬d.Acts k j := fun t => h.plain ((h.lateAct late j).mp t)
      have m := h.aligned ready a h.plain (by simp)
      have n := h.aligned h.flip.ready ((h.lateAct late i).mpr a) off (diff h.ik.symm)
      have line := (((m.symm (nonzero h.wi (nonzero (h.flagWide k) h.start))).trans n).pull
        h.wi).pull (h.flagWide k)
      have f := h.flip.aligned ready b h.plain (by simp)
      exact h.flip.own ((h.lateAct late k).mpr b) off (f.trans ((line.map (d.H i)).map _))
    exact h.double ⟨ready,a,b,h.plain⟩ late
  exact h.justRed late (h.flip.another ready h.plain a)

end Fork

theorem Exact.finish (h : d.Exact) : False := by
  by_cases a : d.Wide 0
  · by_cases b : d.Wide 1
    · exact Fork.impossible (i := 1) (j := 2) (k := 0)
        ⟨h,b,h.small,a,by decide,by decide,by decide,rfl⟩ rfl
    exact Twin.impossible (i := 1) (j := 2) (k := 0)
      ⟨h,b,h.small,a,by decide,by decide,by decide,rfl⟩
  by_cases b : d.Wide 1
  · exact Twin.impossible (i := 0) (j := 2) (k := 1)
      ⟨h,a,h.small,b,by decide,by decide,by decide,rfl⟩
  exact missThird (h.base a) (h.base b) (by decide) (by decide : (0 : K) ≠ 2)
    (by decide) ⟨_,h.base h.small⟩

end Reader

def FC (i : I) : L := (i,false)
def GC (i : I) : L := (i,true)
def DC : L := (none,false)
def UC : L := (none,true)

def legal (w : List L) :=
  (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3

def good (w : List L) (k : K) := ∀ e ∈ w, e.2 = true ∨ e.1 = some k

def run {E : Type} [AddCommGroup E] [Module ℚ E] (A : L → E →ₗ[ℚ] E)
    (x : E) (w : List L) := w.foldl (fun t e => A e t) x

def Check (A : L → EndV) (B : L → EndW N) (x : V) (y : W N) (C : Output N) :=
  ∀ w, legal w → ∀ k, C (run B y w.reverse) (run A x w) k ≠ 0 ↔ good w k

section FiniteTests

variable {A : L → EndV} {B : L → EndW N} {x : V} {y : W N} {C : Output N}

theorem Check.yes (h : Check A B x y C) (w : List L) (hw : legal w) (i : K)
    (test : ∀ k, good w k ↔ i = k) : Pure (C (run B y w.reverse) (run A x w)) i :=
  fun k => (h w hw k).trans (test k)

theorem Check.no (h : Check A B x y C) (w : List L) (hw : legal w)
    (test : ∀ k, ¬good w k) : C (run B y w.reverse) (run A x w) = 0 := by
  funext k
  exact Classical.byContradiction fun n => test k ((h w hw k).mp n)

end FiniteTests



namespace Reader

def left (d : Reader N) : L → EndV
  | (s,false) => d.A s
  | (s,true) => d.H s

def right (d : Reader N) : L → EndW N
  | (s,false) => d.B s
  | (s,true) => d.G s

variable {d : Reader N}

theorem oneTests (h : Check d.left d.right d.x d.y d.C) (i : K) :
    d.Clean i (d.A i) (d.b i) := by
  refine ⟨fun s => ?_,?_,fun s si => ?_⟩
  · exact h.yes [GC s,FC i] (by cases s <;> simp [legal,FC,GC]) i
      (by simp [good,FC,GC])
  · exact h.yes [FC i,FC i] (by simp [legal,FC]) i (by simp [good,FC])
  · apply h.no [FC s,FC i] (by cases s <;> simp [legal,FC])
    intro k t
    have ts : s = some k := by simpa [FC] using t (FC s) (by simp)
    have ti : i = k := by simpa [FC] using t (FC i) (by simp)
    exact si (ts.trans (congrArg some ti.symm))

theorem twiceTests (h : Check d.left d.right d.x d.y d.C) (i : K) :
    d.Clean i ((d.A i).comp (d.A i)) (d.B i (d.b i)) := by
  refine ⟨fun s => ?_,?_,fun s si => ?_⟩
  · exact h.yes [GC s,FC i,FC i] (by cases s <;> simp [legal,FC,GC]) i
      (by simp [good,FC,GC])
  · exact h.yes [FC i,FC i,FC i] (by simp [legal,FC]) i (by simp [good,FC])
  · apply h.no [FC s,FC i,FC i] (by cases s <;> simp [legal,FC])
    intro k t
    have ts : s = some k := by simpa [FC] using t (FC s) (by simp)
    have ti : i = k := by simpa [FC] using t (FC i) (by simp)
    exact si (ts.trans (congrArg some ti.symm))

theorem headTests (h : Check d.left d.right d.x d.y d.C) (i l : K) :
    d.Clean i ((d.A i).comp (d.H l)) (d.G l (d.b i)) := by
  refine ⟨fun s => ?_,?_,fun s si => ?_⟩
  · exact h.yes [GC s,GC l,FC i] (by cases s <;> simp [legal,FC,GC]) i
      (by simp [good,FC,GC])
  · exact h.yes [FC i,GC l,FC i] (by simp [legal,FC,GC]) i (by simp [good,FC,GC])
  · apply h.no [FC s,GC l,FC i] (by cases s <;> simp [legal,FC,GC])
    intro k t
    have ts : s = some k := by simpa [FC] using t (FC s) (by simp)
    have ti : i = k := by simpa [FC] using t (FC i) (by simp)
    exact si (ts.trans (congrArg some ti.symm))

theorem missed (h : Check d.left d.right d.x d.y d.C) (li : l ≠ i) :
    d.Mixed ((d.A i).comp (d.A l)) (d.B l (d.b i)) := by
  refine ⟨fun s => ?_,fun s => ?_⟩
  · apply h.no [FC s,FC l,FC i] (by cases s <;> simp [legal,FC])
    intro k t
    have a : l = k := by simpa [FC] using t (FC l) (by simp)
    have b : i = k := by simpa [FC] using t (FC i) (by simp)
    exact li (a.trans b.symm)
  · apply h.no [GC s,FC l,FC i] (by cases s <;> simp [legal,GC,FC])
    intro k t
    have a : l = k := by simpa [FC] using t (FC l) (by simp)
    have b : i = k := by simpa [FC] using t (FC i) (by simp)
    exact li (a.trans b.symm)


theorem ofTests (h : Check d.left d.right d.x d.y d.C)
    (late : ∀ s, s = none ∨ s = some 0 → ∀ z, d.H s z = d.A s z + d.r s z • d.a)
    (lastA : d.A (some 2) = d.A none)
    (lastH : d.H (some 2) = d.H none)

    (red : d.U (some 0) = d.U none)
    (shared : ∀ i : K, i ≠ 0 → i ≠ 2 → d.v i = d.v none)
    (redRow : ∃ h : ℚ, ∀ z, d.v (some 0) z = d.v none z + h * d.q 0 z)
    (early : ∀ i : K, i ≠ 2 → ∃ h : ℚ, d.U i = d.U none + h • d.c i)
    (change : ∀ i : K, i ≠ 2 → ∀ z, d.B i z = d.B none z + d.q i z • d.c i)
    (small : ¬Injective (d.A none))
    (shape : ∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ), ∀ z, d.A i z = d.A none z + b z • a) :
    d.Exact where
  late := late
  lastA := lastA
  lastH := lastH
  red := red
  shared := shared
  redRow := redRow
  early := early
  change := change
  small := by unfold Wide; rw [lastA]; exact small
  shape := by rw [lastA]; exact shape
  blankFirst l := h.no [FC none,GC l] (by simp [legal,FC,GC]) (by simp [good,FC,GC])
  endBlank s :=
    ⟨h.no [FC s,FC none] (by simp [legal,FC]) (by simp [good,FC]),
     h.no [GC s,FC none] (by simp [legal,FC,GC]) (by simp [good,FC,GC])⟩
  single i := h.yes [FC i] (by simp [legal,FC]) i (by simp [good,FC])
  first s l := h.yes [FC s,GC l] (by cases l <;> simp [legal,FC,GC]) s
    (by simp [good,FC,GC])
  one := oneTests h
  head := headTests h
  twice := twiceTests h
  wrong _ _ ne := missed h ne
  mid i l s := by
    refine ⟨?_,fun si => ?_,fun si => ?_⟩
    · exact h.yes [GC s,GC l,FC i] (by cases l <;> simp [legal,FC,GC]) i
        (by simp [good,FC,GC])
    · apply h.no [FC s,GC l,FC i] (by cases l <;> simp [legal,FC,GC])
      intro k t
      simp [good,FC,GC] at t
      exact si (t.1.trans t.2.symm)
    · subst s
      exact h.yes [FC i,GC l,FC i] (by cases l <;> simp [legal,FC,GC]) i
        (by simp [good,FC,GC])
  tail i l s := h.yes [GC s,FC i,GC l] (by cases l <;> simp [legal,FC,GC]) i
    (by simp [good,FC,GC])
  tailOff i l s si := by
    apply h.no [FC s,FC i,GC l] (by cases l <;> simp [legal,FC,GC])
    intro k t
    simp [good,FC,GC] at t
    exact si (t.1.trans t.2.symm)
  blankTail i l := by
    exact ⟨h.yes [GC none,FC i,GC l] (by simp [legal,GC,FC]) i (by simp [good,GC,FC]),
      h.no [FC none,FC i,GC l] (by simp [legal,FC,GC]) (by simp [good,FC,GC])⟩
  edge i s := by
    exact ⟨h.no [FC s,FC none,FC i] (by simp [legal,FC]) (by simp [good,FC]),
      h.no [GC s,FC none,FC i] (by simp [legal,FC,GC]) (by simp [good,FC,GC])⟩

end Reader

abbrev Y (n : ℕ) := Fin n → ℚ
def liftZ {n : ℕ} (x : Z n) : Y n := fun i => x i

variable {n : ℕ}

def action (T : Mat n) : Y n →ₗ[ℚ] Y n where
  toFun x i := ∑ j, (T i j : ℚ) * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def dot (b : Z n) : Y n →ₗ[ℚ] ℚ where
  toFun x := ∑ j, (b j : ℚ) * x j
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def form (C : K → Fin 2 → Z N) (y : W N) : V →ₗ[ℚ] X where
  toFun x k := ∑ i, ∑ j, (C k i j : ℚ) * x i * y j
  map_add' x z := by
    funext k
    simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def output (C : K → Fin 2 → Z N) : Output N where
  toFun := form C
  map_add' y z := by
    apply LinearMap.ext
    intro x
    funext k
    simp only [LinearMap.add_apply,form,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' b y := by
    apply LinearMap.ext
    intro x
    funext k
    simp only [LinearMap.smul_apply,form,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem update {R T : Mat n} {u b : Z n}
    (h : ∀ i j, T i j = R i j + u i * b j) (z : Y n) :
    action T z = action R z + dot b z • liftZ u := by
  funext i
  change (∑ j, (T i j : ℚ) * z j) =
    (∑ j, (R i j : ℚ) * z j) + (∑ j, (b j : ℚ) * z j) * (u i : ℚ)
  simp only [h,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

def fit := fun (n : ℕ) (A : L → Mat n) (r p : Fin 3 → ℕ) =>
  ∃ u v : Z n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → Z n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

def rawRun (A : L → Mat n) (x : Z n) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem mapRun (A : L → Mat n) (x : Z n) (w : List L) :
    run (fun e => action (A e)) (liftZ x) w = liftZ (rawRun A x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    let z : Z n := fun i => ∑ j, A a i j * x j
    have e : action (A a) (liftZ x) = liftZ z := by
      funext i
      change (∑ j, (A a i j : ℚ) * (x j : ℚ)) = ((∑ j, A a i j * x j : ℤ) : ℚ)
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => (Int.cast_mul _ _).symm
    change run (fun e => action (A e)) (action (A a) (liftZ x)) w = liftZ (rawRun A z w)
    rw [e,ih]


theorem transferTests {A : L → Mat 2} {B : L → Mat N} {x : Z 2} {y : Z N}
    {C : K → Fin 2 → Z N}
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) :
    Check (fun e => action (A e)) (fun e => action (B e)) (liftZ x) (liftZ y) (output C) := by
  intro w hw k
  rw [mapRun,mapRun]
  have pass := ok w hw.1 hw.2 k
  have eq : output C (liftZ (rawRun B y w.reverse)) (liftZ (rawRun A x w)) k =
      ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j : ℤ) : ℚ) := by
    simp only [output,form,LinearMap.coe_mk,AddHom.coe_mk,liftZ,Int.cast_sum,Int.cast_mul]
  rw [eq,Int.cast_ne_zero]
  exact pass




theorem fitLeft {A : L → Mat 2} {r p : K → ℕ} (a : fit 2 A r p)
    (lastZ : p 2 = 0) (two : r 2 = 0) (late : r 0 ≤ p 0)
    (one : ∀ i, r i ≤ 1) :
    ∃ (u : V) (w : I → V →ₗ[ℚ] ℚ),
      (∀ i, i = none ∨ i = some 0 → ∀ z, action (A (GC i)) z = action (A (FC i)) z + w i z • u) ∧
      action (A (FC (some 2))) = action (A DC) ∧
      action (A (GC (some 2))) = action (A UC) ∧
      (∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ),
        ∀ z, action (A (FC i)) z = action (A DC) z + b z • a) := by
  obtain ⟨u,v,sw,ch⟩ := a
  have high (i : I) :
      ∃ f : V →ₗ[ℚ] ℚ, i = none ∨ i = some 0 → ∀ z,
        action (A (GC i)) z = action (A (FC i)) z + f z • liftZ u := by
    cases i with
    | none => exact ⟨dot v,fun _ => update sw⟩
    | some i =>
      by_cases e : i = 0
      · subst i
        obtain ⟨a,b,t,col⟩ := ch 0
        refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < p 0 then t k * b k j else 0),?_⟩
        intro _
        apply update
        intro m n
        have neg (k : Fin 2) : ¬(p 0 ≤ k.val ∧ k.val < r 0) := by omega
        simpa [FC,GC,neg] using (col m n).2
      refine ⟨0,?_⟩
      simp [e]
  obtain ⟨w,wh⟩ := Classical.axiomOfChoice high
  obtain ⟨a,b,t,col⟩ := ch 2
  have ea : A (FC (some 2)) = A DC := by
    funext m n
    simpa [FC,DC,two] using (col m n).1
  have eb : A (GC (some 2)) = A UC := by
    funext m n
    have f : A (GC (some 2)) m n = A (FC (some 2)) m n + u m * v n := by
      simpa [FC,GC,lastZ,two] using (col m n).2
    rw [f,ea]
    exact (sw m n).symm
  refine ⟨liftZ u,w,wh,congrArg action ea,congrArg action eb,?_⟩
  intro i
  obtain ⟨a,b,t,col⟩ := ch i
  by_cases z : r i = 0
  · refine ⟨liftZ 0,dot (b 0),?_⟩
    apply update
    intro m n
    simpa [FC,DC,z] using (col m n).1
  have o : r i = 1 := by
    have := one i
    omega
  refine ⟨liftZ (a 0),dot (b 0),?_⟩
  apply update
  intro m n
  simpa [FC,DC,o,Fin.sum_univ_two] using (col m n).1

theorem fitRight {B : L → Mat N} {s t : K → ℕ} (b : fit N B s t)
    (one : ∀ i, i ≠ 2 → s i = 1) (right : t 0 = 1) (second : t 1 = 0) :
    ∃ (U : I → W N) (v : I → W N →ₗ[ℚ] ℚ) (c : K → W N) (q : K → W N →ₗ[ℚ] ℚ),
      (∀ i z, action (B (GC i)) z = action (B (FC i)) z + v i z • U i) ∧
      U (some 0) = U none ∧
      (∀ i : K, i ≠ 0 → i ≠ 2 → v i = v none) ∧
      (∃ h : ℚ, ∀ z, v (some 0) z = v none z + h * q 0 z) ∧
      (∀ i : K, i ≠ 2 → ∃ h : ℚ, U i = U none + h • c i) ∧
      (∀ i : K, i ≠ 2 → ∀ z, action (B (FC i)) z = action (B DC) z + q i z • c i) := by
  obtain ⟨u,v,sw,ch⟩ := b
  obtain ⟨a,cha⟩ := Classical.axiomOfChoice ch
  obtain ⟨b,chb⟩ := Classical.axiomOfChoice cha
  obtain ⟨h,col⟩ := Classical.axiomOfChoice chb
  let U : I → W N
    | none => liftZ u
    | some i => liftZ (fun m => u m + ∑ k : Fin 2,
        if t i ≤ k.val ∧ k.val < s i then h i k * a i k m else 0)
  let f : I → W N →ₗ[ℚ] ℚ
    | none => dot v
    | some i => dot (fun n => v n + ∑ k : Fin 2,
        if k.val < t i then h i k * b i k n else 0)
  refine ⟨U,f,fun i => liftZ (a i 0),fun i => dot (b i 0),?_,?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact update sw
    exact update (fun m n => (col i m n).2)
  · simp [U,right,one 0 (by decide),Fin.sum_univ_two]
  · intro i i0 i2
    have mid : ∀ i : K, i ≠ 0 → i ≠ 2 → i = 1 := by decide
    have eq : i = 1 := mid i i0 i2
    subst i
    simp [f,second]
  · refine ⟨(h 0 0 : ℚ),?_⟩
    intro z
    simp [f,right,Fin.sum_univ_two,dot,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  · intro i i2
    by_cases i0 : i = 0
    · subst i
      exact ⟨0,by simp [U,right,one 0 i2,Fin.sum_univ_two]⟩
    have mid : ∀ i : K, i ≠ 0 → i ≠ 2 → i = 1 := by decide
    have eq : i = 1 := mid i i0 i2
    subst i
    refine ⟨(h 1 0 : ℚ),?_⟩
    funext m
    simp [U,second,one 1 i2,Fin.sum_univ_two,liftZ]
  · intro i i2
    apply update
    intro m n
    simpa [FC,DC,one i i2,Fin.sum_univ_two] using (col i m n).1


theorem singular {T : Mat 2} (det : T 0 0 * T 1 1 = T 0 1 * T 1 0) :
    ¬Injective (action T) := by
  intro inj
  have q : (T 0 0 : ℚ) * T 1 1 = (T 0 1 : ℚ) * T 1 0 := by exact_mod_cast det
  have a : (![T 0 1, -(T 0 0 : ℚ)] : V) = 0 := by
    apply inj
    funext i
    fin_cases i <;> simp [action,Fin.sum_univ_two] <;> nlinarith
  have b : (![T 1 1, -(T 1 0 : ℚ)] : V) = 0 := by
    apply inj
    funext i
    fin_cases i <;> simp [action,Fin.sum_univ_two] <;> nlinarith
  have c := congrFun a 1
  have e := congrFun b 1
  change -(T 0 0 : ℚ) = 0 at c
  change -(T 1 0 : ℚ) = 0 at e
  have z : (![1,0] : V) = 0 := by
    apply inj
    funext i
    fin_cases i <;> simp [action,Fin.sum_univ_two,neg_eq_zero.mp c,neg_eq_zero.mp e]
  exact one_ne_zero (show (1 : ℚ) = 0 from congrFun z 0)

theorem coordinate {A : L → Mat 2} {B : L → Mat N} {x : Z 2} {y : Z N}
    {C : K → Fin 2 → Z N} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit N B s t)
    (lastZ : p 2 = 0) (two : r 2 = 0) (late : r 0 ≤ p 0)
    (low : ∀ i, r i ≤ 1) (one : ∀ i, i ≠ 2 → s i = 1) (right : t 0 = 1) (second : t 1 = 0)
    (det : A DC 0 0 * A DC 1 1 = A DC 0 1 * A DC 1 0)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,w,hw,fa,fh,sh⟩ := fitLeft a lastZ two late low
  obtain ⟨U,v,c,q,hv,fu,sf,rwq,early,ch⟩ := fitRight b one right second
  let d : Reader N :=
    ⟨fun i => action (A (FC i)),fun i => action (A (GC i)),fun i => action (B (FC i)),
      U,v,c,q,u,w,liftZ x,liftZ y,output C⟩
  have ea : d.left = (fun e => action (A e)) := by
    funext e
    rcases e with ⟨i,_|_⟩ <;> rfl
  have eb : d.right = (fun e => action (B e)) := by
    funext e
    rcases e with ⟨i,_|_⟩
    · rfl
    · apply LinearMap.ext
      intro z
      exact (hv i z).symm
  have h : Check d.left d.right d.x d.y d.C := by
    rw [ea,eb]
    exact transferTests (x := x) (y := y) (C := C) ok
  exact (Reader.ofTests h hw fa fh fu sf rwq early ch (singular det) sh).finish

end NarrowBlank

set_option maxHeartbeats 3200000 in
theorem OG.S06b8978fae96fa1d6750071e7ed2c160 : let V := fun n : ℕ => Fin n → ℤ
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
  A (none, true) ≠ A (none, false) ∧ B (none, true) ≠ B (none, false) ∧
  A (none,false) 0 0 * A (none,false) 1 1 = A (none,false) 0 1 * A (none,false) 1 0 ∧
  fit 2 A ![1,1,0] ![1,1,0] ∧
  fit 4 B ![1,1,2] ![1,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M L fit run
  rintro ⟨A,B,x,y,C,_,_,det,ha,hb,test⟩
  apply NarrowBlank.coordinate (x := x) (y := y) (C := C) ha hb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact det
  · exact test
