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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp

namespace SoloBlank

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
  late : ∀ s z, d.H s z = d.A s z + d.r s z • d.a
  lastA : d.A (some 2) = d.A none
  lastH : d.H (some 2) = d.H none
  firstU : ∀ i : K, i ≠ 2 → d.U i = d.U none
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


theorem Exact.flagWide (h : d.Exact) (l : I) : Injective (d.H l) := by
  by_contra fail
  have dep (s i : K) :
      Along (d.A i (d.H l (d.E s))) (d.A i (d.H l (d.Y s))) :=
    (thin fail (nonzeroPair h s l) _).map _
  have bad {s i : K} (si : s ≠ i) :=
    contrast (dep s i) ((h.mid i l s).2.1 si) (h.mid i l s).1
  have one := bad (by decide : (1 : K) ≠ 0)
  have two := bad (by decide : (1 : K) ≠ 2)
  have other := (bad (by decide : (0 : K) ≠ 1)).2
  have act := missThird one.2 two.2 (by decide) (by decide : (0 : K) ≠ 1) (by decide)
  rw [h.firstU 0 (by decide),← h.firstU 1 (by decide)] at other
  exact act ⟨_,other⟩

theorem Exact.offAxis (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (ns : d.E s ≠ 0) : Pure (d.C (d.U s) (d.E i)) i := by
  by_cases z : d.A i (d.E s) = 0
  · have nz : d.A i d.a ≠ 0 := by
      intro e
      exact live ((h.one i).yes s).nz (by rw [Y,h.late,map_add,map_smul,e,smul_zero,add_zero]; exact z)
    have flag := nonzero (h.flagWide i) ns
    rw [h.late,z,zero_add] at flag
    have r : d.r i (d.E s) ≠ 0 := fun e => flag (by rw [e,zero_smul])
    have n : d.A i (d.H i (d.E s)) ≠ 0 := by
      rw [h.late,z,zero_add,map_smul]
      exact smul_ne_zero r nz
    have a := (contrast (thin si n (d.H i (d.Y s))) ((h.head i i).no s ne)
      ((h.head i i).yes s)).2
    obtain ⟨_,e⟩ := (thin si (h.alive i) (d.H i (d.E s))).map (d.C (d.U s))
    exact Pure.back e a
  have a := (contrast (thin si z (d.Y s)) ((h.one i).no s ne)
    ((h.one i).yes s)).2
  obtain ⟨_,e⟩ := (thin si (h.alive i) (d.E s)).map (d.C (d.U s))
  exact Pure.back e a

theorem Exact.apart (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (ij : i ≠ j) : ¬Along (d.E i) (d.E j) := by
  obtain ⟨k,ik,jk⟩ := last i j
  have a := h.offAxis si (diff ik.symm) (h.alive k)
  have b := h.offAxis sj (diff jk.symm) (h.alive k)
  exact fun dep => a.apart b ij (dep.map _)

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

theorem Exact.thinReady (h : d.Exact) (si : ¬d.Wide i) : d.Ready i := by
  by_cases e : i = 2
  · subst i
    exact h.lastReady
  obtain ⟨l,act⟩ := someActive (d.C (d.U i))
  refine ⟨h.alive i,h.free act ?_⟩
  intro eq
  have t := h.offAxis si (s := none) (by simp) h.start
  have same := Option.some.inj eq
  subst l
  rw [← h.firstU i e] at t
  exact act ⟨_,t⟩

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
  by_cases a : i = 2
  · subst i
    exact h.lastReady.free dep
  by_cases b : j = 2
  · subst j
    exact h.lastReady.free back
  obtain ⟨l,act⟩ := someActive (d.C (d.U i))
  have il : i = l := Classical.byContradiction fun t => h.free act (diff t) dep
  subst l
  have act' : d.Acts j i := by
    change Active (d.C (d.U j)) i
    rw [h.firstU j b,← h.firstU i a]
    exact act
  exact h.free act' (diff ij.symm) back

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
  have no := vanish (f := (d.A i).comp (d.A j)) (h.alive i) (h.thinReady si).free a b p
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

theorem Exact.outside (h : d.Exact) (si : ¬d.Wide i) : ¬Along (d.E i) d.a := by
  rintro ⟨r,e⟩
  have all (z : V) : Along (d.E i) (d.H i z) := by
    obtain ⟨m,eq⟩ := thin si (h.alive i) z
    exact ⟨m+d.r i z*r,by rw [h.late,e,eq,add_smul,mul_smul];rfl⟩
  have every (z : V) : Along (d.E i) z := by
    obtain ⟨v,rfl⟩ := cover (h.flagWide i) z
    exact all v
  let p : V := ![1,0]
  have np : p ≠ 0 := fun e => one_ne_zero (show (1 : ℚ) = 0 from congrFun e 0)
  obtain ⟨a,eq⟩ := ((every p).symm np).trans (every (![0,1] : V))
  have t := congrFun eq 1
  change (1 : ℚ) = a • (0 : ℚ) at t
  exact one_ne_zero (t.trans (smul_zero _))

theorem Exact.unfixed (h : d.Exact) (si : ¬d.Wide i)
    (kill : d.A j (d.E i) = 0) : ¬Along (d.E i) (d.H j (d.E i)) := by
  intro dep
  have e : Along d.a (d.H j (d.E i)) := ⟨d.r j (d.E i),by rw [h.late,kill,zero_add]⟩
  exact h.outside si (dep.trans (e.symm (nonzeroPair h i j)))

theorem Exact.inactiveWide (h : d.Exact) (ready : d.Ready s) (off : ¬d.Acts s i)
    (wi : d.Wide i) (wj : d.Wide j) (z : V) :
    d.v j (d.b i) • d.D s (d.U j) z = 0 := by
  obtain ⟨p,rfl⟩ := cover wi z
  obtain ⟨q,rfl⟩ := cover wj p
  exact h.inactive ready off j q

theorem Exact.notParallel (h : d.Exact) (wi : d.Wide i) (wj : d.Wide j)
    (ai : d.Acts j i) (bi : d.Acts k i) (ak : d.Acts k k) (aj : d.Acts j k)
    (rj : d.Ready j) (rk : d.Ready k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬Along (d.E j) (d.E k) := by
  intro same
  have p := nonzero wi (nonzeroPair h j j)
  have noK := h.signalOff rk bi ij.symm wj (diff ik.symm)
  have noJ := h.signalOff rj ai ij.symm wj (diff ij.symm)
  have dep := kernel (h.signal rj ai ij.symm wj).2 p noJ
    (h.signalOff rj aj jk wj (diff jk))
  have transfer := ((same.symm (h.alive k)).map (d.H j)).map (d.A i)
  exact h.signalOwn rk ak jk wj
    (((transfer.trans dep).trans ((same.map (d.H j)).map _)).kill noK)

theorem Exact.edgeZero (h : d.Exact) (ready : d.Ready k) (i : K) (z : V) :
    d.D k (d.B none (d.b i)) (d.A i (d.A none z)) = 0 := by
  let f := (d.D k (d.B none (d.b i))).comp ((d.A i).comp (d.A none))
  have a : f (d.E k) = 0 := d.silence k (h.edge i k).1
  have b : d.D k (d.B none (d.b i)) (d.A i (d.A none (d.Y k))) = 0 := by
    rw [← d.erase]
    exact d.silence k (h.edge i k).2
  exact vanish (f := f) ready.nonzero ready.free a b z

theorem Exact.blankKill (h : d.Exact) (w : d.Wide 2)
    (ready : d.Ready k) (wi : d.Wide i) (z : V) :
    d.D k (d.B none (d.b i)) z = 0 := by
  have wide : Injective (d.A none) := by rw [← h.lastA];exact w
  obtain ⟨p,rfl⟩ := cover wi z
  obtain ⟨q,rfl⟩ := cover wide p
  exact h.edgeZero ready i q

theorem Exact.blankMix (h : d.Exact) (w : d.Wide 2)
    (ready : d.Ready k) (wi : d.Wide i) (z : V) :
    d.D k (d.G none (d.b i)) z = d.v none (d.b i) • d.D k (d.U none) z := by
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    h.blankKill w ready wi,zero_add]

theorem Exact.beam (h : d.Exact) (w : d.Wide 2) (ready : d.Ready k)
    (wi : d.Wide i) (ai : d.Acts k i) :
    d.v none (d.b i) ≠ 0 ∧ d.D k (d.U none) (d.A i (d.H none (d.Y k))) ≠ 0 := by
  have n := (d.response k (h.mid i none k).1).mpr ai
  rw [d.erase,h.blankMix w ready wi] at n
  exact ⟨fun t => n (by rw [t,zero_smul]),fun t => n (by rw [t,smul_zero])⟩

theorem Exact.dark (h : d.Exact) (w : d.Wide 2) (ready : d.Ready k)
    (wi : d.Wide i) (ai : d.Acts k i) (ki : k ≠ i) :
    d.D k (d.U none) (d.A i (d.H none (d.E k))) = 0 := by
  have n : d.D k (d.G none (d.b i)) (d.A i (d.H none (d.E k))) = 0 :=
    d.silence k ((h.mid i none k).2.1 ki)
  rw [h.blankMix w ready wi] at n
  exact Classical.byContradiction fun t => smul_ne_zero (h.beam w ready wi ai).1 t n

theorem Exact.full (h : d.Exact) (w : d.Wide 2) (wi : d.Wide i)
    (wj : d.Wide j) (wk : d.Wide k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    d.v j (d.b i) ≠ 0 := by
  intro e
  have off := h.atCorner ij.symm wi wj e
  have aj : d.Acts i j := fun ⟨p,hp⟩ => hp.on (off j ij p)
  have ready := h.twoReady wj ij
  have kill := h.dark w ready wj aj ij
  have small : ¬Injective (d.D i (d.U none)) := by
    intro keep
    exact nonzero keep (nonzero wj (nonzeroPair h i none)) kill
  have nz := (h.beam w ready wj aj).2
  have dep := thin small nz (d.A k (d.H none (d.Y i)))
  let v := d.C (d.G i (d.G none (d.b j))) (d.A j (d.H none (d.Y i)))
  let u := d.C (d.G i (d.G none (d.b k))) (d.A k (d.H none (d.Y i)))
  let π := (LinearMap.range (d.C (d.U i))).mkQ
  have rel : Along (π v) (π u) := by
    change Along (d.view i (d.G i (d.G none (d.b j))) (d.A j (d.H none (d.Y i))))
      (d.view i (d.G i (d.G none (d.b k))) (d.A k (d.H none (d.Y i))))
    rw [d.erase,d.erase,h.blankMix w ready wj,h.blankMix w ready wk]
    have a : Along (d.D i (d.U none) (d.A j (d.H none (d.Y i))))
        (d.v none (d.b j) • d.D i (d.U none) (d.A j (d.H none (d.Y i)))) := ⟨_,rfl⟩
    exact (a.symm (smul_ne_zero (h.beam w ready wj aj).1 nz)).trans (dep.trans ⟨_,rfl⟩)
  obtain ⟨m,eq⟩ := rel
  obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (show π (u - m • v) = 0 from by rw [map_sub,map_smul,eq,sub_self])
  have hj : Pure v j := (h.mid j none i).1
  have hk : Pure u k := (h.mid k none i).1
  have bad := off k ik p
  rw [hp,Pi.sub_apply,Pi.smul_apply,hj.off jk,smul_zero,sub_zero] at bad
  exact hk.on bad

theorem seen {p : V} (nz : d.D i z p ≠ 0) : d.obs z ≠ 0 := by
  intro e
  exact nz (by change d.obs z i p = 0; rw [e]; rfl)

structure Open (d : Reader N) : Prop extends d.Exact where
  wide : ∀ i, d.Wide i

namespace Open
variable {d : Reader N}

theorem ready (h : d.Open) (i : K) : d.Ready i := by
  obtain ⟨j,ij,_⟩ := last i i
  exact h.toExact.twoReady (h.wide j) ij

theorem invisible (h : d.Open) (ij : i ≠ j) : d.obs (d.Mix i j) = 0 := by
  funext s
  apply LinearMap.ext
  intro p
  obtain ⟨z,rfl⟩ := cover (f := (d.A j).comp (d.A i)) ((h.wide j).comp (h.wide i)) p
  exact (h.wrong i j ij).zero (h.ready s) z

theorem enough (h : d.Open) (ij : i ≠ j) : d.v i (d.b j) ≠ 0 := by
  obtain ⟨k,ik,jk⟩ := last i j
  exact h.toExact.full (h.wide 2) (h.wide j) (h.wide i) (h.wide k) ij.symm jk ik

theorem active (h : d.Open) (s i : K) : d.Acts s i := by
  by_contra off
  obtain ⟨j,aj⟩ := someActive (d.C (d.U s))
  obtain ⟨k,ik,jk⟩ := last i j
  have n := smul_ne_zero (h.enough ik.symm)
    (h.toExact.signal (h.ready s) aj jk.symm (h.wide k)).2
  exact n (h.toExact.inactiveWide (h.ready s) off (h.wide i) (h.wide k) _)

theorem distinct (h : d.Open) (jk : j ≠ k) : ¬Along (d.E j) (d.E k) := by
  obtain ⟨i,ji,ki⟩ := last j k
  exact h.toExact.notParallel (h.wide i) (h.wide j) (h.active j i) (h.active k i)
    (h.active k k) (h.active j k) (h.ready j) (h.ready k) ji.symm ki.symm jk

theorem unequal (h : d.Open) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    d.Mix i k ≠ d.Mix j k := by
  intro e
  have a : d.view i (d.Mix i k) (d.A k (d.E i)) = 0 := (h.one k).off (diff ik)
  have b : d.view i (d.Mix i k) (d.A k (d.E j)) = 0 := by
    rw [e]
    exact d.silence i ((h.one k).no j (diff jk))
  have n : d.view i (d.Mix i k) (d.A k (d.Y i)) ≠ 0 := (h.one k).on (h.active i k)
  exact h.distinct ij ((kernel n (nonzero (h.wide k) (h.alive i)) a b).pull (h.wide k))

theorem blankZero (h : d.Open) (i : K) : d.obs (d.B none (d.b i)) = 0 := by
  funext s
  apply LinearMap.ext
  exact h.toExact.blankKill (h.wide 2) (h.ready s) (h.wide i)

theorem common (h : d.Open) (ii : i ≠ 2) (ij : i ≠ j) : d.Mix i j = d.B none (d.b j) := by
  have e := h.invisible ij
  rw [Mix,h.change i ii,map_add,map_smul,h.blankZero,zero_add] at e
  have nz : d.obs (d.c i) ≠ 0 := by
    intro z
    have hit := seen ((h.twice i).on (h.active i i))
    exact hit (by rw [h.change i ii,map_add,map_smul,h.blankZero,z,smul_zero,add_zero])
  have zero : d.q i (d.b j) = 0 :=
    Classical.byContradiction fun n => smul_ne_zero n nz e
  rw [Mix,h.change i ii,zero,zero_smul,add_zero]

theorem impossible (h : d.Open) : False :=
  h.unequal (by decide : (0 : K) ≠ 1) (by decide : (0 : K) ≠ 2) (by decide)
    ((h.common (by decide) (by decide)).trans (h.common (by decide) (by decide)).symm)

end Open
end Reader

namespace Reader

structure Fork (d : Reader N) (i j k : K) : Prop extends d.Exact where
  wi : d.Wide i
  sj : ¬d.Wide j
  wk : d.Wide k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Fork
variable {d : Reader N}

theorem flip (h : d.Fork i j k) : d.Fork k j i :=
  ⟨h.toExact,h.wk,h.sj,h.wi,h.jk.symm,h.ik.symm,h.ij.symm⟩

theorem ready (h : d.Fork i j k) : d.Ready i := h.toExact.twoReady h.wk h.ik

theorem hiddenJ (h : d.Fork i j k) : ¬d.Acts i j :=
  fun act => act ⟨_,h.toExact.offAxis h.sj (diff h.ij) (h.alive i)⟩

theorem cross (h : d.Fork i j k) : d.v k (d.b i) ≠ 0 := by
  intro e
  have z := h.toExact.atCorner h.ik.symm h.wi h.wk e j h.ij
  exact (h.toExact.offAxis h.sj (diff h.ij) (h.alive i)).on (z _)

theorem low (h : d.Fork i j k) (ready : d.Ready s) (off : ¬d.Acts s j) :
    d.D s (d.U k) (d.E j) = 0 := h.toExact.still ready off h.sj h.jk.symm h.wk
theorem another (h : d.Fork i j k) (off : ¬d.Acts s j) (no : ¬d.Acts s k) :
    d.Acts s i := by
  obtain ⟨l,a⟩ := someActive (d.C (d.U s))
  have all : ∀ i j k l : K, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
  rcases all i j k l h.ij h.ik h.jk with e|e|e
  · exact e ▸ a
  · exact False.elim (off (e ▸ a))
  · exact False.elim (no (e ▸ a))

theorem aligned (h : d.Fork i j k) (ready : d.Ready s)
    (ai : d.Acts s i) (off : ¬d.Acts s j) (ne : s ≠ some i) :
    Along (d.E j) (d.A i (d.H k (d.E s))) :=
  kernel (h.toExact.signal ready ai h.ik.symm h.wk).2 (h.alive j)
    (h.low ready off) (h.toExact.signalOff ready ai h.ik.symm h.wk ne)

theorem own (h : d.Fork i j k) (ai : d.Acts i i) :
    ¬Along (d.E j) (d.A i (d.H k (d.E i))) :=
  fun dep => h.toExact.signalOwn h.ready ai h.ik.symm h.wk
    (dep.kill (h.low h.ready h.hiddenJ))

theorem both (h : d.Fork i j k) (ie : i ≠ 2) (ke : k ≠ 2)
    (ready : d.Ready s) (off : ¬d.Acts s j) : d.Acts s k := by
  by_contra no
  have n := (h.toExact.signal ready (h.another off no) h.ik.symm h.wk).2
  rw [(h.firstU k ke).trans (h.firstU i ie).symm] at n
  exact smul_ne_zero h.flip.cross n
    (h.toExact.inactiveWide ready no h.wk h.wi _)

theorem thinBlank (h : d.Fork i j k) (e : j = 2) : False := by
  have ie := h.ij
  have ke := h.jk.symm
  rw [e] at ie ke
  have off : ¬d.Acts none j := fun a => a ⟨_,h.toExact.offAxis h.sj (by simp) h.start⟩
  have t := h.toExact.blankReady
  have m := h.aligned t (h.flip.both ke ie t off) off (by simp)
  have n := h.aligned h.flip.ready (h.flip.both ke ie h.flip.ready h.flip.hiddenJ)
    h.flip.hiddenJ (diff h.ik.symm)
  have line := (((m.symm (nonzero h.wi (nonzero (h.flagWide k) h.start))).trans n).pull
    h.wi).pull (h.flagWide k)
  have b := h.flip.aligned t (h.both ie ke t off) off (by simp)
  exact h.flip.own (h.both ie ke h.flip.ready h.flip.hiddenJ)
    (b.trans ((line.map (d.H i)).map _))

theorem shadow (h : d.Fork i j k) (e : k = 2) {m : K} (ready : d.Ready m)
    (off : ¬d.Acts m j) : d.Acts m k := by
  by_contra no
  have ie := h.ik
  rw [e] at ie
  have w : d.Wide 2 := e ▸ h.wk
  have n := (h.toExact.beam w ready h.wi (h.another off no)).2
  have z := h.toExact.inactiveWide ready no h.wk h.wi (d.A i (d.H none (d.Y m)))
  rw [h.firstU i ie] at z
  exact smul_ne_zero h.flip.cross n z

theorem wideBlank (h : d.Fork i j k) (e : k = 2) : False := by
  have ie := h.ik
  rw [e] at ie
  have a := h.shadow e h.ready h.hiddenJ
  have act : d.Acts none k := by
    change Active (d.C (d.U i)) k at a
    rw [h.firstU i ie] at a
    exact a
  have off : ¬d.Acts none j := fun t => t ⟨_,h.toExact.offAxis h.sj (by simp) h.start⟩
  have line := h.flip.aligned h.toExact.blankReady act off (by simp)
  have m : d.E k = d.E none := by rw [e,h.same]
  exact h.flip.own (h.shadow e h.flip.ready h.flip.hiddenJ)
    (by rw [m];exact line)

theorem impossible (h : d.Fork i j k) : False := by
  have all : ∀ i j k : K, i ≠ j → i ≠ k → j ≠ k → i = 2 ∨ j = 2 ∨ k = 2 := by decide
  rcases all i j k h.ij h.ik h.jk with e|e|e
  · exact h.flip.wideBlank e
  · exact h.thinBlank e
  exact h.wideBlank e

end Fork

structure Twin (d : Reader N) (i j k : K) : Prop extends d.Exact where
  si : ¬d.Wide i
  sj : ¬d.Wide j
  wk : d.Wide k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Twin
variable {d : Reader N}

theorem flip (h : d.Twin i j k) : d.Twin j i k :=
  ⟨h.toExact,h.sj,h.si,h.wk,h.ij.symm,h.jk,h.ik⟩

theorem ne (h : d.Twin i j k) : ¬Along (d.E i) (d.E j) :=
  h.toExact.apart h.si h.sj h.ij

theorem blankActive (h : d.Twin i j k) : d.Acts none k :=
  missThird (h.toExact.offAxis h.si (by simp) h.start)
    (h.toExact.offAxis h.sj (by simp) h.start) h.ij h.ik h.jk

theorem hiddenI (h : d.Twin i j k) : ¬d.Acts none i :=
  fun a => a ⟨_,h.toExact.offAxis h.si (by simp) h.start⟩

theorem held (h : d.Twin i j k) (l : K) (n : d.E s ≠ 0) (a : s ≠ some i)
    (b : s ≠ some j) (hit : d.A i (d.E s) ≠ 0) :
    Along (d.E i) (d.H l (d.E i)) := by
  have one := h.toExact.offAxis h.si a n
  have two := h.toExact.offAxis h.sj b n
  have cmp := (thin h.si hit (d.Y s)).map (d.H l)
  have test : Pure (d.C (d.U s) (d.H l (d.A i (d.E s)))) i := by
    cases s with
    | none => exact (contrast cmp (h.blankTail i l).2 (h.blankTail i l).1).2
    | some m => exact (contrast cmp (h.tailOff i l m (fun e => a (congrArg some e)))
        (h.tail i l m)).2
  have dep := (one.dep test).pull (distinctImage one two h.ij)
  exact dep.trans (((thin h.si (h.alive i) (d.E s)).symm hit).map _)

theorem displaced (h : d.Twin i j k) (miss : ¬Along (d.E none) (d.E i)) :
    ¬Along (d.H i (d.E none)) (d.E i) := by
  intro dep
  by_cases z : d.A i (d.E none) = 0
  · have a : Along d.a (d.H i (d.E none)) :=
      ⟨d.r i (d.E none),by rw [h.late,z,zero_add]⟩
    exact h.toExact.outside h.si ((a.trans dep).symm (h.alive i))
  have stay := h.held i h.start (by simp) (by simp) z
  exact miss ((dep.trans stay).pull (h.flagWide i))

theorem sees (h : d.Twin i j k) (miss : ¬Along (d.E none) (d.E i)) :
    d.D none (d.U i) (d.A k (d.E i)) ≠ 0 := by
  intro z
  exact h.displaced miss ((h.toExact.offset h.toExact.blankReady
    h.blankActive h.wk h.ik (by simp)).mp (by rw [z,smul_zero]))

theorem narrow (h : d.Twin i j k) (ie : i ≠ 2) (je : j = 2) (ke : k ≠ 2) :
    False := by
  have e : d.E j = d.E none := by rw [je,h.same]
  have miss : ¬Along (d.E none) (d.E i) := by
    rw [← e]
    exact h.flip.ne
  have m := h.sees miss
  rw [(h.firstU i ie).trans (h.firstU k ke).symm] at m
  have ready := h.toExact.blankReady
  exact m (vanish (h.alive i) h.ne
    (h.toExact.still ready h.hiddenI h.si h.ik.symm h.wk)
    (h.toExact.still ready h.flip.hiddenI h.sj h.jk.symm h.wk) _)

theorem reaches (h : d.Twin i j k) (n : d.A j (d.E i) ≠ 0) :
    d.v i (d.b j) ≠ 0 := by
  intro e
  have a : d.A j (d.A i (d.Y j)) ≠ 0 :=
    ((thin h.si (h.alive i) (d.Y j)).symm (live ((h.one i).yes j).nz)).move n
  have b := (h.head j i).yes j
  rw [d.flag i (d.b j),e,zero_smul,add_zero] at b
  exact b.nz ((thin h.sj a (d.H i (d.Y j))).kill ((h.wrong i j h.ij).mark j))

theorem sharedLine (h : d.Twin i j k) (e : k = 2)
    (n : d.A j (d.E i) ≠ 0) {m : K} (ready : d.Ready m) (mk : m ≠ k) :
    Along (d.E j) (d.A k (d.H none (d.E m))) := by
  have w : d.Wide 2 := e ▸ h.wk
  have me := mk
  have ie := h.ik
  rw [e] at me ie
  have act : d.Acts m k := by
    change Active (d.C (d.U m)) k
    rw [h.firstU m me]
    exact h.blankActive
  have off : ¬d.Acts m j := by
    change ¬Active (d.C (d.U m)) j
    rw [h.firstU m me]
    exact h.flip.hiddenI
  have a : d.D m (d.U i) (d.A j (d.E i)) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero (h.reaches n) t
      (h.toExact.inactive ready off i d.x)
  rw [h.firstU i ie] at a
  exact kernel (h.toExact.beam w ready h.wk act).2 (h.alive j)
    (((thin h.sj (h.alive j) (d.E i)).symm n).kill a)
    (h.toExact.dark w ready h.wk act mk)

theorem killed (h : d.Twin i j k) (e : k = 2) : d.A j (d.E i) = 0 := by
  by_contra n
  have a := h.sharedLine e n (h.toExact.thinReady h.si) h.ik
  have b := h.sharedLine e n (h.toExact.thinReady h.sj) h.jk
  have c := a.symm (nonzero h.wk (nonzeroPair h.toExact i none))
  exact h.ne (((c.trans b).pull h.wk).pull (h.flagWide none))

theorem stop (h : d.Twin i j k) (e : k = 2) : d.A i (d.E none) = 0 := by
  by_contra n
  exact h.toExact.unfixed h.si (h.killed e) (h.held j h.start (by simp) (by simp) n)

theorem impossible (h : d.Twin i j k) : False := by
  have all : ∀ i j k : K, i ≠ j → i ≠ k → j ≠ k → i = 2 ∨ j = 2 ∨ k = 2 := by decide
  rcases all i j k h.ij h.ik h.jk with e|e|e
  · exact h.flip.narrow (by rw [← e];exact h.ij.symm) e (by rw [← e];exact h.ik.symm)
  · exact h.narrow (by rw [← e];exact h.ij) e (by rw [← e];exact h.jk.symm)
  have one := kernel (h.twiceLive i) h.start (h.stop e) (h.flip.killed e)
  have two := kernel (h.twiceLive j) h.start (h.flip.stop e) (h.killed e)
  exact h.ne ((two.symm (h.alive i)).trans one)

end Twin
end Reader

theorem Reader.Exact.finish {d : Reader N} (h : d.Exact) : False := by
  by_cases all : ∀ i, d.Wide i
  · exact Reader.Open.impossible ⟨h,all⟩
  obtain ⟨i,si⟩ := not_forall.mp all
  obtain ⟨j,k,ij,ik,jk⟩ := three i
  by_cases wj : d.Wide j
  · by_cases wk : d.Wide k
    · exact Reader.Fork.impossible (i := j) (j := i) (k := k)
        ⟨h,wj,si,wk,ij.symm,jk,ik⟩
    exact Reader.Twin.impossible (i := i) (j := k) (k := j)
      ⟨h,si,wk,wj,ik,ij,jk.symm⟩
  by_cases wk : d.Wide k
  · exact Reader.Twin.impossible (i := i) (j := j) (k := k)
      ⟨h,si,wj,wk,ij,ik,jk⟩
  have a := h.offAxis si (s := none) (by simp) h.start
  have b := h.offAxis wj (s := none) (by simp) h.start
  have c := h.offAxis wk (s := none) (by simp) h.start
  exact missThird a b ij ik jk ⟨_,c⟩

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
    (late : ∀ s z, d.H s z = d.A s z + d.r s z • d.a)
    (lastA : d.A (some 2) = d.A none)
    (lastH : d.H (some 2) = d.H none)
    (firstU : ∀ i : K, i ≠ 2 → d.U i = d.U none)
    (change : ∀ i : K, i ≠ 2 → ∀ z, d.B i z = d.B none z + d.q i z • d.c i) :
    d.Exact where
  late := late
  lastA := lastA
  lastH := lastH
  firstU := firstU
  change := change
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
    (lastZ : p 2 = 0) (late : ∀ i, r i ≤ p i) :
    ∃ (u : V) (w : I → V →ₗ[ℚ] ℚ),
      (∀ i z, action (A (GC i)) z = action (A (FC i)) z + w i z • u) ∧
      action (A (FC (some 2))) = action (A DC) ∧
      action (A (GC (some 2))) = action (A UC) := by
  obtain ⟨u,v,sw,ch⟩ := a
  have high (i : I) :
      ∃ f : V →ₗ[ℚ] ℚ, ∀ z, action (A (GC i)) z = action (A (FC i)) z + f z • liftZ u := by
    cases i with
    | none => exact ⟨dot v,update sw⟩
    | some i =>
      obtain ⟨a,b,t,col⟩ := ch i
      refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < p i then t k * b k j else 0),?_⟩
      apply update
      intro m n
      have neg (k : Fin 2) : ¬(p i ≤ k.val ∧ k.val < r i) := by
        have := late i
        omega
      simpa [FC,GC,neg] using (col m n).2
  obtain ⟨w,wh⟩ := Classical.axiomOfChoice high
  obtain ⟨a,b,t,col⟩ := ch 2
  have two : r 2 = 0 := by
    have := late 2
    omega
  have ea : A (FC (some 2)) = A DC := by
    funext m n
    simpa [FC,DC,two] using (col m n).1
  have eb : A (GC (some 2)) = A UC := by
    funext m n
    have f : A (GC (some 2)) m n = A (FC (some 2)) m n + u m * v n := by
      simpa [FC,GC,lastZ,two] using (col m n).2
    rw [f,ea]
    exact (sw m n).symm
  exact ⟨liftZ u,w,wh,congrArg action ea,congrArg action eb⟩

theorem fitRight {B : L → Mat N} {s t : K → ℕ} (b : fit N B s t)
    (one : ∀ i, i ≠ 2 → s i ≤ 1) (right : ∀ i, i ≠ 2 → s i ≤ t i) :
    ∃ (U : I → W N) (v : I → W N →ₗ[ℚ] ℚ) (c : K → W N) (q : K → W N →ₗ[ℚ] ℚ),
      (∀ i z, action (B (GC i)) z = action (B (FC i)) z + v i z • U i) ∧
      (∀ i : K, i ≠ 2 → U i = U none) ∧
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
  let c (i : K) := if s i = 0 then liftZ (0 : Z N) else liftZ (a i 0)
  refine ⟨U,f,c,fun i => dot (b i 0),?_,?_,?_⟩
  · rintro (_|i)
    · exact update sw
    exact update (fun m n => (col i m n).2)
  · intro i ne
    have le := right i ne
    have neg (k : Fin 2) : ¬(t i ≤ k.val ∧ k.val < s i) := by omega
    simp only [U,neg,ite_false,Finset.sum_const_zero,add_zero]
  · intro i ne
    by_cases zero : s i = 0
    · simp only [c,zero,ite_true]
      apply update
      intro m n
      simpa [FC,DC,zero] using (col i m n).1
    have one : s i = 1 := by
      have := one i ne
      omega
    simp only [c,ite_eq_right zero]
    apply update
    intro m n
    simpa [FC,DC,one,Fin.sum_univ_two] using (col i m n).1

theorem coordinate {A : L → Mat 2} {B : L → Mat N} {x : Z 2} {y : Z N}
    {C : K → Fin 2 → Z N} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit N B s t)
    (lastZ : p 2 = 0) (late : ∀ i, r i ≤ p i)
    (one : ∀ i, i ≠ 2 → s i ≤ 1) (right : ∀ i, i ≠ 2 → s i ≤ t i)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,w,hw,fa,fh⟩ := fitLeft a lastZ late
  obtain ⟨U,v,c,q,hv,fu,ch⟩ := fitRight b one right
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
  exact (Reader.ofTests h hw fa fh fu ch).finish

end SoloBlank

set_option maxHeartbeats 3200000 in
theorem OG.S754f1a50c8d7703e375087d5a1928862 : let V := fun n : ℕ => Fin n → ℤ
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
  A (none,false) 0 0 * A (none,false) 1 1 ≠ A (none,false) 0 1 * A (none,false) 1 0 ∧
  fit 2 A ![1,1,0] ![1,1,0] ∧
  fit 4 B ![1,1,2] ![1,1,1] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M L fit run
  rintro ⟨A,B,x,y,C,_,_,_,ha,hb,test⟩
  apply SoloBlank.coordinate (x := x) (y := y) (C := C) ha hb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact test
