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

namespace Mixer

open Function

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev V := Fin 2 → ℚ
abbrev W := Fin 4 → ℚ
abbrev X := Fin 3 → ℚ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ
abbrev Z (n : ℕ) := Fin n → ℤ
abbrev EndV := V →ₗ[ℚ] V
abbrev EndW := W →ₗ[ℚ] W
abbrev Output := W →ₗ[ℚ] V →ₗ[ℚ] X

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

section Space
variable {E F : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
    {p q : E}

theorem splitZero {r s : ℚ} (np : p ≠ 0) (no : ¬Along p q)
    (e : r • p + s • q = 0) : r = 0 ∧ s = 0 := by
  have z : s = 0 := by
    by_contra nz
    apply no
    refine ⟨s⁻¹ * (-r),?_⟩
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right e,inv_smul_smul₀ nz]
  rw [z,zero_smul,add_zero] at e
  exact ⟨Classical.byContradiction fun n => smul_ne_zero n np e,z⟩

theorem spanFour {f : W →ₗ[ℚ] E} {g : W →ₗ[ℚ] F} {a b z t : W}
    (fa : f a ≠ 0) (fab : ¬Along (f a) (f b)) (ga : g a = 0) (gb : g b = 0)
    (gz : g z ≠ 0) (gzt : ¬Along (g z) (g t)) (v : W) :
    ∃ r s l m : ℚ, v = r • a + s • b + (l • z + m • t) := by
  let J : W →ₗ[ℚ] W :=
    (LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight b +
      ((LinearMap.proj 2).smulRight z + (LinearMap.proj 3).smulRight t)
  have inj : Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w e
    change w 0 • a + w 1 • b + (w 2 • z + w 3 • t) = 0 at e
    have test := congrArg g e
    simp only [map_add,map_smul,ga,gb,smul_zero,zero_add,map_zero] at test
    obtain ⟨h2,h3⟩ := splitZero gz gzt test
    rw [h2,h3,zero_smul,zero_smul,add_zero,add_zero] at e
    have test' := congrArg f e
    rw [map_add,map_smul,map_smul,map_zero] at test'
    obtain ⟨h0,h1⟩ := splitZero fa fab test'
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨w,rfl⟩ := LinearMap.injective_iff_surjective.mp inj v
  exact ⟨w 0,w 1,w 2,w 3,rfl⟩

end Space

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

structure Reader where
  A : I → EndV
  H : I → EndV
  B : I → EndW
  U : I → W
  v : I → W →ₗ[ℚ] ℚ
  c : K → W
  q : K → W →ₗ[ℚ] ℚ
  a : V
  r : I → V →ₗ[ℚ] ℚ
  x : V
  y : W
  C : Output

namespace Reader
variable (d : Reader)

def G (s : I) : EndW := d.B s + (d.v s).smulRight (d.U s)
theorem flag (s : I) (z : W) : d.G s z = d.B s z + d.v s z • d.U s := rfl
def E (s : I) := d.A s d.x
def Y (s : I) := d.H s d.x
def b (s : I) := d.B s d.y
def Mix (i j : K) := d.B i (d.b j)
abbrev Wide (i : K) := Injective (d.A i)
abbrev Acts (s : I) (i : K) := Active (d.C (d.U s)) i
abbrev Free (s : I) := ¬Along (d.E s) (d.Y s)
abbrev Zq (s : I) := X ⧸ LinearMap.range (d.C (d.U s))
def view (s : I) : W →ₗ[ℚ] V →ₗ[ℚ] d.Zq s where
  toFun z := (LinearMap.range (d.C (d.U s))).mkQ.comp (d.C z)
  map_add' := by intro z t; ext p; simp
  map_smul' := by intro a z; ext p; simp

def D (s : I) := (d.view s).comp (d.B s)
def obs : W →ₗ[ℚ] (∀ s : K, V →ₗ[ℚ] d.Zq s) := LinearMap.pi (fun s : K => d.D s)

theorem erase (s : I) (z : W) : d.view s (d.G s z) = d.D s z := by
  apply LinearMap.ext
  intro p
  have e : d.view s (d.U s) p = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩
  rw [flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,e,smul_zero,add_zero]
  rfl

theorem response (s : I) {z : W} {p : V} (h : Pure (d.C z p) i) :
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

theorem silence (s : I) {z : W} {p : V} (h : d.C z p = 0) : d.view s z p = 0 := by
  change (LinearMap.range (d.C (d.U s))).mkQ (d.C z p) = 0
  rw [h,map_zero]


structure Clean (i : K) (P : EndV) (z : W) : Prop where
  yes : ∀ s, Pure (d.C (d.G s z) (P (d.Y s))) i
  own : Pure (d.C (d.B i z) (P (d.E i))) i
  no : ∀ s, s ≠ some i → d.C (d.B s z) (P (d.E s)) = 0

structure Mixed (P : EndV) (z : W) : Prop where
  kept : ∀ s, d.C (d.B s z) (P (d.E s)) = 0
  mark : ∀ s, d.C (d.G s z) (P (d.Y s)) = 0

structure Exact : Prop where
  late : ∀ s z, d.H s z = d.A s z + d.r s z • d.a
  edit : ∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ), ∀ z, d.A i z = d.A none z + b z • a
  change : ∀ (i : K) z, d.B i z = d.B none z + d.q i z • d.c i
  early : ∀ i : K, ∃ t : ℚ, d.U i = d.U none + t • d.c i
  red : d.U (some 0) = d.U none
  shared : ∀ i : K, i ≠ 0 → d.v i = d.v none
  redRow : ∃ h : ℚ, ∀ z, d.v (some 0) z = d.v none z + h * d.q 0 z
  blankFirst : ∀ l : K, d.C (d.B none (d.G l d.y)) (d.H l (d.E none)) = 0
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

variable {d} {P : EndV} {z : W}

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

structure Ready (d : Reader) (s : I) : Prop where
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
  have inj := distinctImage one.2 two.2 (by decide)
  have act := missThird one.2 two.2 (by decide) (by decide : (0 : K) ≠ 1) (by decide)
  have own := (h.mid 1 l 1).2.2 rfl
  have n := (bad (by decide : (2 : K) ≠ 1)).1
  rw [h.shared 2 (by decide),← h.shared 1 (by decide)] at n
  exact nonzero inj (live own.nz) (conserve (dep 1 1) own (h.mid 1 l 1).1 act n)

theorem Exact.blankAlive (h : d.Exact) : ∃ t, d.A none t ≠ 0 := by
  by_contra! no
  have a (v : V) : Along d.a (d.H none v) :=
    ⟨d.r none v,by rw [h.late,no,zero_add]⟩
  let p : V := ![1,0]
  let q : V := ![0,1]
  have np : p ≠ 0 := fun e => one_ne_zero (show (1 : ℚ) = 0 from congrFun e 0)
  have dep := ((a p).symm (nonzero (h.flagWide none) np)).trans (a q)
  obtain ⟨r,e⟩ := dep.pull (h.flagWide none)
  have t := congrFun e 1
  change (1 : ℚ) = r • (0 : ℚ) at t
  exact one_ne_zero (t.trans (smul_zero _))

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

theorem Exact.thinChange (h : d.Exact) (i0 : i ≠ 0) (si : ¬d.Wide i) :
    d.v i (d.b i) ≠ 0 ∨ d.v i (d.G i (d.b i)) ≠ 0 := by
  obtain ⟨j,ij,oj⟩ := last i 0
  rw [h.shared i i0,← h.shared j oj.symm]
  by_cases z : d.A i (d.E j) = 0
  · have nz : d.A i d.a ≠ 0 := by
      intro e
      exact live ((h.one i).yes j).nz
        (by rw [Y,h.late,map_add,map_smul,e,smul_zero,add_zero]; exact z)
    have flag := nonzero (h.flagWide i) (h.alive j)
    rw [h.late,z,zero_add] at flag
    have r : d.r i (d.E j) ≠ 0 := fun e => flag (by rw [e,zero_smul])
    have n : d.A i (d.H i (d.E j)) ≠ 0 := by
      rw [h.late,z,zero_add,map_smul]
      exact smul_ne_zero r nz
    exact Or.inr (contrast (thin si n (d.H i (d.Y j))) ((h.head i i).no j (diff ij.symm))
      ((h.head i i).yes j)).1
  exact Or.inl (contrast (thin si z (d.Y j)) ((h.one i).no j (diff ij.symm))
    ((h.one i).yes j)).1

theorem Exact.noFull (h : d.Exact) (i0 : i ≠ 0) (si : ¬d.Wide i) (act : d.Acts i i) :
    ¬Injective (d.C (d.U i)) := by
  intro inj
  rcases h.thinChange i0 si with n | n
  · have a := (h.one i).own
    exact nonzero inj (live a.nz)
      (conserve (thin si (h.twiceLive i) _) a ((h.one i).yes i) act n)
  have a := (h.head i i).own
  have nz : d.A i (d.H i (d.E i)) ≠ 0 := live a.nz
  exact nonzero inj nz
    (conserve (thin si nz (d.H i (d.Y i))) a ((h.head i i).yes i) act n)

theorem Exact.notThree (h : d.Exact) (i0 : i ≠ 0) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (sk : ¬d.Wide k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have a := h.offAxis sj (diff ij) (h.alive i)
  have b := h.offAxis sk (diff ik) (h.alive i)
  exact h.noFull i0 si (missThird a b jk ij.symm ik.symm) (distinctImage a b jk)

theorem Exact.earlyReady (h : d.Exact) (i0 : i ≠ 0) (si : ¬d.Wide i) : d.Ready i := by
  refine ⟨h.alive i,?_⟩
  intro dep
  obtain ⟨j,k,ij,ik,jk⟩ := three i
  have a := (contrast (dep.map (d.A j)) ((h.one j).no i (diff ij)) ((h.one j).yes i)).2
  have b := (contrast (dep.map (d.A k)) ((h.one k).no i (diff ik)) ((h.one k).yes i)).2
  exact h.noFull i0 si (missThird a b jk ij.symm ik.symm) (distinctImage a b jk)

theorem Exact.blankReady (h : d.Exact) (n : d.E none ≠ 0) : d.Ready none := by
  obtain ⟨i,act⟩ := someActive (d.C (d.U none))
  exact ⟨n,h.free act (by simp)⟩

theorem Exact.lock (h : d.Exact) (eq : Along (d.E i) (d.Y i)) :
    Injective (d.C (d.U i)) ∧ d.v i (d.b i) = 0 := by
  obtain ⟨j,k,ij,ik,jk⟩ := three i
  have a := (contrast (eq.map (d.A j)) ((h.one j).no i (diff ij)) ((h.one j).yes i)).2
  have b := (contrast (eq.map (d.A k)) ((h.one k).no i (diff ik)) ((h.one k).yes i)).2
  have inj := distinctImage a b jk
  refine ⟨inj,?_⟩
  by_contra n
  exact nonzero inj (h.twiceLive i)
    (conserve (eq.map (d.A i)) (h.one i).own ((h.one i).yes i)
      (missThird a b jk ij.symm ik.symm) n)

theorem Exact.clash (h : d.Exact) (wj : d.Wide j)
    (ij : i ≠ j) (jk : j ≠ k) (v : d.v j = d.v k)
    (dep : Along (d.E i) (d.Y i)) (dep' : Along (d.E j) (d.Y j)) : False := by
  have eq : d.G k (d.b j) = d.B k (d.b j) := by
    rw [flag,← v,(h.lock dep').2,zero_smul,add_zero]
  have yes := (contrast ((dep.map (d.H k)).map (d.A j))
    ((h.head j k).no i (diff ij)) ((h.head j k).yes i)).1
  rw [eq] at yes
  have a : d.C (d.B i (d.B k (d.b j))) (d.A j (d.A k (d.Y i))) = 0 :=
    ((dep.map (d.A k)).map (d.A j)).kill ((h.wrong k j jk.symm).kept i)
  have b : d.C (d.G i (d.B k (d.b j))) (d.A j (d.A k (d.Y i))) = 0 :=
    (h.wrong k j jk.symm).mark i
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a,zero_add] at b
  exact smul_ne_zero yes (nonzero (h.lock dep).1
    (nonzero wj (live ((h.one k).yes i).nz))) b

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
  by_cases i0 : i = 0
  · subst i
    exact h.clash wj ij jk ((h.shared j ij.symm).trans (h.shared k ik.symm).symm) dep back
  by_cases j0 : j = 0
  · subst j
    by_cases wi : d.Wide i
    · exact h.clash wi ij.symm ik ((h.shared i i0).trans (h.shared k jk.symm).symm) back dep
    exact (h.earlyReady i0 wi).free dep
  exact a.1 (by rw [h.shared i i0,← h.shared j j0,(h.lock back).2])

theorem Exact.thinLine (h : d.Exact) (si : ¬d.Wide i) (dead : d.E none = 0)
    (z : V) : Along (d.E i) (d.A none z) := by
  obtain ⟨a,b,eq⟩ := h.edit i
  have dep : Along a (d.E i) := ⟨b d.x,by rw [E,eq,show d.A none d.x = 0 from dead,zero_add]⟩
  obtain ⟨c,m⟩ := dep.symm (h.alive i)
  obtain ⟨r,t⟩ := thin si (h.alive i) z
  change d.A i z = r • d.E i at t
  exact ⟨r-b z*c,by rw [sub_smul,mul_smul,← m,← t,eq,add_sub_cancel_right]⟩

theorem Exact.thinReady (h : d.Exact) (si : ¬d.Wide i) : d.Ready i := by
  by_cases i0 : i = 0
  · subst i
    by_cases w : d.Wide 1
    · exact h.twoReady w (by decide)
    have nz : d.E none ≠ 0 := by
      intro dead
      obtain ⟨z,nz⟩ := h.blankAlive
      exact h.apart si w (by decide) ((h.thinLine si dead z).trans
        ((h.thinLine w dead z).symm nz))
    have off := h.offAxis si (s := none) (by simp) nz
    rw [← h.red] at off
    refine ⟨h.alive 0,?_⟩
    intro dep
    have a := (contrast (dep.map (d.A (some 1)))
      ((h.one 1).no (some 0) (diff (by decide))) ((h.one 1).yes (some 0))).2
    have b := (contrast (dep.map (d.A (some 2)))
      ((h.one 2).no (some 0) (diff (by decide))) ((h.one 2).yes (some 0))).2
    exact missThird a b (by decide) (by decide : (1 : K) ≠ 0) (by decide) ⟨_,off⟩
  exact h.earlyReady i0 si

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
    d.v i (d.B j (d.b i)) ≠ 0 ∧ ∀ k, i ≠ k → d.Acts i k := by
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
  refine ⟨nz,?_⟩
  rintro k ik ⟨p,hp⟩
  have l := point (nonzero inj (h.alive i)) a own ik p
  have r := point (nonzero inj yp) m yes ik p
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,l,zero_add] at r
  exact smul_ne_zero nz hp.on r

theorem Exact.support (h : d.Exact) (ready : d.Ready s) (wi : d.Wide i)
    (ni : d.v i (d.b i) ≠ 0) : d.Acts s i := by
  by_contra off
  obtain ⟨j,aj⟩ := someActive (d.C (d.U s))
  have ij : i ≠ j := by intro e; exact off (e.symm ▸ aj)
  have hit := (h.signal ready aj ij wi).2
  obtain ⟨p,hp⟩ := cover wi (d.A j (d.H i (d.Y s)))
  obtain ⟨q,hq⟩ := cover wi p
  have z := h.inactive ready off i q
  rw [hq,hp] at z
  exact smul_ne_zero ni hit z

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

theorem Exact.selfOff (h : d.Exact) (si : ¬d.Wide i) (i0 : i ≠ 0)
    (ik : i ≠ k) : d.C (d.U i) (d.E i) k = 0 := by
  have cmp {z : W} {p q : V} (nz : d.v i z ≠ 0)
      (own : Pure (d.C (d.B i z) (d.A i p)) i)
      (yes : Pure (d.C (d.G i z) (d.A i q)) i) : d.C (d.U i) (d.E i) k = 0 := by
    have a : Pure (d.C (d.B i z) (d.E i)) i := by
      obtain ⟨_,e⟩ := (thin si (h.alive i) p).map (d.C (d.B i z))
      exact Pure.back e own
    have b : Pure (d.C (d.G i z) (d.E i)) i := by
      obtain ⟨_,e⟩ := (thin si (h.alive i) q).map (d.C (d.G i z))
      exact Pure.back e yes
    have no := b.off ik
    rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
      Pi.smul_apply,a.off ik,zero_add] at no
    exact Classical.byContradiction fun n => smul_ne_zero nz n no
  rcases h.thinChange i0 si with n | n
  · exact cmp n (h.one i).own ((h.one i).yes i)
  exact cmp (p := d.H i (d.E i)) (q := d.H i (d.Y i)) n
    (h.head i i).own ((h.head i i).yes i)

structure Twin (d : Reader) (i j k : K) : Prop extends d.Exact where
  si : ¬d.Wide i
  sj : ¬d.Wide j
  wk : d.Wide k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Twin
variable {d : Reader}

theorem flip (h : d.Twin i j k) : d.Twin j i k :=
  ⟨h.toExact,h.sj,h.si,h.wk,h.ij.symm,h.jk,h.ik⟩

theorem ne (h : d.Twin i j k) : ¬Along (d.E i) (d.E j) :=
  h.toExact.apart h.si h.sj h.ij

theorem start (h : d.Twin i j k) : d.E none ≠ 0 := by
  intro dead
  obtain ⟨z,nz⟩ := h.blankAlive
  exact h.ne ((h.toExact.thinLine h.si dead z).trans
    ((h.toExact.thinLine h.sj dead z).symm nz))

theorem blankOff (h : d.Twin i j k) (p : V) : d.C (d.U none) p k = 0 :=
  imageOff (h.toExact.offAxis h.si (by simp) h.start)
    (h.toExact.offAxis h.sj (by simp) h.start) h.ij h.ik h.jk p

theorem leftOff (h : d.Twin i j k) (p : V) : d.C (d.U i) p k = 0 := by
  by_cases i0 : i = 0
  · rw [i0,h.red]
    exact h.blankOff p
  obtain ⟨r,t,rfl⟩ := plane (h.alive i) h.ne p
  have a := h.toExact.selfOff h.si i0 h.ik
  have b := h.toExact.offAxis h.sj (diff h.ij) (h.alive i)
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    a,b.off h.jk,smul_zero,smul_zero,add_zero]

theorem rightOff (h : d.Twin i j k) (p : V) : d.C (d.U k) p k = 0 :=
  imageOff (h.toExact.offAxis h.si (diff h.ik.symm) (h.alive k))
    (h.toExact.offAxis h.sj (diff h.jk.symm) (h.alive k)) h.ij h.ik h.jk p


theorem blankActive (h : d.Twin i j k) : d.Acts none k :=
  fun ⟨p,hp⟩ => hp.on (h.blankOff p)

theorem row (h : d.Twin i j k) {l : K} (no : ∀ p, d.C (d.U l) p k = 0)
    (diff : d.U l ≠ d.U none) (p : V) :
    d.C (d.B l (d.b k)) p k = d.C (d.B none (d.b k)) p k := by
  obtain ⟨r,e⟩ := h.early l
  have nr : r ≠ 0 := fun u => diff (by rw [e,u,zero_smul,add_zero])
  have t := no p
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    h.blankOff,zero_add] at t
  have z : d.C (d.c l) p k = 0 := Classical.byContradiction fun m => smul_ne_zero nr m t
  rw [h.change,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,z,smul_zero,add_zero]

theorem sameU (h : d.Twin i j k) (miss : ¬ Along (d.E none) (d.E i)) :
    d.U i = d.U none := by
  by_contra e
  let L : V →ₗ[ℚ] ℚ := (LinearMap.proj k).comp ((d.C (d.B none (d.b k))).comp (d.A k))
  have a : L (d.E none) = 0 :=
    congrFun ((h.one k).no none (by simp)) k
  have b : L (d.E i) = 0 :=
    (h.row h.leftOff e _).symm.trans (congrFun ((h.one k).no i (diff h.ik)) k)
  have m := ((h.one k).yes i).on
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,h.leftOff,smul_zero,add_zero,h.row h.leftOff e] at m
  exact m (vanish h.start miss a b _)

theorem sameK (h : d.Twin i j k) (line : Along (d.E none) (d.E k)) :
    d.U k = d.U none := by
  by_contra e
  have yes := (h.one k).own.on
  rw [h.row h.rightOff e] at yes
  exact yes (congrFun ((line.map (d.A k)).kill ((h.one k).no none (by simp))) k)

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
  exact h.displaced miss ((h.toExact.offset (h.toExact.blankReady h.start)
    h.blankActive h.wk h.ik (by simp)).mp (by rw [z,smul_zero]))


theorem different (h : d.Twin i j k) : d.U k ≠ d.U none := by
  intro eq
  have ready := h.toExact.blankReady h.start
  have ai : ¬d.Acts none i :=
    fun n => n ⟨_,h.toExact.offAxis h.si (by simp) h.start⟩
  have aj : ¬d.Acts none j :=
    fun n => n ⟨_,h.toExact.offAxis h.sj (by simp) h.start⟩
  have dead := vanish (h.alive i) h.ne
    (h.toExact.still ready ai h.si h.ik.symm h.wk)
    (h.toExact.still ready aj h.sj h.jk.symm h.wk)
  by_cases e : Along (d.E none) (d.E i)
  · have m := h.flip.sees (fun f => h.ne ((e.symm (h.alive i)).trans f))
    have z := h.flip.sameU (fun f => h.ne ((e.symm (h.alive i)).trans f))
    rw [z.trans eq.symm] at m
    exact m (dead _)
  have m := h.sees e
  rw [(h.sameU e).trans eq.symm] at m
  exact m (dead _)

end Twin

theorem Exact.redReady (h : d.Exact) : d.Ready (some 0) := by
  by_cases w : d.Wide 0
  · by_cases s : d.Wide 1
    · exact h.twoReady s (by decide)
    by_cases t : d.Wide 2
    · exact h.twoReady t (by decide)
    have bad : d.Twin 1 2 0 := ⟨h,s,t,w,by decide,by decide,by decide⟩
    exact False.elim (bad.different h.red)
  exact h.thinReady w

end Reader

namespace Reader

variable {d : Reader}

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

theorem Exact.doubly (h : d.Exact) (ready : d.Ready s) (ai : d.Acts s i)
    (wj : d.Wide j) (ji : j ≠ i) (wk : d.Wide k) (v : d.v j (d.b k) ≠ 0) :
    d.Acts s k := by
  by_contra off
  exact (h.signal ready ai ji wj).2 (h.shut ready off wk wj v _)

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

end Reader

namespace Reader

variable {d : Reader} {p q : V} {z v : W}

theorem seen (nz : d.D i z p ≠ 0) : d.obs z ≠ 0 := by
  intro e
  exact nz (by change d.obs z i p = 0; rw [e]; rfl)

theorem lost (h : Along (d.obs z) (d.obs v)) (zero : d.D i z p = 0) :
    d.D i v p = 0 := by
  obtain ⟨r,e⟩ := h
  change d.obs v i p = 0
  rw [e,Pi.smul_apply,LinearMap.smul_apply]
  exact (congrArg (fun t => r • t) zero).trans (smul_zero r)

structure Open (d : Reader) : Prop extends d.Exact where
  wide : ∀ i, d.Wide i

namespace Open
variable {d : Reader}

theorem ready (h : d.Open) (i : K) : d.Ready i := by
  obtain ⟨j,ij,_⟩ := last i i
  exact h.toExact.twoReady (h.wide j) ij

theorem invisible (h : d.Open) (ij : i ≠ j) : d.obs (d.Mix i j) = 0 := by
  funext s
  apply LinearMap.ext
  intro p
  obtain ⟨z,rfl⟩ := cover (f := (d.A j).comp (d.A i)) ((h.wide j).comp (h.wide i)) p
  exact (h.wrong i j ij).zero (h.ready s) z

theorem dark (h : d.Open) (ij : i ≠ j) (e : d.v i (d.b j) = 0) (s : K) :
    ¬d.Acts s j :=
  fun a => (h.toExact.signal (h.ready s) a ij (h.wide i)).1 e

theorem exposed (h : d.Open) (ij : i ≠ j) (e : d.v i (d.b j) = 0)
    (jk : j ≠ k) (s : K) : d.Acts s k := by
  obtain ⟨l,al⟩ := someActive (d.C (d.U s))
  have jl : j ≠ l := fun t => h.dark ij e s (t.symm ▸ al)
  have ak := (h.toExact.atCorner ij (h.wide j) (h.wide i) e).2 k jk
  have n := (h.toExact.signal (h.ready j) ak jk (h.wide j)).1
  exact h.toExact.doubly (h.ready s) al (h.wide j) jl (h.wide k) n

theorem two (h : d.Open) (ai : ∀ s : K, d.Acts s i) (ak : d.Acts k k)
    (ik : i ≠ k) (j : K) (ji : j ≠ i) : ∃ t, ¬Along (d.obs (d.b i)) (d.obs t) := by
  by_contra! all
  have wi := h.wide i
  have dep := kernel ((h.twice i).on (ai k)) (nonzero wi (nonzero wi (h.alive k)))
    ((h.twice i).off (diff ik.symm)) (lost (all (d.Mix i i)) ((h.one i).off (diff ik.symm)))
  have own : Along (d.A i (d.E k)) (d.E k) := dep.pull wi
  have flagLine := kernel (h.toExact.signal (h.ready k) (ai k) ji (h.wide j)).2
    (nonzero wi (nonzeroPair h.toExact k j))
    (h.toExact.signalOff (h.ready k) (ai k) ji (h.wide j) (diff ik.symm))
    (lost (all (d.U j)) ((h.one i).off (diff ik.symm)))
  have rel : Along (d.H j (d.E k)) (d.E k) := flagLine.pull wi
  have live := (d.response k (h.first k j)).mpr ak
  exact live (lost (all (d.G j d.y))
    ((own.trans (rel.symm (h.alive k))).kill ((h.one i).off (diff ik.symm))))


theorem full (h : d.Open) (ij : i ≠ j) : d.v i (d.b j) ≠ 0 := by
  intro e
  obtain ⟨k,ik,jk⟩ := last i j
  have ji := ij.symm
  have ai := h.exposed ij e ji
  have ak := h.exposed ij e jk
  have self : d.v j (d.b j) = 0 := by
    by_contra n
    exact h.dark ij e j (h.toExact.support (h.ready j) (h.wide j) n)
  have quiet : d.obs (d.b j) = 0 := by
    funext s
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := cover (h.wide j) v
    exact (h.one j).zero (h.ready s) (h.dark ij e s) p
  have nv : d.v j (d.Mix i j) ≠ 0 :=
    (h.toExact.atCorner ji.symm (h.wide j) (h.wide i) e).1
  have nb : d.b j ≠ 0 := fun n => (h.single j).nz (by rw [n,map_zero];rfl)
  have diffLine : ¬Along (d.b j) (d.Mix i j) := fun dep => nv (dep.kill self)
  obtain ⟨t,nt⟩ := h.two ai (ak k) ik j ji
  have first := seen ((h.one i).on (ai i))
  have small {z : W} (silent : d.obs z = 0) : ∃ a b : ℚ, z = a • d.b j + b • d.Mix i j := by
    obtain ⟨a,b,l,m,tz⟩ := spanFour (f := LinearMap.id) (a := d.b j) (b := d.Mix i j) nb diffLine quiet
      (h.invisible ji.symm) first nt z
    have test := congrArg d.obs tz
    simp only [map_add,map_smul,quiet,h.invisible ji.symm,silent,smul_zero,zero_add] at test
    obtain ⟨u,v⟩ := splitZero first nt test.symm
    exact ⟨a,b,by rw [tz,u,v,zero_smul,zero_smul,add_zero,add_zero]⟩
  have blank (s : K) : d.view s (d.Mix i j) (d.E j) = 0 := by
    have a := (h.one j).no i (diff ji.symm)
    have b := (h.one j).yes i
    rw [d.flag,e,zero_smul,add_zero] at b
    have na := nonzero (h.wide j) (h.alive i)
    have away : ¬ Along (d.A j (d.E i)) (d.A j (d.Y i)) := fun v =>
      (h.ready i).free (v.pull (h.wide j))
    have no : d.view s (d.B i (d.b j)) (d.A j (d.Y i)) = 0 :=
      Classical.byContradiction fun n => h.dark ij e s ((d.response s b).mp n)
    exact vanish na away (d.silence s a) no _
  have no (s : K) {z : W} (silent : d.obs z = 0) : d.view s z (d.E j) = 0 := by
    obtain ⟨r,t,eq⟩ := small silent
    have dead : d.view s (d.b j) (d.E j) = 0 := Classical.byContradiction fun n =>
      h.dark ij e s ((d.response s (h.single j)).mp n)
    rw [eq,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,dead,blank,smul_zero,smul_zero,add_zero]
  have line {m : K} (mi : m ≠ i) : Along (d.E j) (d.A i (d.E m)) := by
    have hit : d.view m (d.Mix m i) (d.A i (d.Y m)) ≠ 0 := (h.one i).on (ai m)
    exact kernel hit (h.alive j) (no m (h.invisible mi)) ((h.one i).off (diff mi))
  have fixed := line ji
  have dep := (fixed.symm (nonzero (h.wide i) (h.alive j))).trans (line ik.symm)
  exact h.toExact.notParallel (h.wide i) (h.wide j) (ai j) (ai k) (ak k) (ak j)
    (h.ready j) (h.ready k) ji.symm ik jk (dep.pull (h.wide i))


theorem active (h : d.Open) (s i : K) : d.Acts s i := by
  obtain ⟨j,aj⟩ := someActive (d.C (d.U s))
  obtain ⟨k,ik,jk⟩ := last i j
  exact h.toExact.doubly (h.ready s) aj (h.wide k) jk.symm (h.wide i) (h.full ik.symm)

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

theorem parallel (h : d.Open) (ij : i ≠ j) (nz : d.obs (d.c i) ≠ 0) :
    Along (d.obs (d.c i)) (d.obs (d.c j)) := by
  by_contra miss
  obtain ⟨k,ik,jk⟩ := last i j
  have e := (h.invisible ik).trans (h.invisible jk).symm
  rw [Mix,Mix,h.change,h.change,map_add,map_add,map_smul,map_smul] at e
  have t : d.q i (d.b k) • d.obs (d.c i) = d.q j (d.b k) • d.obs (d.c j) := by
    funext s
    exact add_left_cancel (congrFun e s)
  have ej : d.q j (d.b k) = 0 := by
    by_contra q
    apply miss
    refine ⟨(d.q j (d.b k))⁻¹ * d.q i (d.b k),?_⟩
    rw [mul_smul,t,inv_smul_smul₀ q]
  rw [ej,zero_smul] at t
  have ei : d.q i (d.b k) = 0 := Classical.byContradiction fun n => smul_ne_zero n nz t
  exact h.unequal ij ik jk
    (by rw [Mix,Mix,h.change,h.change,ei,ej,zero_smul,zero_smul])

theorem blankZero (h : d.Open) (i : K) : d.obs (d.B none (d.b i)) = 0 := by
  by_contra n
  obtain ⟨j,k,ij,ik,jk⟩ := three i
  have e := h.invisible ij.symm
  rw [Mix,h.change,map_add,map_smul] at e
  have nz : d.obs (d.c j) ≠ 0 := fun u => n (by rw [u,smul_zero,add_zero] at e; exact e)
  have link : Along (d.obs (d.c j)) (d.obs (d.B none (d.b i))) :=
    ⟨-d.q j (d.b i),by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e⟩
  obtain ⟨m,hm⟩ := (link.symm n).trans (h.parallel ij.symm nz)
  have wide : Along (d.obs (d.B none (d.b i))) (d.obs (d.Mix i i)) :=
    ⟨1 + d.q i (d.b i)*m,by rw [Mix,h.change,map_add,map_smul,hm,add_smul,one_smul,mul_smul]⟩
  obtain ⟨z,hit⟩ := h.blankAlive
  have stop (s : K) : d.D s (d.B none (d.b i)) (d.A i (d.A none z)) = 0 := by
    have a := d.silence s (h.edge i s).1
    have b := d.silence s (h.edge i s).2
    rw [d.erase] at b
    exact vanish (f := (d.D s (d.B none (d.b i))).comp ((d.A i).comp (d.A none)))
      (h.alive s) (h.ready s).free a b z
  have shared {s : K} (si : s ≠ i) :
      Along (d.A i (d.A none z)) (d.A i (d.A i (d.E s))) :=
    kernel ((h.twice i).on (h.active s i)) (nonzero (h.wide i) hit)
      (lost wide (stop s)) ((h.twice i).off (diff si))
  have dep := ((shared ij.symm).symm
    (nonzero (h.wide i) (nonzero (h.wide i) (h.alive j)))).trans (shared ik.symm)
  exact h.distinct jk ((dep.pull (h.wide i)).pull (h.wide i))

theorem common (h : d.Open) (ij : i ≠ j) : d.Mix i j = d.B none (d.b j) := by
  have e := h.invisible ij
  rw [Mix,h.change,map_add,map_smul,h.blankZero,zero_add] at e
  have nz : d.obs (d.c i) ≠ 0 := by
    intro z
    have hit := seen ((h.twice i).on (h.active i i))
    exact hit (by rw [h.change,map_add,map_smul,h.blankZero,z,smul_zero,add_zero])
  have zero : d.q i (d.b j) = 0 :=
    Classical.byContradiction fun n => smul_ne_zero n nz e
  rw [Mix,h.change,zero,zero_smul,add_zero]

theorem impossible (h : d.Open) : False :=
  h.unequal (by decide : (0 : K) ≠ 1) (by decide : (0 : K) ≠ 2) (by decide)
    ((h.common (by decide)).trans (h.common (by decide)).symm)

end Open
end Reader

namespace Reader

variable {d : Reader}

theorem Exact.edgeZero (h : d.Exact) (ready : d.Ready k) (i : K) (z : V) :
    d.D k (d.B none (d.b i)) (d.A i (d.A none z)) = 0 := by
  let f := (d.D k (d.B none (d.b i))).comp ((d.A i).comp (d.A none))
  have a : f (d.E k) = 0 := d.silence k (h.edge i k).1
  have b : d.D k (d.B none (d.b i)) (d.A i (d.A none (d.Y k))) = 0 := by
    rw [← d.erase]
    exact d.silence k (h.edge i k).2
  exact vanish (f := f) ready.nonzero ready.free a b z

theorem Exact.chan (h : d.Exact) (l : K) (off : d.U l ≠ d.U none)
    {s : I} {p : V} (zero : d.D s (d.U l) p = 0)
    (blank : d.D s (d.U none) p = 0) : d.D s (d.c l) p = 0 := by
  obtain ⟨r,e⟩ := h.early l
  have n : r ≠ 0 := fun t => off (by rw [e,t,zero_smul,add_zero])
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,blank,zero_add] at zero
  exact Classical.byContradiction fun t => smul_ne_zero n t zero

theorem Exact.unchanged (h : d.Exact) (l : K) (s : I) (p : V)
    (z : W) (zero : d.D s (d.c l) p = 0) :
    d.D s (d.B l z) p = d.D s (d.B none z) p := by
  rw [h.change,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    zero,smul_zero,add_zero]

theorem Exact.chanBack (h : d.Exact) (l : K) {s : I} {p : V} {z : W}
    (n : d.q l z ≠ 0) (zero : d.D s (d.B l z) p = 0)
    (blank : d.D s (d.B none z) p = 0) : d.D s (d.c l) p = 0 := by
  rw [h.change,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,blank,zero_add] at zero
  exact Classical.byContradiction fun t => smul_ne_zero n t zero

theorem Exact.chanRed (h : d.Exact) {z : W}
    (diff : d.v (some 0) z ≠ d.v none z) : d.q 0 z ≠ 0 := by
  obtain ⟨r,e⟩ := h.redRow
  intro t
  exact diff (by rw [e,t,mul_zero,add_zero])

theorem Exact.eqRed (h : d.Exact) {z : W}
    (e : d.q 0 z = 0) : d.v (some 0) z = d.v none z :=
  Classical.byContradiction fun n => h.chanRed n e

theorem Exact.held (h : d.Exact) (sj : ¬d.Wide j)
    (kj : k ≠ j) (inj : Injective (d.C (d.U k))) (hit : d.A j (d.E k) ≠ 0)
    (l : K) : Along (d.E j) (d.H l (d.E j)) := by
  have one := h.offAxis sj (diff kj) (h.alive k)
  have cmp := (thin sj hit (d.Y k)).map (d.H l)
  have test := (contrast cmp (h.tailOff j l k kj) (h.tail j l k)).2
  have dep := (one.dep test).pull inj
  exact dep.trans (((thin sj (h.alive j) (d.E k)).symm hit).map _)

structure Fork (d : Reader) (i j k : K) : Prop extends d.Exact where
  wi : d.Wide i
  sj : ¬d.Wide j
  wk : d.Wide k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Fork
variable {d : Reader}

theorem flip (h : d.Fork i j k) : d.Fork k j i :=
  ⟨h.toExact,h.wk,h.sj,h.wi,h.jk.symm,h.ik.symm,h.ij.symm⟩

theorem ready (h : d.Fork i j k) : d.Ready i := h.toExact.twoReady h.wk h.ik

theorem hiddenJ (h : d.Fork i j k) : ¬d.Acts i j :=
  fun act => act ⟨_,h.toExact.offAxis h.sj (diff h.ij) (h.alive i)⟩

theorem cross (h : d.Fork i j k) : d.v k (d.b i) ≠ 0 := by
  intro e
  exact h.hiddenJ ((h.toExact.atCorner h.ik.symm h.wi h.wk e).2 j h.ij)

theorem low (h : d.Fork i j k) (ready : d.Ready s) (off : ¬d.Acts s j) :
    d.D s (d.U k) (d.E j) = 0 := h.toExact.still ready off h.sj h.jk.symm h.wk

theorem fromThird (h : d.Fork i j k) (a : d.Acts j j) : d.Acts j i :=
  h.toExact.doubly (h.toExact.thinReady h.sj) a h.wk h.jk.symm h.wi h.cross

theorem witness (h : d.Fork i j k) (a : d.Acts j j) :
    ∃ p, d.C (d.U j) p k ≠ 0 ∧ d.C (d.U j) p i = 0 := by
  have ready := h.toExact.thinReady h.sj
  have ak := h.flip.fromThird a
  have kill := h.toExact.signalOff ready ak h.ik h.wi (diff h.jk)
  have n := nonzero h.wk (nonzeroPair h.toExact j i)
  have inj : ¬Injective (d.D j (d.U i)) := by
    intro keep
    exact nonzero keep n kill
  have nz := (h.toExact.signal ready a h.ij h.wi).2
  have dep := thin inj nz (d.A k (d.H i (d.Y j)))
  have scaled {a b : d.Zq j} {r t : ℚ} (nr : r ≠ 0) (na : a ≠ 0) (e : Along a b) :
      Along (r • a) (t • b) :=
    ((show Along a (r • a) from ⟨r,rfl⟩).symm (smul_ne_zero nr na)).trans
      (e.trans ⟨t,rfl⟩)
  have hj := (h.head j i).yes j
  have hk := (h.head k i).yes j
  let v := d.C (d.G j (d.G i (d.b j))) (d.A j (d.H i (d.Y j)))
  let w := d.C (d.G j (d.G i (d.b k))) (d.A k (d.H i (d.Y j)))
  let π := (LinearMap.range (d.C (d.U j))).mkQ
  have rel : Along (π v) (π w) := by
    change Along (d.view j (d.G j (d.G i (d.b j))) (d.A j (d.H i (d.Y j))))
      (d.view j (d.G j (d.G i (d.b k))) (d.A k (d.H i (d.Y j))))
    rw [d.erase,d.erase,h.toExact.mixWide ready h.ij h.wi,h.toExact.mixWide ready h.ik h.wi]
    exact scaled (h.toExact.firstHidden h.sj h.wi h.ij) nz dep
  obtain ⟨r,e⟩ := rel
  obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (show π (w - r • v) = 0 from by rw [map_sub,map_smul,e,sub_self])
  change Pure v j at hj
  change Pure w k at hk
  refine ⟨p,?_,?_⟩
  · rw [hp,Pi.sub_apply,Pi.smul_apply,hj.off h.jk,smul_zero,sub_zero]
    exact hk.on
  · rw [hp,Pi.sub_apply,Pi.smul_apply,hj.off h.ij.symm,hk.off h.ik.symm,
      smul_zero,sub_zero]

theorem injective (h : d.Fork i j k) (a : d.Acts j j) :
    Injective (d.C (d.U j)) := by
  obtain ⟨p,n,z⟩ := h.witness a
  obtain ⟨q,m,_⟩ := h.flip.witness a
  by_contra fail
  obtain ⟨r,e⟩ := thin fail (fun t => n (congrFun t k)) q
  exact m (by rw [e,Pi.smul_apply,z,smul_zero])

theorem apart (h : d.Fork i j k) (dead : d.E none = 0) :
    ¬Along (d.E j) (d.E i) := by
  intro dep
  obtain ⟨a,b,eq⟩ := h.edit i
  have line : Along a (d.E i) :=
    ⟨b d.x,by rw [E,eq,show d.A none d.x = 0 from dead,zero_add]⟩
  have rel := dep.trans (line.symm (h.alive i))
  have every (z : V) : Along (d.E j) z := by
    obtain ⟨p,rfl⟩ := cover h.wi z
    obtain ⟨r,t⟩ := h.toExact.thinLine h.sj dead p
    obtain ⟨m,e⟩ := rel
    exact ⟨r+b p*m,by rw [eq,t,e,add_smul,mul_smul]⟩
  exact h.toExact.outside h.sj (every d.a)

theorem blankDir (h : d.Fork i j k) (line : Along (d.E j) (d.E none)) :
    ∃ z, d.A none z ≠ 0 ∧ Along (d.E j) (d.A none z) := by
  by_cases dead : d.E none = 0
  · obtain ⟨z,n⟩ := h.blankAlive
    exact ⟨z,n,h.toExact.thinLine h.sj dead z⟩
  exact ⟨d.x,dead,line⟩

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
    rw [h.toExact.unchanged i s _ _ ci,← h.toExact.unchanged k s _ _ ck]
    exact h.flip.mixedPair ready _
  have f := kernel ((h.one i).on ai) (h.alive j) one ((h.one i).off ne)
  have g : Along (d.E j) (d.A i (d.A i (d.E s))) :=
    kernel ((h.twice i).on ai) (h.alive j) two ((h.twice i).off ne)
  have e := (f.symm (nonzero h.wi ready.nonzero)).trans g
  exact ⟨f.trans ((e.pull h.wi).symm (nonzero h.wi ready.nonzero)),
    g.trans ((f.symm (nonzero h.wi ready.nonzero)).map (d.A i))⟩

theorem redThin (h : d.Fork i j k) (a : d.Acts j j) : j = 0 := by
  by_contra n
  exact h.toExact.noFull n h.sj a (h.injective a)

theorem blankZero (h : d.Fork i j k) (a : d.Acts j j) : d.E none = 0 := by
  by_contra n
  have t := h.toExact.offAxis h.sj (s := none) (by simp) n
  have e : d.U j = d.U none := by rw [h.redThin a,h.red]
  exact a ⟨_,by rw [e];exact t⟩

theorem noThird (h : d.Fork i j k) : ¬d.Acts j j := by
  intro act
  have i0 : i ≠ 0 := fun n => h.ij (n.trans (h.redThin act).symm)
  have k0 : k ≠ 0 := fun n => h.jk ((h.redThin act).trans n.symm)
  have r : d.U j = d.U none := by rw [h.redThin act,h.red]
  have v : d.v none (d.b j) ≠ 0 := by
    rw [← h.shared i i0]
    exact h.toExact.firstHidden h.sj h.wi h.ij
  have n : d.v j (d.b j) = 0 := by
    by_contra m
    exact nonzero (h.injective act) (h.twiceLive j)
      (conserve (thin h.sj (h.twiceLive j) _) (h.one j).own ((h.one j).yes j) act m)
  have q : d.q j (d.b j) ≠ 0 := by
    have e : d.v j (d.b j) ≠ d.v none (d.b j) := fun t => v (t.symm.trans n)
    have line : d.v j = d.v (some 0) := by rw [h.redThin act]
    rw [line] at e
    have eq : d.q j = d.q 0 := by rw [h.redThin act]
    rw [eq]
    exact h.toExact.chanRed e
  have a : d.D k (d.B none (d.b j)) (d.E j) = 0 := by
    obtain ⟨z,nz⟩ := h.blankAlive
    have u := h.toExact.thinLine h.sj (h.blankZero act) z
    have e := (u.symm nz).map (d.A j)
    exact ((thin h.sj (h.alive j) (d.E j)).symm (h.twiceLive j)).kill
      (e.kill (h.toExact.edgeZero h.flip.ready j z))
  have byes : d.D k (d.G none (d.b j)) (d.E j) = 0 := by
    have test := (h.mid j none k).1
    have t : d.D k (d.G none (d.b j)) (d.A j (d.H none (d.Y k))) = 0 := by
      rw [← d.erase]
      exact Classical.byContradiction fun m => h.flip.hiddenJ ((d.response k test).mp m)
    exact ((thin h.sj (h.alive j) (d.H none (d.Y k))).symm (live test.nz)).kill t
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a,zero_add] at byes
  have t : d.D k (d.U none) (d.E j) = 0 :=
    Classical.byContradiction fun m => smul_ne_zero v m byes
  have cut {l : K} (lj : l ≠ j) : d.U l ≠ d.U none := by
    intro e
    have u := h.toExact.offAxis h.sj (diff lj) (h.alive l)
    exact act ⟨_,by rw [r,← e];exact u⟩
  have ci := h.toExact.chan i (cut h.ij) (h.flip.low h.flip.ready h.flip.hiddenJ) t
  have ck := h.toExact.chan k (cut h.jk.symm) (h.low h.flip.ready h.flip.hiddenJ) t
  have rep : d.D k (d.B j (d.b j)) (d.E j) = 0 :=
    ((thin h.sj (h.alive j) (d.E j)).symm (h.twiceLive j)).kill
      ((h.twice j).zero h.flip.ready h.flip.hiddenJ d.x)
  have cj := h.toExact.chanBack j q rep a
  have one : d.D k (d.b i) (d.E j) = 0 := by
    rw [b,h.toExact.unchanged i k _ _ ci,← h.toExact.unchanged j k _ _ cj]
    exact (h.one j).zero h.flip.ready h.flip.hiddenJ d.x
  have nz : d.v i (d.b i) ≠ 0 := by
    rw [h.shared i i0,← h.shared k k0]
    exact h.cross
  have lit := h.toExact.support h.flip.ready h.wi nz
  exact h.flip.apart (h.blankZero act)
    (h.collinear h.flip.ready lit (diff h.ik.symm) one ci ck).1

end Fork

structure Solo (d : Reader) (s : I) (i k : K) : Prop where
  ready : d.Ready s
  yes : d.Acts s i
  no : ¬d.Acts s k

namespace Fork
variable {d : Reader}

theorem dark (h : d.Fork i j k) (ready : d.Ready s) : ¬d.Acts s j := by
  by_cases e : s = some j
  · subst s
    exact h.noThird
  exact fun n => n ⟨_,h.toExact.offAxis h.sj e ready.nonzero⟩

theorem another (h : d.Fork i j k) (ready : d.Ready s) (off : ¬d.Acts s k) :
    d.Solo s i k := by
  refine ⟨ready,?_,off⟩
  obtain ⟨l,a⟩ := someActive (d.C (d.U s))
  have all : ∀ i j k l : K, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
  rcases all i j k l h.ij h.ik h.jk with e|e|e
  · exact e ▸ a
  · exact False.elim (h.dark ready (e ▸ a))
  · exact False.elim (off (e ▸ a))

theorem aligned (h : d.Fork i j k) (ready : d.Ready s)
    (ai : d.Acts s i) (ne : s ≠ some i) :
    Along (d.E j) (d.A i (d.H k (d.E s))) :=
  kernel (h.toExact.signal ready ai h.ik.symm h.wk).2 (h.alive j)
    (h.low ready (h.dark ready))
    (h.toExact.signalOff ready ai h.ik.symm h.wk ne)

theorem own (h : d.Fork i j k) (ai : d.Acts i i) :
    ¬Along (d.E j) (d.A i (d.H k (d.E i))) :=
  fun dep => h.toExact.signalOwn h.ready ai h.ik.symm h.wk
    (dep.kill (h.low h.ready h.hiddenJ))

theorem inactiveSelf (h : d.Fork i j k) (p : d.Solo s i k) :
    d.v k (d.b k) = 0 := by
  by_contra n
  exact p.no (h.toExact.support p.ready h.wk n)

theorem split (h : d.Fork i j k) (p : d.Solo s i k) :
    (i = 0 ∨ k = 0) ∧ d.U i ≠ d.U k := by
  constructor
  · by_cases i0 : i = 0
    · exact Or.inl i0
    right
    by_contra k0
    have e := h.inactiveSelf p
    rw [h.shared k k0,← h.shared i i0] at e
    exact h.flip.cross e
  intro e
  have n := (h.toExact.signal p.ready p.yes h.ik.symm h.wk).2
  rw [← e] at n
  exact n (h.toExact.shut p.ready p.no h.wk h.wi h.flip.cross _)

theorem omitted (h : d.Fork i j k) (p : d.Solo s i k) :
    d.D s (d.c i) (d.E j) = 0 ∧ d.D s (d.c k) (d.E j) = 0 := by
  have z := h.inactiveSelf p
  have cut := h.split p
  have a := h.flip.low p.ready (h.dark p.ready)
  have b := h.low p.ready (h.dark p.ready)
  have pa := h.mixedPair p.ready (d.E j)
  have pb := h.inactivePair p.ready p.no (d.E j)
  rcases cut.1 with e|e
  · subst i
    have miss : d.U k ≠ d.U none := fun t => cut.2 (h.red.trans t.symm)
    have blank : d.D s (d.U none) (d.E j) = 0 := by
      rw [h.red] at a
      exact a
    have ck := h.toExact.chan k miss b blank
    rw [h.toExact.unchanged k s _ _ ck] at pb
    have q := h.toExact.chanRed (z := d.b k)
      (fun r => h.flip.cross (r.trans (by rw [h.shared k h.ik.symm] at z;exact z)))
    exact ⟨h.toExact.chanBack 0 q pa pb,ck⟩
  subst k
  have miss : d.U i ≠ d.U none := fun t => cut.2 (t.trans h.red.symm)
  have blank : d.D s (d.U none) (d.E j) = 0 := by
    rw [h.red] at b
    exact b
  have ci := h.toExact.chan i miss a blank
  rw [h.toExact.unchanged i s _ _ ci] at pa
  have q := h.toExact.chanRed (z := d.b (some 0)) (fun r =>
    h.flip.cross (by rw [h.shared i h.ik,← r,z]))
  exact ⟨ci,h.toExact.chanBack 0 q pb pa⟩

theorem displaced (h : d.Fork i j k) (p : d.Solo s i k) (ne : s ≠ some i) :
    Along (d.E j) (d.E s) ∧ Along (d.E j) (d.A i (d.E j)) ∧
      Along (d.E j) (d.H k (d.E j)) := by
  obtain ⟨ci,ck⟩ := h.omitted p
  have one : d.D s (d.b i) (d.E j) = 0 := by
    rw [b,h.toExact.unchanged i s _ _ ci,← h.toExact.unchanged k s _ _ ck]
    obtain ⟨v,hv⟩ := cover h.wk (d.E j)
    rw [← hv]
    exact (h.one k).zero p.ready p.no v
  obtain ⟨r,t⟩ := h.collinear p.ready p.yes ne one ci ck
  have u := ((t.symm (nonzero h.wi (h.alive j))).trans (h.aligned p.ready p.yes ne)).pull h.wi
  exact ⟨r,t,u.trans ((r.symm p.ready.nonzero).map _)⟩

theorem soloOwn (h : d.Fork i j k) (p : d.Solo i i k)
    (n : d.v i (d.b i) = 0) (line : Along (d.E j) (d.E none)) :
    Along (d.E j) (d.A i (d.E j)) := by
  have t := (d.response i ((h.mid i none i).2.2 rfl)).mpr p.yes
  change d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at t
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at t
  have hit : d.D i (d.B none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 := by
    by_cases i0 : i = 0
    · have off := h.toExact.shut p.ready p.no h.wk h.wi h.flip.cross
      have u : d.U i = d.U none := by rw [i0,h.red]
      rwa [← u,off,smul_zero,add_zero] at t
    rw [h.shared i i0] at n
    rwa [n,zero_smul,add_zero] at t
  have dead := h.flip.mixedPair p.ready (d.E j)
  rw [h.toExact.unchanged k i _ _ (h.omitted p).2] at dead
  obtain ⟨z,nz,e⟩ := h.blankDir line
  exact kernel hit (h.alive j) dead (((e.symm nz).map (d.A i)).kill
    (h.toExact.edgeZero p.ready i z))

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

theorem compareZero (h : d.Fork i j k) {p : V} {z : W}
    (nz : d.C (d.c k) p ≠ 0) (a : d.C (d.B k z) p = 0)
    (b : d.C (d.B none z) p = 0) : d.q k z = 0 := by
  rw [h.change,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,b,zero_add] at a
  exact Classical.byContradiction fun n => smul_ne_zero n nz a

theorem compareLive (h : d.Fork i j k) {p : V} {z : W}
    (a : Pure (d.C (d.B k z) p) k) (b : d.C (d.B none z) p = 0) :
    d.q k z ≠ 0 ∧ Pure (d.C (d.c k) p) k := by
  rw [h.change,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,b,zero_add] at a
  exact ⟨fun n => a.nz (by rw [n,zero_smul]),Pure.back rfl a⟩

theorem redWide (h : d.Fork i j k) (tk : Along (d.E j) (d.E k))
    (tp : Along (d.E j) (d.E none)) (flag : Along (d.E j) (d.H k (d.E j))) :
    d.U k = d.U none ∧ Pure (d.C (d.c k) (d.E j)) k := by
  have n : d.E none ≠ 0 := fun dead => h.flip.apart dead tk
  have a : Pure (d.C (d.B k (d.G k d.y)) (d.E j)) k := by
    obtain ⟨_,e⟩ := (flag.trans (tk.map (d.H k))).map (d.C (d.B k (d.G k d.y)))
    exact Pure.back e (h.first k k)
  have b : d.C (d.B none (d.G k d.y)) (d.E j) = 0 :=
    ((flag.trans (tp.map _)).symm (nonzero (h.flagWide k) n)).kill (h.blankFirst k)
  have cut := (h.compareLive a b).2
  refine ⟨?_,cut⟩
  have off := (h.toExact.offAxis h.sj (diff h.jk.symm) (h.alive k)).off h.jk
  have zero := (h.toExact.offAxis h.sj (s := none) (by simp) n).off h.jk
  obtain ⟨m,e⟩ := h.early k
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    zero,zero_add] at off
  have t : m = 0 := Classical.byContradiction fun z => smul_ne_zero z cut.on off
  rw [e,t,zero_smul,add_zero]

theorem zone (h : d.Fork i j k) (tk : Along (d.E j) (d.E k))
    (tp : Along (d.E j) (d.E none)) (r : d.U k = d.U none) :
    Injective (d.C (d.U k)) := by
  have n : d.E none ≠ 0 := fun dead => h.flip.apart dead tk
  have off : ¬d.Acts k k := by
    intro lit
    have act : d.Acts none k := by
      change Active (d.C (d.U k)) k at lit
      rw [r] at lit
      exact lit
    have aligned := h.flip.aligned (h.toExact.blankReady n) act (by simp)
    exact h.flip.own lit (aligned.trans ((((tp.symm n).trans tk).map (d.H i)).map (d.A k)))
  have got : ∃ p, Pure (d.C (d.U k) p) k := Classical.byContradiction fun no => off no
  obtain ⟨_,hp⟩ := got
  exact distinctImage (h.toExact.offAxis h.sj (diff h.jk.symm) (h.alive k)) hp h.jk

theorem compareClean (h : d.Fork i j k) (tk : Along (d.E j) (d.E k))
    (tp : Along (d.E j) (d.E none)) (cut : d.C (d.c k) (d.E j) ≠ 0)
    {M : EndV} {z : W} (good : d.Clean i M z)
    (wide : Injective M) (keep : Along (d.E j) (M (d.E j))) : d.q k z = 0 := by
  have n : d.E none ≠ 0 := fun dead => h.flip.apart dead tk
  apply h.compareZero cut
  · exact ((keep.trans (tk.map M)).symm (nonzero wide (h.alive k))).kill
      (good.no k (diff h.ik.symm))
  exact ((keep.trans (tp.map M)).symm (nonzero wide n)).kill (good.no none (by simp))

theorem double (h : d.Fork i j k) (tk : Along (d.E j) (d.E k))
    (tp : Along (d.E j) (d.E none)) (fix : Along (d.E j) (d.A i (d.E j)))
    (flag : Along (d.E j) (d.H k (d.E j))) (late : k = 0) : False := by
  obtain ⟨r,cut⟩ := h.redWide tk tp flag
  have n : d.E none ≠ 0 := fun dead => h.flip.apart dead tk
  have f := h.toExact.held h.sj h.jk.symm (h.zone tk tp r)
    ((tk.symm (h.alive k)).move (h.twiceLive j)) i
  have vk := h.cross
  have z0 := h.compareClean tk tp cut.nz (h.one i) h.wi fix
  have vi : d.v i (d.b i) ≠ 0 := by
    have ne : i ≠ 0 := fun t => h.ik (t.trans late.symm)
    have w : d.v k (d.b i) = d.v none (d.b i) := by
      rw [late] at z0 ⊢
      exact h.toExact.eqRed z0
    rw [h.shared i ne,← w]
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

theorem apartCase (h : d.Fork i j k) (p : d.Solo s i k) (ne : s ≠ some i) : False := by
  obtain ⟨_,fix,flag⟩ := h.displaced p ne
  have move := fun t => h.commonFlag fix t flag
  have bring {l : I} (r : d.Ready l) (a : d.Acts l i) (li : l ≠ some i) :
      Along (d.E j) (d.E l) := by
    have e := (fix.trans (flag.map _)).symm (nonzero h.wi (nonzeroPair h.toExact j k))
    exact ((e.trans (h.aligned r a li)).pull h.wi).pull (h.flagWide k)
  have tp : Along (d.E j) (d.E none) := by
    by_cases n : d.E none = 0
    · exact ⟨0,by rw [n,zero_smul]⟩
    have r := h.toExact.blankReady n
    by_cases a : d.Acts none i
    · exact bring r a (by simp)
    exact False.elim (move (h.flip.displaced (h.flip.another r a) (by simp)).2.1)
  have tk : Along (d.E j) (d.E k) := by
    by_cases a : d.Acts k i
    · exact bring h.flip.ready a (diff h.ik.symm)
    exact False.elim (move (h.flip.soloOwn (h.flip.another h.flip.ready a)
      (h.inactiveSelf p) tp))
  have r := (h.redWide tk tp flag).1
  rcases (h.split p).1 with e|e
  · have u : d.U i = d.U none := by rw [e,h.red]
    exact (h.split p).2 (u.trans r.symm)
  exact h.double tk tp fix flag e

theorem must (h : d.Fork i j k) (ready : d.Ready s) (ne : s ≠ some k) :
    d.Acts s i := Classical.byContradiction fun off =>
  h.flip.apartCase (h.flip.another ready off) ne

theorem solo (h : d.Fork i j k) : d.Solo i i k := by
  have act := h.must h.ready (diff h.ik)
  refine ⟨h.ready,act,?_⟩
  intro lit
  have r := h.toExact.thinReady h.sj
  have e := h.flip.aligned r (h.flip.must r (diff h.ij.symm)) (diff h.jk)
  have f := h.flip.aligned h.ready lit (diff h.ik)
  have same := (((e.symm (nonzero h.wk (nonzeroPair h.toExact j i))).trans f).pull
    h.wk).pull (h.flagWide i)
  have a := h.aligned r (h.must r (diff h.jk)) (diff h.ij.symm)
  exact h.own act (a.trans ((same.map (d.H k)).map (d.A i)))

theorem endBlank (h : d.Fork i j k) : d.E none = 0 := by
  by_contra n
  have r := h.toExact.blankReady n
  rcases (h.split h.solo).1 with e|e
  · have u : d.U i = d.U none := by rw [e,h.red]
    exact h.solo.no (by change Active (d.C (d.U i)) k;rw [u];exact h.flip.must r (by simp))
  have u : d.U k = d.U none := by rw [e,h.red]
  exact h.flip.solo.no (by change Active (d.C (d.U k)) i;rw [u];exact h.must r (by simp))

theorem impossible (h : d.Fork i j k) : False := by
  have t : Along (d.E j) (d.E none) := ⟨0,by rw [h.endBlank,zero_smul]⟩
  have fix := h.soloOwn h.solo (h.flip.inactiveSelf h.flip.solo) t
  have fix' := h.flip.soloOwn h.flip.solo (h.inactiveSelf h.solo) t
  have ready := h.toExact.thinReady h.sj
  have e := h.aligned ready (h.must ready (diff h.jk)) (diff h.ij.symm)
  exact h.commonFlag fix fix' (((fix.symm (nonzero h.wi (h.alive j))).trans e).pull h.wi)

end Fork
end Reader

namespace Reader.Twin

variable {d : Reader}

theorem earlyWide (h : d.Twin i j k) : k ≠ 0 :=
  fun e => h.different (by rw [e,h.red])

theorem hold (h : d.Twin i j k) (l : K) :
    Along (d.E i) (d.H l (d.E i)) := by
  by_cases a : d.A i (d.E none) = 0
  · have nz : d.A i (d.E k) ≠ 0 := fun b =>
      h.different (h.sameK (kernel (h.twiceLive i) h.start a b))
    exact h.held l (h.alive k) (diff h.ik.symm) (diff h.jk.symm) nz
  exact h.held l h.start (by simp) (by simp) a

theorem hits (h : d.Twin i j k) : d.A i (d.E j) ≠ 0 :=
  fun e => h.toExact.unfixed h.sj e (h.flip.hold i)

theorem low (h : d.Twin i j k) : ¬d.Acts none i :=
  fun a => a ⟨_,h.toExact.offAxis h.si (by simp) h.start⟩

theorem shut (h : d.Twin i j k) (v : d.v l (d.b i) ≠ 0)
    (n : d.A i (d.E l) ≠ 0) : d.D none (d.U l) (d.E i) = 0 := by
  have a : d.D none (d.U l) (d.A i (d.E l)) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero v t
      (h.toExact.inactive (h.toExact.blankReady h.start) h.low l d.x)
  exact ((thin h.si (h.alive i) (d.E l)).symm n).kill a

theorem off (h : d.Twin i j k) : d.v none (d.b i) ≠ 0 := by
  rw [← h.shared k h.earlyWide]
  exact h.toExact.firstHidden h.si h.wk h.ik.symm

theorem lowWide (h : d.Twin i j k) : d.D none (d.U k) (d.E i) = 0 :=
  h.toExact.still (h.toExact.blankReady h.start) h.low h.si h.ik.symm h.wk

theorem lowThin (h : d.Twin i j k) (i0 : i ≠ 0) (z : V) :
    d.D none (d.U i) z = 0 := by
  have a : d.v i (d.b i) ≠ 0 := by rw [h.shared i i0];exact h.off
  have b : d.v i (d.b j) ≠ 0 := by rw [h.shared i i0];exact h.flip.off
  exact vanish (h.alive i) h.ne (h.shut a (h.twiceLive i))
    (h.flip.shut b h.flip.hits) z

theorem earlyLine (h : d.Twin i j k) (i0 : i ≠ 0) :
    Along (d.E none) (d.E i) := by
  by_contra miss
  exact h.sees miss (h.lowThin i0 _)

end Reader.Twin

namespace Reader

structure LastPair (d : Reader) (i j k : K) : Prop extends d.Twin i j k where
  lastI : i = 0

namespace LastPair
variable {d : Reader}

theorem j0 (h : d.LastPair i j k) : j ≠ 0 :=
  fun e => h.ij (h.lastI.trans e.symm)

theorem line (h : d.LastPair i j k) : Along (d.E j) (d.E none) :=
  (h.toTwin.flip.earlyLine h.j0).symm (h.alive j)

theorem away (h : d.LastPair i j k) : ¬ Along (d.E none) (d.E i) :=
  fun t => h.toTwin.flip.ne (h.line.trans t)

theorem diffU (h : d.LastPair i j k) : d.U j ≠ d.U none := by
  intro eq
  have m := h.toTwin.sees h.away
  rw [(h.toTwin.sameU h.away).trans eq.symm] at m
  exact m (h.toTwin.flip.lowThin h.j0 _)

theorem leftJ (h : d.LastPair i j k) : d.v i (d.b j) ≠ 0 := by
  intro e
  have n : d.A j (d.A i (d.E j)) ≠ 0 :=
    ((thin h.si (h.alive i) (d.E j)).symm h.hits).move h.toTwin.flip.hits
  have a := (h.head j i).own
  rw [d.flag,e,zero_smul,add_zero] at a
  exact a.nz ((thin h.sj n (d.H i (d.E j))).kill ((h.wrong i j h.ij).kept j))

theorem leftK (h : d.LastPair i j k) : d.v i (d.b k) ≠ 0 := by
  intro e
  exact h.toTwin.displaced h.away ((h.toExact.offset (h.toExact.blankReady h.start)
    h.blankActive h.wk h.ik (by simp)).mp (by rw [e,zero_smul]))

theorem lowU (h : d.LastPair i j k) : d.D none (d.U none) (d.E j) = 0 := by
  have z := h.toTwin.flip.shut h.leftJ h.toTwin.flip.hits
  rw [h.toTwin.sameU h.away] at z
  exact z

theorem keep (h : d.LastPair i j k) : Along (d.E j) (d.A k (d.E j)) := by
  have cj := h.toExact.chan j h.diffU (h.toTwin.flip.lowThin h.j0 (d.E j)) h.lowU
  have ck := h.toExact.chan k h.different h.toTwin.flip.lowWide h.lowU
  have z : d.D none (d.b k) (d.E j) = 0 := by
    rw [b,h.toExact.unchanged k none _ _ ck,← h.toExact.unchanged j none _ _ cj]
    exact (h.one j).zero (h.toExact.blankReady h.start) h.toTwin.flip.low d.x
  have a := kernel ((h.one k).on h.blankActive) (h.alive j) z
    ((h.one k).off (s := none) (by simp))
  exact a.trans ((h.line.symm h.start).map (d.A k))

theorem notLine (h : d.LastPair i j k) : ¬ Along (d.E j) (d.E k) :=
  fun rel => h.different (h.toTwin.sameK ((h.line.symm h.start).trans rel))

theorem notY (h : d.LastPair i j k) (l : K) : ¬Along (d.E j) (d.Y l) := by
  intro t
  have x := (((h.toTwin.flip.hold l).symm (nonzeroPair h.toExact j l)).trans t).pull
    (h.flagWide l)
  exact h.notLine (h.keep.trans (x.map _))

theorem lowJ (h : d.LastPair i j k) : d.C (d.U j) (d.E j) i = 0 :=
  h.toExact.selfOff h.sj h.j0 h.ij.symm

theorem lowK (h : d.LastPair i j k) : d.C (d.U k) (d.E j) i = 0 :=
  (h.toExact.offAxis h.sj (diff h.jk.symm) (h.alive k)).off h.ij.symm

theorem shield (h : d.LastPair i j k) {l : K} (a : d.U l ≠ d.U none)
    (b : d.C (d.U l) (d.E j) i = 0) {z : W}
    (no : d.C (d.B none z) (d.E j) = 0) : d.C (d.B l z) (d.E j) i = 0 := by
  obtain ⟨r,e⟩ := h.early l
  have nz : r ≠ 0 := fun t => a (by rw [e,t,zero_smul,add_zero])
  have t := (h.toExact.offAxis h.sj (s := none) (by simp) h.start).off h.ij.symm
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    t,zero_add] at b
  have zero : d.C (d.c l) (d.E j) i = 0 :=
    Classical.byContradiction fun m => smul_ne_zero nz m b
  rw [h.change,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,no,zero,smul_zero,add_zero]
  rfl

theorem clean (h : d.LastPair i j k) {M : EndV} {z : W}
    (good : d.Clean k M z) (wide : Injective M) (holds : Along (d.E j) (M (d.E j))) :
    d.C (d.B k z) (d.E i) i = 0 ∧ d.v none z = 0 := by
  have no : d.C (d.B none z) (d.E j) = 0 :=
    ((holds.trans (h.line.map M)).symm (nonzero wide h.start)).kill (good.no none (by simp))
  have a := h.shield h.different h.lowK no
  have b : d.C (d.G k z) (d.E j) i = 0 := by
    rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      Pi.add_apply,Pi.smul_apply,a,h.lowK,smul_zero,zero_add]
  have pull {p : V} (away : ¬ Along (d.E j) p) : ¬Along (d.E j) (M p) := by
    intro dep
    exact away ((((holds.symm (nonzero wide (h.alive j))).trans dep)).pull wide)
  have f : d.C (d.B k z) (d.E i) i = 0 :=
    vanish (f := (LinearMap.proj i).comp (d.C (d.B k z))) (h.alive j)
      (pull h.notLine) a (good.own.off h.ik.symm) _
  have g : d.C (d.G k z) (d.E i) i = 0 :=
    vanish (f := (LinearMap.proj i).comp (d.C (d.G k z))) (h.alive j)
      (pull (h.notY k)) b ((good.yes k).off h.ik.symm) _
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    f,zero_add,h.shared k h.earlyWide] at g
  have n := (h.toExact.offAxis h.si (diff h.ik.symm) (h.alive k)).on
  exact ⟨f,Classical.byContradiction fun m => smul_ne_zero m n g⟩

theorem clear (h : d.LastPair i j k) : d.v none (d.b k) = 0 :=
  (h.clean (h.one k) h.wk h.keep).2

theorem rightJ (h : d.LastPair i j k) :
    d.C (d.B j (d.b k)) (d.E i) i = 0 := by
  have no : d.C (d.B none (d.b k)) (d.E j) = 0 :=
    ((h.keep.trans (h.line.map _)).symm (nonzero h.wk h.start)).kill
      ((h.one k).no none (by simp))
  have a := h.shield h.diffU h.lowJ no
  have b := ((h.one k).yes j).off h.ik.symm
  rw [d.flag,h.shared j h.j0,h.clear,zero_smul,add_zero] at b
  have away : ¬Along (d.E j) (d.A k (d.Y j)) := fun e =>
    h.notY j (((h.keep.symm (nonzero h.wk (h.alive j))).trans e).pull h.wk)
  exact vanish (f := (LinearMap.proj i).comp (d.C (d.B j (d.b k)))) (h.alive j)
    away a b _

theorem gone (h : d.LastPair i j k) {s : I} (inj : Injective (d.C (d.U s)))
    {l m : K} (sl : ¬d.Wide l) (lm : l ≠ m)
    (n : d.A l (d.E s) ≠ 0) (liveM : d.A m (d.A l (d.Y s)) ≠ 0) :
    d.v s (d.B l (d.b m)) = 0 := by
  have dep := (thin sl n (d.Y s)).map (d.A m)
  have a : d.C (d.B s (d.B l (d.b m))) (d.A m (d.A l (d.Y s))) = 0 :=
    dep.kill ((h.wrong l m lm).kept s)
  have b : d.C (d.G s (d.B l (d.b m))) (d.A m (d.A l (d.Y s))) = 0 :=
    (h.wrong l m lm).mark s
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a,zero_add] at b
  exact Classical.byContradiction fun t => smul_ne_zero t (nonzero inj liveM) b

theorem inj (h : d.LastPair i j k) : Injective (d.C (d.U none)) :=
  distinctImage (h.toExact.offAxis h.si (by simp) h.start)
    (h.toExact.offAxis h.sj (by simp) h.start) h.ij

theorem hitJ (h : d.LastPair i j k) : d.A j (d.E none) ≠ 0 :=
  (h.line.symm h.start).move (h.twiceLive j)

theorem hitI (h : d.LastPair i j k) : d.A i (d.E none) ≠ 0 :=
  (h.line.symm h.start).move h.hits

theorem zeroJ (h : d.LastPair i j k) : d.v none (d.B j (d.b k)) = 0 :=
  h.gone h.inj h.sj h.jk h.hitJ (nonzero h.wk (live ((h.one j).yes none).nz))

theorem vanishU (h : d.LastPair i j k) : d.v none (d.U none) = 0 := by
  have a := h.gone h.inj h.si h.ik h.hitI
    (nonzero h.wk (live ((h.one i).yes none).nz))
  have b := (h.clean (h.head k i) (h.wk.comp (h.flagWide i))
    (h.keep.trans ((h.toTwin.flip.hold i).map _))).2
  rw [d.flag,map_add,map_smul,a,zero_add,h.toTwin.sameU h.away] at b
  exact Classical.byContradiction fun t => smul_ne_zero h.leftK t b

theorem seeJ (h : d.LastPair i j k) : d.v none (d.U j) ≠ 0 := by
  have n : d.A i (d.A j (d.Y none)) ≠ 0 :=
    ((thin h.sj (h.alive j) (d.Y none)).symm (live ((h.one j).yes none).nz)).move h.hits
  have a := h.gone h.inj h.sj h.ij.symm h.hitJ n
  have b : d.A i (d.H j (d.E none)) ≠ 0 :=
    (((h.toTwin.flip.hold j).trans (h.line.map _)).symm
      (nonzero (h.flagWide j) h.start)).move h.hits
  have c := (contrast (thin h.si b (d.H j (d.Y none)))
    ((h.head i j).no none (by simp)) ((h.head i j).yes none)).1
  intro t
  exact c (by rw [d.flag,map_add,map_smul,a,t,smul_zero,add_zero])

def taps (d : Reader) (i : K) : W →ₗ[ℚ] (ℚ × ℚ) :=
  ((LinearMap.proj i).comp (d.C.flip (d.E i))).prod (d.v none)

def rowK (d : Reader) (k : K) : W →ₗ[ℚ] V →ₗ[ℚ] ℚ where
  toFun z := (LinearMap.proj k).comp (d.C z)
  map_add' := by intro z t; ext p; simp
  map_smul' := by intro a z; ext p; simp

theorem leftRank (h : d.LastPair i j k) : taps d i (d.U none) ≠ 0 ∧
    ¬Along (taps d i (d.U none)) (taps d i (d.U j)) := by
  constructor
  · intro e
    exact (h.toExact.offAxis h.si (s := none) (by simp) h.start).on (congrArg Prod.fst e)
  rintro ⟨m,e⟩
  have t : d.v none (d.U j) = m • d.v none (d.U none) := congrArg Prod.snd e
  exact h.seeJ (by rw [t,h.vanishU,smul_zero])

theorem bright (h : d.LastPair i j k) {l : K} (no : ∀ p, d.C (d.U l) p k = 0) :
    rowK d k (d.B l (d.b k)) (d.A k (d.Y l)) ≠ 0 := by
  have n := ((h.one k).yes l).on
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    no,smul_zero,add_zero] at n
  exact n

theorem rightRank (h : d.LastPair i j k) : rowK d k (d.B i (d.b k)) ≠ 0 ∧
    ¬Along (rowK d k (d.B i (d.b k))) (rowK d k (d.B j (d.b k))) := by
  constructor
  · intro e
    exact h.bright h.leftOff (by rw [e];rfl)
  rintro ⟨m,e⟩
  have a : rowK d k (d.B i (d.b k)) (d.A k (d.E i)) = 0 :=
    congrFun ((h.one k).no i (diff h.ik)) k
  have b : rowK d k (d.B j (d.b k)) (d.A k (d.E j)) = 0 :=
    congrFun ((h.one k).no j (diff h.jk)) k
  have c : rowK d k (d.B j (d.b k)) (d.A k (d.E i)) = 0 := by
    rw [e,LinearMap.smul_apply,a,smul_zero]
  exact h.ne ((kernel (h.bright h.toTwin.flip.leftOff)
    (nonzero h.wk (h.alive i)) c b).pull h.wk)

theorem detect (h : d.LastPair i j k) (z : W) (f : taps d i z = 0)
    (g : rowK d k z = 0) : z = 0 := by
  have a : rowK d k (d.U none) = 0 := LinearMap.ext h.blankOff
  have b : rowK d k (d.U j) = 0 := LinearMap.ext h.toTwin.flip.leftOff
  obtain ⟨p,q,r,t,e⟩ := spanFour h.leftRank.1 h.leftRank.2 a b h.rightRank.1 h.rightRank.2 z
  have test := congrArg (rowK d k) e
  simp only [map_add,map_smul,g,a,b,smul_zero,zero_add] at test
  obtain ⟨u,v⟩ := splitZero h.rightRank.1 h.rightRank.2 test.symm
  rw [u,v,zero_smul,zero_smul,add_zero,add_zero] at e
  have hit := congrArg (taps d i) e
  rw [map_add,map_smul,map_smul,f] at hit
  obtain ⟨m,n⟩ := splitZero h.leftRank.1 h.leftRank.2 hit.symm
  rw [e,m,n,zero_smul,zero_smul,add_zero]

theorem matchRight (h : d.LastPair i j k) : d.B j (d.b k) = d.B k (d.b k) := by
  have left := (h.clean (h.one k) h.wk h.keep).1
  obtain ⟨_,right⟩ := h.clean (h.twice k) (h.wk.comp h.wk)
    (h.keep.trans (h.keep.map _))
  apply sub_eq_zero.mp
  apply h.detect
  · rw [map_sub,sub_eq_zero]
    exact Prod.ext (h.rightJ.trans left.symm) (h.zeroJ.trans right.symm)
  rw [map_sub,sub_eq_zero]
  apply LinearMap.ext
  intro p
  exact (h.toTwin.row h.toTwin.flip.leftOff h.diffU p).trans
    (h.toTwin.row h.toTwin.rightOff h.toTwin.different p).symm

theorem impossible (h : d.LastPair i j k) : False := by
  have inj : Injective (d.C (d.U i)) := by
    rw [h.toTwin.sameU h.away]
    exact h.inj
  have z := h.gone inj h.sj h.jk h.toTwin.flip.hits
    (nonzero h.wk (live ((h.one j).yes i).nz))
  have a : d.C (d.B i (d.B j (d.b k))) (d.A k (d.A j (d.E i))) = 0 :=
    (h.wrong j k h.jk).kept i
  have b : d.C (d.B i (d.B k (d.b k))) (d.A k (d.A k (d.E i))) = 0 :=
    (h.twice k).no i (diff h.ik)
  have c := ((h.twice k).yes i).nz
  rw [← h.matchRight] at b c
  rw [d.flag,z,zero_smul,add_zero] at c
  have dep := (kernel c (nonzero h.wk h.toTwin.flip.hits) a b).pull h.wk
  have line := (thin h.sj (h.alive j) (d.E i)).trans dep
  exact h.toTwin.flip.ne (((h.keep.symm (nonzero h.wk (h.alive j))).trans line).pull h.wk)

end LastPair

theorem Twin.impossible {d : Reader} (h : d.Twin i j k) : False := by
  by_cases a : i = 0
  · exact LastPair.impossible (i := i) (j := j) (k := k) ⟨h,a⟩
  by_cases b : j = 0
  · exact LastPair.impossible (i := j) (j := i) (k := k) ⟨h.flip,b⟩
  exact h.ne (((h.earlyLine a).symm (h.alive i)).trans (h.flip.earlyLine b))

end Reader

theorem Reader.Exact.finish {d : Reader} (h : d.Exact) : False := by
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
  by_cases red : i = 0
  · have j0 : j ≠ 0 := fun e => ij (red.trans e.symm)
    exact h.notThree j0 wj si wk ij.symm jk ik
  exact h.notThree red si wj wk ij ik jk

def FC (i : I) : L := (i,false)
def GC (i : I) : L := (i,true)
def DC : L := (none,false)
def UC : L := (none,true)

def legal (w : List L) :=
  (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3

def good (w : List L) (k : K) := ∀ e ∈ w, e.2 = true ∨ e.1 = some k

def run {E : Type} [AddCommGroup E] [Module ℚ E] (A : L → E →ₗ[ℚ] E)
    (x : E) (w : List L) := w.foldl (fun t e => A e t) x

def Check (A : L → EndV) (B : L → EndW) (x : V) (y : W) (C : Output) :=
  ∀ w, legal w → ∀ k, C (run B y w.reverse) (run A x w) k ≠ 0 ↔ good w k

section FiniteTests

variable {A : L → EndV} {B : L → EndW} {x : V} {y : W} {C : Output}

theorem Check.yes (h : Check A B x y C) (w : List L) (hw : legal w) (i : K)
    (test : ∀ k, good w k ↔ i = k) : Pure (C (run B y w.reverse) (run A x w)) i :=
  fun k => (h w hw k).trans (test k)

theorem Check.no (h : Check A B x y C) (w : List L) (hw : legal w)
    (test : ∀ k, ¬good w k) : C (run B y w.reverse) (run A x w) = 0 := by
  funext k
  exact Classical.byContradiction fun n => test k ((h w hw k).mp n)

end FiniteTests



namespace Reader

def left (d : Reader) : L → EndV
  | (s,false) => d.A s
  | (s,true) => d.H s

def right (d : Reader) : L → EndW
  | (s,false) => d.B s
  | (s,true) => d.G s

variable {d : Reader}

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
    (edit : ∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ), ∀ z, d.A i z = d.A none z + b z • a)
    (change : ∀ (i : K) z, d.B i z = d.B none z + d.q i z • d.c i)
    (early : ∀ i : K, ∃ t : ℚ, d.U i = d.U none + t • d.c i)
    (red : d.U (some 0) = d.U none)
    (shared : ∀ i : K, i ≠ 0 → d.v i = d.v none)
    (redRow : ∃ h : ℚ, ∀ z, d.v (some 0) z = d.v none z + h * d.q 0 z) : d.Exact where
  late := late
  edit := edit
  change := change
  early := early
  red := red
  shared := shared
  redRow := redRow
  blankFirst l := h.no [FC none,GC l] (by simp [legal,FC,GC]) (by simp [good,FC,GC])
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

def form (C : K → Fin 2 → Z 4) (y : W) : V →ₗ[ℚ] X where
  toFun x k := ∑ i, ∑ j, (C k i j : ℚ) * x i * y j
  map_add' x z := by
    funext k
    simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def output (C : K → Fin 2 → Z 4) : Output where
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


theorem transferTests {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4}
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
    (one : ∀ i, r i ≤ 1) (late : ∀ i, r i ≤ p i) :
    ∃ (u : V) (w : I → V →ₗ[ℚ] ℚ),
      (∀ i z, action (A (GC i)) z = action (A (FC i)) z + w i z • u) ∧
      (∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ),
        ∀ z, action (A (FC i)) z = action (A DC) z + b z • a) := by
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
  refine ⟨liftZ u,w,wh,?_⟩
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


theorem fitRight {B : L → Mat 4} {s t : K → ℕ} (b : fit 4 B s t)
    (two : ∀ i, s i = 1) (early : ∀ i, i ≠ 0 → t i = 0) (red : t 0 = 1) :
    ∃ (U : I → W) (v : I → W →ₗ[ℚ] ℚ) (c : K → W) (q : K → W →ₗ[ℚ] ℚ),
      (∀ i z, action (B (GC i)) z = action (B (FC i)) z + v i z • U i) ∧
      (∀ (i : K) z, action (B (FC i)) z = action (B DC) z + q i z • c i) ∧
      (∀ i : K, ∃ h : ℚ, U i = U none + h • c i) ∧
      U (some 0) = U none ∧ (∀ i : K, i ≠ 0 → v i = v none) ∧
      (∃ h : ℚ, ∀ z, v (some 0) z = v none z + h * q 0 z) := by
  obtain ⟨u,v,sw,ch⟩ := b
  obtain ⟨a,cha⟩ := Classical.axiomOfChoice ch
  obtain ⟨b,chb⟩ := Classical.axiomOfChoice cha
  obtain ⟨h,col⟩ := Classical.axiomOfChoice chb
  let U : I → W
    | none => liftZ u
    | some i => if i = 0 then liftZ u
      else liftZ (fun m => u m + h i 0 * a i 0 m)
  let f : I → W →ₗ[ℚ] ℚ
    | none => dot v
    | some i => if i = 0 then dot (fun n => v n + h 0 0 * b 0 0 n) else dot v
  refine ⟨U,f,fun i => liftZ (a i 0),fun i => dot (b i 0),?_,?_,?_,by simp [U],?_,?_⟩
  · rintro (_|i)
    · exact update sw
    by_cases i0 : i = 0
    · subst i
      simp only [U,f,ite_true]
      apply update
      intro m n
      simpa [FC,GC,red,two,Fin.sum_univ_two] using (col 0 m n).2
    simp only [U,f,ite_eq_right i0]
    apply update
    intro m n
    simpa [FC,GC,early i i0,two,Fin.sum_univ_two] using (col i m n).2
  · intro i
    apply update
    intro m n
    simpa [FC,DC,two,Fin.sum_univ_two] using (col i m n).1
  · intro i
    by_cases i0 : i = 0
    · exact ⟨0,by simp [U,i0]⟩
    refine ⟨(h i 0 : ℚ),?_⟩
    funext m
    simp [U,i0,liftZ]
  · intro i i0
    simp [f,i0]
  · refine ⟨(h 0 0 : ℚ),?_⟩
    intro z
    simp only [f,ite_true,dot,LinearMap.coe_mk,AddHom.coe_mk,Int.cast_add,Int.cast_mul,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem coordinate {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit 4 B s t)
    (one : ∀ i, r i ≤ 1) (late : ∀ i, r i ≤ p i)
    (two : ∀ i, s i = 1) (early : ∀ i, i ≠ 0 → t i = 0) (red : t 0 = 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,w,hw,ed⟩ := fitLeft a one late
  obtain ⟨U,v,c,q,hv,ch,hc,hr,hs,hh⟩ := fitRight b two early red
  let d : Reader :=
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
  exact (Reader.ofTests h hw ed ch hc hr hs hh).finish

end Mixer

set_option maxHeartbeats 3200000 in
theorem OG.Sea882df6b7bfa3645b5f0d490aa347c4 : let V := fun n : ℕ => Fin n → ℤ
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
  (let k := run 2 A x [(some 0,false)]
   let d := run 2 A x [(some 0,true)]
   k 0 * d 1 ≠ k 1 * d 0) ∧
  fit 2 A ![1,1,1] ![1,1,1] ∧
  fit 4 B ![1,1,1] ![1,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M L fit run
  rintro ⟨A,B,x,y,C,_,_,_,ha,hb,test⟩
  apply Mixer.coordinate (x := x) (y := y) (C := C) ha hb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact test
