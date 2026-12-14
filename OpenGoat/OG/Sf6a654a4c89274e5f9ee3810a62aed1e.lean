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

namespace EarlyTriple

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
  v : W →ₗ[ℚ] ℚ
  c : K → W
  q : K → W →ₗ[ℚ] ℚ
  a : V
  r : I → V →ₗ[ℚ] ℚ
  x : V
  y : W
  C : Output

namespace Reader
variable (d : Reader)

def G (s : I) : EndW := d.B s + d.v.smulRight (d.U s)
theorem flag (s : I) (z : W) : d.G s z = d.B s z + d.v z • d.U s := rfl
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
    d.v z ≠ 0 ∧ Pure (d.C (d.U s) p) i := by
  have eq := dep.kill no
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,eq,
    zero_add] at yes
  have nz : d.v z ≠ 0 := fun e => yes.nz (by rw [e,zero_smul])
  obtain ⟨r,t⟩ := dep
  rw [t,map_smul,smul_smul] at yes
  exact ⟨nz,Pure.back rfl yes⟩

theorem conserve {p q : V} (dep : Along p q)
    (no : Pure (d.C (d.B s z) p) i) (yes : Pure (d.C (d.G s z) q) i)
    (act : d.Acts s i) (nz : d.v z ≠ 0) : d.C (d.U s) p = 0 := by
  obtain ⟨r,e⟩ := dep
  rw [e,map_smul] at yes
  have marked := Pure.back rfl yes
  by_contra fail
  apply act
  refine ⟨p,Pure.forward ?_ no fail⟩
  obtain ⟨c,eq⟩ := no.dep marked
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at eq
  have rel : d.v z • d.C (d.U s) p = (c-1) • d.C (d.B s z) p := by
    rw [sub_smul,one_smul,← eq,add_sub_cancel_left]
  exact ⟨(d.v z)⁻¹*(c-1),by rw [mul_smul,← rel,inv_smul_smul₀ nz]⟩

theorem nonzeroPair (h : d.Exact) (i : K) (l : I) : d.H l (d.E i) ≠ 0 :=
  live (h.first i l).nz


theorem Exact.flagWide (h : d.Exact) (l : I) : Injective (d.H l) := by
  by_contra fail
  have dep (s i : K) :
      Along (d.A i (d.H l (d.E s))) (d.A i (d.H l (d.Y s))) :=
    (thin fail (nonzeroPair h s l) _).map _
  have bad {s i : K} (si : s ≠ i) :=
    contrast (dep s i) ((h.mid i l s).2.1 si) (h.mid i l s).1
  have one := bad (by decide : (0 : K) ≠ 1)
  have two := bad (by decide : (0 : K) ≠ 2)
  have inj := distinctImage one.2 two.2 (by decide)
  have act := missThird one.2 two.2 (by decide) (by decide : (1 : K) ≠ 0) (by decide)
  have own := (h.mid 0 l 0).2.2 rfl
  have zero := conserve (dep 0 0) own (h.mid 0 l 0).1 act
    (bad (by decide : (1 : K) ≠ 0)).1
  exact nonzero inj (live own.nz) zero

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

theorem Exact.thinChange (h : d.Exact) (si : ¬d.Wide i) :
    d.v (d.b i) ≠ 0 ∨ d.v (d.G i (d.b i)) ≠ 0 := by
  obtain ⟨j,ij,_⟩ := last i i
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

theorem Exact.noFull (h : d.Exact) (si : ¬d.Wide i) (act : d.Acts i i) :
    ¬Injective (d.C (d.U i)) := by
  intro inj
  rcases h.thinChange si with n | n
  · have a := (h.one i).own
    exact nonzero inj (live a.nz)
      (conserve (thin si (h.twiceLive i) _) a ((h.one i).yes i) act n)
  have a := (h.head i i).own
  have nz : d.A i (d.H i (d.E i)) ≠ 0 := live a.nz
  exact nonzero inj nz
    (conserve (thin si nz (d.H i (d.Y i))) a ((h.head i i).yes i) act n)

theorem Exact.notThree (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (sk : ¬d.Wide k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have a := h.offAxis sj (diff ij) (h.alive i)
  have b := h.offAxis sk (diff ik) (h.alive i)
  exact h.noFull si (missThird a b jk ij.symm ik.symm) (distinctImage a b jk)

theorem Exact.thinReady (h : d.Exact) (si : ¬d.Wide i) : d.Ready i := by
  refine ⟨h.alive i,?_⟩
  intro dep
  obtain ⟨j,k,ij,ik,jk⟩ := three i
  have a := (contrast (dep.map (d.A j)) ((h.one j).no i (diff ij)) ((h.one j).yes i)).2
  have b := (contrast (dep.map (d.A k)) ((h.one k).no i (diff ik)) ((h.one k).yes i)).2
  exact h.noFull si (missThird a b jk ij.symm ik.symm) (distinctImage a b jk)

theorem Exact.blankReady (h : d.Exact) (n : d.E none ≠ 0) : d.Ready none := by
  obtain ⟨i,act⟩ := someActive (d.C (d.U none))
  exact ⟨n,h.free act (by simp)⟩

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
  have yes := contrast (back.map (d.A i)) ((h.one i).no j (diff ij.symm))
    ((h.one i).yes j)
  exact nonzero inj (h.twiceLive i)
    (conserve (dep.map (d.A i)) (h.one i).own ((h.one i).yes i)
      (missThird a.2 b.2 jk ij.symm ik.symm) yes.1)

theorem Exact.firstHidden (h : d.Exact) (si : ¬d.Wide i) (wj : d.Wide j)
    (ji : j ≠ i) : d.v (d.b i) ≠ 0 := by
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
      d.v (d.b i) • d.D s (d.U j) (d.A i (d.A j v)) := by
  have z : d.D s (d.B j (d.b i)) (d.A i (d.A j v)) = 0 :=
    (h.wrong j i ne).zero ready v
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,z,zero_add]

theorem Exact.mixWide (h : d.Exact) (ready : d.Ready s) (ne : j ≠ i)
    (wj : d.Wide j) (v : V) : d.D s (d.G j (d.b i)) (d.A i v) =
      d.v (d.b i) • d.D s (d.U j) (d.A i v) := by
  obtain ⟨p,rfl⟩ := cover wj v
  exact h.mix ready ne p

theorem Exact.signal (h : d.Exact) (ready : d.Ready s) (ai : d.Acts s i)
    (ne : j ≠ i) (wj : d.Wide j) :
    d.v (d.b i) ≠ 0 ∧ d.D s (d.U j) (d.A i (d.H j (d.Y s))) ≠ 0 := by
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
    (j : K) (z : V) : d.v (d.b i) • d.D s (d.U j) (d.A i (d.A j z)) = 0 := by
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
    d.v (d.b i) • d.D s (d.U j) (d.A i (d.E j)) = 0 ↔
      Along (d.H j (d.E s)) (d.E j) := by
  rw [show d.v (d.b i) • d.D s (d.U j) (d.A i (d.E j)) =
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
    (wi : d.Wide i) (wj : d.Wide j) (e : d.v (d.b i) = 0) :
    d.v (d.B j (d.b i)) ≠ 0 ∧ ∀ k, i ≠ k → d.Acts i k := by
  have eq : d.G j (d.b i) = d.B j (d.b i) := by rw [flag,e,zero_smul,add_zero]
  have yes := (h.head i j).yes i
  have own := (h.head i j).own
  rw [eq] at yes own
  have m := (h.wrong j i ji).mark i
  have a := (h.wrong j i ji).kept i
  have inj : Injective ((d.A i).comp (d.A j)) := wi.comp wj
  have xp : d.x ≠ 0 := live (h.alive i)
  have yp : d.Y i ≠ 0 := nonzero (h.flagWide i) xp
  have nz : d.v (d.B j (d.b i)) ≠ 0 := by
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
    (ni : d.v (d.b i) ≠ 0) : d.Acts s i := by
  by_contra off
  obtain ⟨j,aj⟩ := someActive (d.C (d.U s))
  have ij : i ≠ j := by intro e; exact off (e.symm ▸ aj)
  have hit := (h.signal ready aj ij wi).2
  obtain ⟨p,hp⟩ := cover wi (d.A j (d.H i (d.Y s)))
  obtain ⟨q,hq⟩ := cover wi p
  have z := h.inactive ready off i q
  rw [hq,hp] at z
  exact smul_ne_zero ni hit z

end Reader

namespace Reader

variable {d : Reader}

theorem Exact.thinLine (h : d.Exact) (si : ¬d.Wide i) (dead : d.E none = 0)
    (z : V) : Along (d.E i) (d.A none z) := by
  obtain ⟨a,b,eq⟩ := h.edit i
  have dep : Along a (d.E i) := ⟨b d.x,by rw [E,eq,show d.A none d.x = 0 from dead,zero_add]⟩
  obtain ⟨c,m⟩ := dep.symm (h.alive i)
  obtain ⟨r,t⟩ := thin si (h.alive i) z
  change d.A i z = r • d.E i at t
  exact ⟨r-b z*c,by rw [sub_smul,mul_smul,← m,← t,eq,add_sub_cancel_right]⟩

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

theorem Exact.selfOff (h : d.Exact) (si : ¬d.Wide i) (ni : d.v (d.b i) ≠ 0)
    (ik : i ≠ k) : d.C (d.U i) (d.E i) k = 0 := by
  have a : Pure (d.C (d.B i (d.b i)) (d.E i)) i := by
    obtain ⟨_,e⟩ := (thin si (h.alive i) (d.E i)).map (d.C (d.B i (d.b i)))
    exact Pure.back e (h.one i).own
  have b : Pure (d.C (d.G i (d.b i)) (d.E i)) i := by
    obtain ⟨_,e⟩ := (thin si (h.alive i) (d.Y i)).map (d.C (d.G i (d.b i)))
    exact Pure.back e ((h.one i).yes i)
  have no := b.off ik
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,a.off ik,zero_add] at no
  exact Classical.byContradiction fun n => smul_ne_zero ni n no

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

theorem leftOff (h : d.Twin i j k) (p : V) : d.C (d.U i) p k = 0 := by
  obtain ⟨r,t,rfl⟩ := plane (h.alive i) h.ne p
  have a := h.toExact.selfOff h.si (h.toExact.firstHidden h.si h.wk h.ik.symm) h.ik
  have b := h.toExact.offAxis h.sj (diff h.ij) (h.alive i)
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    a,b.off h.jk,smul_zero,smul_zero,add_zero]

theorem blankOff (h : d.Twin i j k) (p : V) : d.C (d.U none) p k = 0 :=
  imageOff (h.toExact.offAxis h.si (by simp) h.start)
    (h.toExact.offAxis h.sj (by simp) h.start) h.ij h.ik h.jk p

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


theorem failed (h : d.Twin i j k) (miss : ¬Along (d.E none) (d.E i)) : False := by
  have ready := h.toExact.blankReady h.start
  have ai : ¬d.Acts none i :=
    fun n => n ⟨_,h.toExact.offAxis h.si (by simp) h.start⟩
  have aj : ¬d.Acts none j :=
    fun n => n ⟨_,h.toExact.offAxis h.sj (by simp) h.start⟩
  by_cases z : d.A j (d.E i) = 0
  · have moving := h.toExact.unfixed h.si z
    have no : d.A i (d.E none) = 0 :=
      Classical.byContradiction fun n => moving (h.held j h.start (by simp) (by simp) n)
    have noK : d.A i (d.E k) = 0 :=
      Classical.byContradiction fun n =>
        moving (h.held j (h.alive k) (diff h.ik.symm) (diff h.jk.symm) n)
    have rel := kernel (h.twiceLive i) h.start no noK
    have dead := vanish (h.alive i) h.ne
      (h.toExact.still ready ai h.si h.ik.symm h.wk)
      (h.toExact.still ready aj h.sj h.jk.symm h.wk) (d.A k (d.E i))
    rw [(h.sameK rel).trans (h.sameU miss).symm] at dead
    exact h.sees miss dead
  have zero {l : K} (sl : ¬d.Wide l) (kl : k ≠ l) (al : ¬d.Acts none l)
      (n : d.A l (d.E i) ≠ 0) : d.D none (d.U i) (d.E l) = 0 := by
    have a : d.D none (d.U i) (d.A l (d.E i)) = 0 :=
      Classical.byContradiction fun t => smul_ne_zero (h.toExact.firstHidden sl h.wk kl)
        t (h.toExact.inactive ready al i d.x)
    exact ((thin sl (h.alive l) (d.E i)).symm n).kill a
  exact h.sees miss (vanish (h.alive i) h.ne
    (zero h.si h.ik.symm ai (h.twiceLive i)) (zero h.sj h.jk.symm aj z) _)

theorem impossible (h : d.Twin i j k) : False := by
  by_cases e : Along (d.E none) (d.E i)
  · exact h.flip.failed (fun f => h.ne ((e.symm (h.alive i)).trans f))
  exact h.failed e

end Twin
end Reader


namespace Reader

variable {d : Reader}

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

theorem active (h : d.Fork i j k) (ready : d.Ready s) : d.Acts s i := by
  apply h.toExact.support ready h.wi
  intro e
  have act := (h.toExact.atCorner h.ik.symm h.wi h.wk e).2 j h.ij
  exact act ⟨_,h.toExact.offAxis h.sj (diff h.ij) (h.alive i)⟩

theorem distinct (h : d.Fork i j k) : ¬Along (d.E i) (d.E k) := by
  have ri := h.toExact.twoReady h.wk h.ik
  have rk := h.toExact.twoReady h.wi h.ik.symm
  have dead := h.toExact.still ri
    (fun n => n ⟨_,h.toExact.offAxis h.sj (diff h.ij) (h.alive i)⟩)
    h.sj h.ij h.wi
  have noK := h.toExact.still rk
    (fun n => n ⟨_,h.toExact.offAxis h.sj (diff h.jk.symm) (h.alive k)⟩)
    h.sj h.ij h.wi
  have rel := kernel (h.toExact.signal ri (h.flip.active ri) h.ik h.wi).2
    (h.alive j) dead (h.toExact.signalOff ri (h.flip.active ri) h.ik h.wi (diff h.ik))
  intro e
  exact h.toExact.signalOwn rk (h.flip.active rk) h.ik h.wi
    ((rel.trans ((e.map (d.H i)).map _)).kill noK)

theorem aligned (h : d.Fork i j k) (ready : d.Ready s) (si : s ≠ some i)
    (off : ¬d.Acts s j) : Along (d.E j) (d.A i (d.H k (d.E s))) :=
  kernel (h.toExact.signal ready (h.active ready) h.ik.symm h.wk).2 (h.alive j)
    (h.toExact.still ready off h.sj h.jk.symm h.wk)
    (h.toExact.signalOff ready (h.active ready) h.ik.symm h.wk si)


theorem linked (h : d.Fork i j k) (off : ¬d.Acts j j) : Along (d.E k) (d.E j) := by
  have rk := h.toExact.twoReady h.wi h.ik.symm
  have a := h.aligned rk (diff h.ik.symm)
    (fun n => n ⟨_,h.toExact.offAxis h.sj (diff h.jk.symm) (h.alive k)⟩)
  have b := h.aligned (h.toExact.thinReady h.sj) (diff h.ij.symm) off
  exact (((a.symm (nonzero h.wi (nonzeroPair h.toExact k k))).trans b).pull h.wi).pull
    (h.flagWide k)

theorem third (h : d.Fork i j k) : d.Acts j j := by
  by_contra off
  exact h.distinct ((h.flip.linked off).trans ((h.linked off).symm (h.alive j)))

theorem witness (h : d.Fork i j k) :
    ∃ p, d.C (d.U j) p k ≠ 0 ∧ d.C (d.U j) p i = 0 := by
  have ready := h.toExact.thinReady h.sj
  have ak := h.flip.active ready
  have kill := h.toExact.signalOff ready ak h.ik h.wi (diff h.jk)
  have n := nonzero h.wk (nonzeroPair h.toExact j i)
  have inj : ¬Injective (d.D j (d.U i)) := by
    intro keep
    exact nonzero keep n kill
  have nz := (h.toExact.signal ready h.third h.ij h.wi).2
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

theorem impossible (h : d.Fork i j k) : False := by
  obtain ⟨p,n,a⟩ := h.witness
  obtain ⟨q,m,_⟩ := h.flip.witness
  obtain ⟨r,e⟩ := thin (h.toExact.noFull h.sj h.third) (fun z => n (congrFun z k)) q
  exact m (by rw [e,Pi.smul_apply,a,smul_zero])

end Fork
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

theorem exposed (h : d.Open) (e : d.v (d.b j) = 0) (ji : j ≠ i) (s : K) :
    d.Acts s i := by
  obtain ⟨k,ik,_⟩ := last i i
  have act := (h.toExact.atCorner ji.symm (h.wide j) (h.wide i) e).2 i ji
  have nz := (h.toExact.signal (h.ready j) act ik.symm (h.wide k)).1
  exact h.toExact.support (h.ready s) (h.wide i) nz

theorem dark (h : d.Open) (e : d.v (d.b j) = 0) (s : K) :
    ¬d.Acts s j := by
  obtain ⟨i,ji,_⟩ := last j j
  exact fun a => (h.toExact.signal (h.ready s) a ji.symm (h.wide i)).1 e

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


theorem full (h : d.Open) (j : K) : d.v (d.b j) ≠ 0 := by
  intro e
  obtain ⟨i,k,ji,jk,ik⟩ := three j
  have ai := h.exposed e ji
  have ak := h.exposed e jk
  have quiet : d.obs (d.b j) = 0 := by
    funext s
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := cover (h.wide j) v
    exact (h.one j).zero (h.ready s) (h.dark e s) p
  have nv : d.v (d.Mix i j) ≠ 0 :=
    (h.toExact.atCorner ji.symm (h.wide j) (h.wide i) e).1
  have nb : d.b j ≠ 0 := fun n => (h.single j).nz (by rw [n,map_zero];rfl)
  have diffLine : ¬Along (d.b j) (d.Mix i j) := fun dep => nv (dep.kill e)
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
      Classical.byContradiction fun n => h.dark e s ((d.response s b).mp n)
    exact vanish na away (d.silence s a) no _
  have no (s : K) {z : W} (silent : d.obs z = 0) : d.view s z (d.E j) = 0 := by
    obtain ⟨r,t,eq⟩ := small silent
    have dead : d.view s (d.b j) (d.E j) = 0 := Classical.byContradiction fun n =>
      h.dark e s ((d.response s (h.single j)).mp n)
    rw [eq,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,dead,blank,smul_zero,smul_zero,add_zero]
  have line {m : K} (mi : m ≠ i) : Along (d.E j) (d.A i (d.E m)) := by
    have hit : d.view m (d.Mix m i) (d.A i (d.Y m)) ≠ 0 := (h.one i).on (ai m)
    exact kernel hit (h.alive j) (no m (h.invisible mi)) ((h.one i).off (diff mi))
  have fixed := line ji
  have dep := (fixed.symm (nonzero (h.wide i) (h.alive j))).trans (line ik.symm)
  exact h.toExact.notParallel (h.wide i) (h.wide j) (ai j) (ai k) (ak k) (ak j)
    (h.ready j) (h.ready k) ji.symm ik jk (dep.pull (h.wide i))


theorem active (h : d.Open) (s i : K) : d.Acts s i :=
  h.toExact.support (h.ready s) (h.wide i) (h.full i)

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
  exact h.notThree si wj wk ij ik jk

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
    (early : ∀ i : K, ∃ t : ℚ, d.U i = d.U none + t • d.c i) : d.Exact where
  late := late
  edit := edit
  change := change
  early := early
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
    (two : ∀ i, s i ≤ 1) (early : ∀ i, t i = 0) :
    ∃ (U : I → W) (v : W →ₗ[ℚ] ℚ) (c : K → W) (q : K → W →ₗ[ℚ] ℚ),
      (∀ i z, action (B (GC i)) z = action (B (FC i)) z + v z • U i) ∧
      (∀ (i : K) z, action (B (FC i)) z = action (B DC) z + q i z • c i) ∧
      (∀ i : K, ∃ h : ℚ, U i = U none + h • c i) := by
  obtain ⟨u,v,sw,ch⟩ := b
  have check (i : K) : ∃ t : W × (W →ₗ[ℚ] ℚ) × W,
      (∀ z, action (B (FC i)) z = action (B DC) z + t.2.1 z • t.1) ∧
      (∀ z, action (B (GC i)) z = action (B (FC i)) z + dot v z • t.2.2) ∧
      (∃ h : ℚ, t.2.2 = liftZ u + h • t.1) := by
    obtain ⟨a,b,h,col⟩ := ch i
    by_cases z : s i = 0
    · refine ⟨(liftZ 0,dot (b 0),liftZ u),?_,?_,0,by simp⟩
      · apply update
        intro m n
        simpa [FC,DC,z] using (col m n).1
      · apply update
        intro m n
        simpa [FC,GC,z,early] using (col m n).2
    have o : s i = 1 := by
      have := two i
      omega
    let l : Z 4 := fun m => u m + h 0 * a 0 m
    refine ⟨(liftZ (a 0),dot (b 0),liftZ l),?_,?_,(h 0 : ℚ),?_⟩
    · apply update
      intro m n
      simpa [FC,DC,o,Fin.sum_univ_two] using (col m n).1
    · apply update
      intro m n
      simpa [FC,GC,o,l,early,Fin.sum_univ_two] using (col m n).2
    · funext m
      simp only [liftZ,l,Int.cast_add,Int.cast_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice check
  let U : I → W
    | none => liftZ u
    | some i => (p i).2.2
  refine ⟨U,dot v,fun i => (p i).1,fun i => (p i).2.1,?_,fun i => (hp i).1,
    fun i => (hp i).2.2⟩
  rintro (_|i)
  · exact update sw
  · exact (hp i).2.1


theorem coordinate {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit 4 B s t)
    (one : ∀ i, r i ≤ 1) (late : ∀ i, r i ≤ p i)
    (two : ∀ i, s i ≤ 1) (early : ∀ i, t i = 0)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,w,hw,ed⟩ := fitLeft a one late
  obtain ⟨U,v,c,q,hv,ch,hc⟩ := fitRight b two early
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
  exact (Reader.ofTests h hw ed ch hc).finish

end EarlyTriple

set_option maxHeartbeats 3200000 in
theorem OG.Sf6a654a4c89274e5f9ee3810a62aed1e : let V := fun n : ℕ => Fin n → ℤ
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
   k 0 * d 1 = k 1 * d 0) ∧
  fit 2 A ![1,1,1] ![1,1,1] ∧
  fit 4 B ![1,1,1] ![0,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M L fit run
  rintro ⟨A,B,x,y,C,_,_,_,ha,hb,test⟩
  apply EarlyTriple.coordinate (x := x) (y := y) (C := C) ha hb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact test
