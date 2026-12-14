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

namespace ClearPlane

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
  a : I → V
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
  wide : Injective (d.A none)
  step : ∀ s z, d.H s z = d.A s z + d.r s z • d.a s
  side : ∀ i : K, d.a i = d.a none ∨ d.r i = d.r none
  edit : ∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ), ∀ z, d.A i z = d.A none z + b z • a
  change : ∀ (i : K) z, d.B i z = d.B none z + d.q i z • d.c i
  early : ∀ i : K, ∃ t : ℚ, d.U i = d.U none + t • d.c i
  row : ∀ i : K, ∃ t : ℚ, ∀ z, d.v i z = d.v none z + t * d.q i z
  eitherFlag : ∀ i : K, d.U i = d.U none ∨ d.v i = d.v none
  pair : ∃ i j : K, i ≠ j ∧ d.v i = d.v none ∧ d.v j = d.v none
  endBlank : ∀ s : K, d.C (d.B s (d.B none d.y)) (d.A none (d.E s)) = 0 ∧
    d.C (d.G s (d.B none d.y)) (d.A none (d.Y s)) = 0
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
  obtain ⟨i,j,ij,vi,vj⟩ := h.pair
  obtain ⟨k,ik,jk⟩ := last i j
  have one := bad ij
  have two := bad ik
  have inj := distinctImage one.2 two.2 jk
  have act := missThird one.2 two.2 jk ij.symm ik.symm
  have own := (h.mid i l i).2.2 rfl
  have n := (bad ij.symm).1
  rw [vj,← vi] at n
  exact nonzero inj (live own.nz) (conserve (dep i i) own (h.mid i l i).1 act n)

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

theorem Exact.outside (h : d.Exact) (si : ¬d.Wide i) : ¬Along (d.E i) (d.a i) := by
  rintro ⟨r,e⟩
  have all (z : V) : Along (d.E i) (d.H i z) := by
    obtain ⟨m,eq⟩ := thin si (h.alive i) z
    exact ⟨m+d.r i z*r,by rw [h.step,e,eq,add_smul,mul_smul];rfl⟩
  have every (z : V) : Along (d.E i) z := by
    obtain ⟨v,rfl⟩ := cover (h.flagWide i) z
    exact all v
  let p : V := ![1,0]
  have np : p ≠ 0 := fun e => one_ne_zero (show (1 : ℚ) = 0 from congrFun e 0)
  obtain ⟨a,eq⟩ := ((every p).symm np).trans (every (![0,1] : V))
  have t := congrFun eq 1
  change (1 : ℚ) = a • (0 : ℚ) at t
  exact one_ne_zero (t.trans (smul_zero _))

theorem Exact.start (h : d.Exact) : d.E none ≠ 0 :=
  nonzero h.wide (live (h.alive 0))

theorem Exact.blankReady (h : d.Exact) : d.Ready none := by
  obtain ⟨i,act⟩ := someActive (d.C (d.U none))
  exact ⟨h.start,h.free act (by simp)⟩

theorem Exact.rowLive (h : d.Exact) : d.r none d.x ≠ 0 := by
  intro e
  apply h.blankReady.free
  refine ⟨1,?_⟩
  rw [Y,h.step,e,zero_smul,add_zero,one_smul]
  rfl

theorem Exact.offAxis (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (n : d.A i (d.E s) ≠ 0) : Pure (d.C (d.U s) (d.E i)) i := by
  have a := (contrast (thin si n (d.Y s)) ((h.one i).no s ne) ((h.one i).yes s)).2
  obtain ⟨_,e⟩ := (thin si (h.alive i) (d.E s)).map (d.C (d.U s))
  exact Pure.back e a

theorem Exact.fails (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (act : d.Acts s i) : d.A i (d.E s) = 0 := by
  by_contra n
  exact act ⟨_,h.offAxis si ne n⟩

theorem Exact.failsFlag (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (act : d.Acts s i) (l : K) : d.A i (d.H l (d.E s)) = 0 := by
  by_contra n
  have cmp := thin si n (d.H l (d.Y s))
  exact act ⟨_,(contrast cmp ((h.head i l).no s ne) ((h.head i l).yes s)).2⟩

theorem Exact.failsBlank (h : d.Exact) (si : ¬d.Wide i) (ji : j ≠ i)
    (act : d.Acts j i) : d.A i (d.H none (d.E j)) = 0 := by
  by_contra n
  have cmp := thin si n (d.H none (d.Y j))
  exact act ⟨_,(contrast cmp ((h.mid i none j).2.1 ji) ((h.mid i none j).1)).2⟩

theorem Exact.lateUnready (h : d.Exact) (si : ¬d.Wide i) (eq : Along (d.E i) (d.Y i)) :
    d.a i = d.a none := by
  rcases h.side i with e|e
  · exact e
  have n : d.r i d.x ≠ 0 := by rw [e];exact h.rowLive
  obtain ⟨r,t⟩ := eq
  have one : d.r i d.x • d.a i = (r - 1) • d.E i := by
    rw [sub_smul,one_smul,← t,Y,h.step,E,add_sub_cancel_left]
  exact (h.outside si ⟨(d.r i d.x)⁻¹ * (r - 1),by rw [mul_smul,← one,inv_smul_smul₀ n]⟩).elim

theorem Exact.notBlank (h : d.Exact) (si : ¬d.Wide i) (late : d.a i = d.a none) :
    ¬d.Acts none i := by
  intro act
  have dead := h.fails si (by simp) act
  have q := h.failsFlag si (by simp) act i
  have z : d.H i (d.E none) = d.r i (d.E none) • d.a none := by
    rw [h.step,late,dead,zero_add]
  have n : d.r i (d.E none) ≠ 0 := by
    intro e
    exact nonzero (h.flagWide i) h.start (by rw [z,e,zero_smul])
  rw [z,map_smul] at q
  have kill : d.A i (d.a none) = 0 := Classical.byContradiction fun t => smul_ne_zero n t q
  exact live ((h.one i).yes none).nz (by rw [Y,h.step,map_add,map_smul,kill,smul_zero,add_zero];exact dead)

theorem Exact.secondShared (h : d.Exact) (i : K) :
    ∃ j : K, i ≠ j ∧ d.v j = d.v none := by
  obtain ⟨j,k,jk,x,y⟩ := h.pair
  by_cases e : i = j
  · exact ⟨k,by rw [e];exact jk,y⟩
  exact ⟨j,e,x⟩

theorem Exact.locked (h : d.Exact) (dep : Along (d.E i) (d.Y i)) (ij : i ≠ j) :
    d.v i (d.b j) ≠ 0 ∧ Pure (d.C (d.U i) (d.A j (d.E i))) j :=
  contrast (dep.map (d.A j)) ((h.one j).no i (diff ij)) ((h.one j).yes i)

theorem Exact.fixOther (h : d.Exact) (dep : Along (d.E i) (d.Y i)) (ij : i ≠ j)
    (l : I) : Along (d.A j (d.E i)) (d.H l (d.A j (d.E i))) := by
  have t := contrast ((dep.map (d.A j)).map (d.H l)) (h.tailOff j l i ij) (h.tail j l i)
  exact (((h.locked dep ij).2.dep t.2).pull (h.lock dep).1)

theorem Exact.otherLine (h : d.Exact) (dep : Along (d.E i) (d.Y i)) (ij : i ≠ j) :
    Along (d.A j (d.E i)) (d.E j) := by
  have n : d.A j (d.E i) ≠ 0 := live (h.locked dep ij).2.nz
  by_cases wj : d.Wide j
  · have c := contrast ((dep.map (d.A j)).map (d.A j)) ((h.twice j).no i (diff ij))
      ((h.twice j).yes i)
    have e : Along (d.E i) (d.A j (d.E i)) := (((h.locked dep ij).2.dep c.2).pull
      (h.lock dep).1).pull wj
    have q := h.fixOther dep ij i
    have r := ((e.trans q).symm (nonzero (h.flagWide i) n)).trans dep
    exact (e.trans (r.pull (h.flagWide i))).map (d.A j)
  exact thin wj n _

theorem Exact.separate (h : d.Exact) (dep : Along (d.E i) (d.Y i))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ¬ Along (d.E j) (d.E k) := by
  intro t
  have cmp := ((h.otherLine dep ij).trans t).trans
    ((h.otherLine dep ik).symm (h.alive k))
  exact (h.locked dep ij).2.apart (h.locked dep ik).2 jk (cmp.map _)

theorem Exact.steady (h : d.Exact) (dep : Along (d.E i) (d.Y i))
    (ij : i ≠ j) (l : I) : Along (d.E j) (d.H l (d.E j)) := by
  have cmp := h.otherLine dep ij
  exact ((cmp.symm (h.alive j)).trans (h.fixOther dep ij l)).trans (cmp.map _)

theorem Exact.thinReady (h : d.Exact) (si : ¬d.Wide i) : d.Ready i := by
  refine ⟨h.alive i,?_⟩
  intro dep
  have late := h.lateUnready si dep
  have early : d.v i = d.v none := by
    rcases h.eitherFlag i with v|v
    · obtain ⟨j,k,ij,ik,jk⟩ := three i
      have act := missThird (h.locked dep ij).2 (h.locked dep ik).2 jk ij.symm ik.symm
      rw [v] at act
      exact False.elim (h.notBlank si late act)
    exact v
  obtain ⟨j,ij,shared⟩ := h.secondShared i
  have n := (h.lock dep).2
  rw [early] at n
  have dead : d.A i (d.E j) = 0 := by
    by_contra nz
    have p := (contrast (thin si nz (d.Y j)) ((h.one i).no j (diff ij.symm)) ((h.one i).yes j)).1
    exact p (by rw [shared,n])
  have flag : Along (d.E j) (d.a none) := by
    have q : Along (d.a none) (d.H i (d.E j)) :=
      ⟨d.r i (d.E j),by rw [h.step,late,dead,zero_add]⟩
    exact (h.steady dep ij i).trans (q.symm (nonzeroPair h j i))
  have p : Along (d.E j) (d.A none (d.E j)) := by
    obtain ⟨r,t⟩ := flag
    obtain ⟨m,e⟩ := h.steady dep ij none
    refine ⟨m-d.r none (d.E j)*r,?_⟩
    rw [sub_smul,mul_smul,← e,h.step,t,add_sub_cancel_right]
  have z : d.A i (d.A none (d.E i)) = 0 := by
    by_contra nz
    have own := (h.mid i none i).2.2 rfl
    rw [d.flag,n,zero_smul,add_zero] at own
    exact own.nz ((thin si nz _).kill (h.edge i i).1)
  have line := kernel (h.twiceLive i) (h.alive j) dead z
  exact h.twiceLive i ((((p.symm (nonzero h.wide (h.alive j))).trans line).pull h.wide).kill dead)

theorem Exact.vanishV (h : d.Exact) (dep : Along (d.E i) (d.Y i))
    {M : EndV} (z : W) (nz : M (d.Y i) ≠ 0)
    (a : d.C (d.B i z) (M (d.E i)) = 0)
    (b : d.C (d.G i z) (M (d.Y i)) = 0) : d.v i z = 0 := by
  have t := (dep.map M).kill a
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,t,zero_add] at b
  exact Classical.byContradiction fun n => smul_ne_zero n (nonzero (h.lock dep).1 nz) b

theorem Exact.rigid (h : d.Exact) (wi : d.Wide i) (dep : Along (d.E i) (d.Y i))
    (ij : i ≠ j) : d.B j (d.b i) = d.B none (d.b i) := by
  have y : d.Y i ≠ 0 := nonzero (h.flagWide i) (live (h.alive i))
  have a := h.vanishV dep (M := d.A none) (d.B none d.y) (nonzero h.wide y)
    (h.endBlank i).1 (h.endBlank i).2
  have ve : d.A i (d.A none (d.Y i)) ≠ 0 := nonzero wi (nonzero h.wide y)
  have vf : d.A i (d.A j (d.Y i)) ≠ 0 := nonzero wi (live ((h.one j).yes i).nz)
  have edgeV := h.vanishV dep (M := (d.A i).comp (d.A none)) (d.B none (d.b i))
    ve (h.edge i i).1 (h.edge i i).2
  have c := h.vanishV dep (M := (d.A i).comp (d.A j)) (d.B j (d.b i))
    vf
    ((h.wrong j i ij.symm).kept i) ((h.wrong j i ij.symm).mark i)
  have f := (h.locked dep ij).1
  rw [b,h.change,map_add,map_smul,a,zero_add] at f
  rw [h.change,map_add,map_smul,edgeV,zero_add] at c
  have u : d.v i (d.c j) ≠ 0 := fun e => f (by rw [e,smul_zero])
  have q : d.q j (d.b i) = 0 := Classical.byContradiction fun n => smul_ne_zero n u c
  rw [h.change,q,zero_smul,add_zero]

theorem Exact.cutoff (h : d.Exact) (wi : d.Wide i)
    (dep : Along (d.E i) (d.Y i)) (z : V) : d.C (d.B none (d.b i)) z = 0 := by
  obtain ⟨j,k,ij,ik,jk⟩ := three i
  have a := (h.one i).no j (diff ij.symm)
  have b := (h.one i).no k (diff ik.symm)
  rw [h.rigid wi dep ij] at a
  rw [h.rigid wi dep ik] at b
  exact vanish (nonzero wi (h.alive j)) (fun e => h.separate dep ij ik jk (e.pull wi)) a b z

theorem Exact.sharedReady (h : d.Exact) (early : d.v i = d.v none) : d.Ready i := by
  by_cases wi : d.Wide i
  · refine ⟨h.alive i,?_⟩
    intro dep
    have yes := (h.one i).yes none
    rw [d.flag,← early,(h.lock dep).2,zero_smul,add_zero] at yes
    exact yes.nz (h.cutoff wi dep _)
  exact h.thinReady wi

theorem Exact.edgeZero (h : d.Exact) (ready : d.Ready k) (i : K) (z : V) :
    d.D k (d.B none (d.b i)) (d.A i (d.A none z)) = 0 := by
  let f := (d.D k (d.B none (d.b i))).comp ((d.A i).comp (d.A none))
  have a : f (d.E k) = 0 := d.silence k (h.edge i k).1
  have b : d.D k (d.B none (d.b i)) (d.A i (d.A none (d.Y k))) = 0 := by
    rw [← d.erase]
    exact d.silence k (h.edge i k).2
  exact vanish (f := f) ready.nonzero ready.free a b z

theorem Exact.ready (h : d.Exact) (i : K) : d.Ready i := by
  by_cases wi : d.Wide i
  · refine ⟨h.alive i,?_⟩
    intro dep
    obtain ⟨j,ij,shared⟩ := h.secondShared i
    have r := h.sharedReady shared
    have act : d.Acts j i := by
      by_contra off
      obtain ⟨k,ak⟩ := someActive (d.C (d.U j))
      have active : d.Acts j k := ak
      have n := (d.response j (h.mid k none j).1).mpr active
      rw [d.erase,d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at n
      obtain ⟨p,hp⟩ := cover h.wide (d.H none (d.Y j))
      have z := h.edgeZero r k p
      rw [hp] at z
      rw [z,zero_add] at n
      obtain ⟨t,ht⟩ := cover wi (d.A k (d.H none (d.Y j)))
      have a : ∀ t, d.D j (d.B none (d.b i)) (d.A i t) = 0 := by
        intro u
        obtain ⟨v,rfl⟩ := cover h.wide u
        exact h.edgeZero r i v
      have b : ∀ t, d.D j (d.G none (d.b i)) (d.A i t) = 0 := by
        intro u
        obtain ⟨v,rfl⟩ := cover (h.flagWide none) u
        have left : d.D j (d.G none (d.b i)) (d.A i (d.H none (d.E j))) = 0 :=
          d.silence j ((h.mid i none j).2.1 ij.symm)
        have right : d.D j (d.G none (d.b i)) (d.A i (d.H none (d.Y j))) = 0 := by
          rw [← d.erase]
          exact Classical.byContradiction fun nn => off ((d.response j (h.mid i none j).1).mp nn)
        exact vanish (f := (d.D j (d.G none (d.b i))).comp ((d.A i).comp (d.H none)))
          r.nonzero r.free left right v
      have hit : d.v none (d.b i) ≠ 0 := by
        intro e
        have yes := (h.one i).yes none
        rw [d.flag,e,zero_smul,add_zero] at yes
        exact yes.nz (h.cutoff wi dep _)
      have t0 := b t
      rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a,zero_add,ht] at t0
      exact smul_ne_zero hit (fun e => n (by rw [e,smul_zero])) t0
    have live := (h.one i).on act
    unfold D at live
    rw [LinearMap.comp_apply,h.rigid wi dep ij] at live
    exact live (d.silence j (h.cutoff wi dep _))
  exact h.thinReady wi

theorem Exact.blankKill (h : d.Exact) (k i : K) (z : V) :
    d.D k (d.B none (d.b i)) (d.A i z) = 0 := by
  obtain ⟨q,rfl⟩ := cover h.wide z
  exact h.edgeZero (h.ready k) i q

theorem Exact.blankMix (h : d.Exact) (k i : K) (z : V) :
    d.D k (d.G none (d.b i)) (d.A i z) =
    d.v none (d.b i) • d.D k (d.U none) (d.A i z) := by
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    h.blankKill,zero_add]

theorem Exact.beam (h : d.Exact) (ai : d.Acts k i) :
    d.v none (d.b i) ≠ 0 ∧ d.D k (d.U none) (d.A i (d.H none (d.Y k))) ≠ 0 := by
  have n := (d.response k (h.mid i none k).1).mpr ai
  rw [d.erase,h.blankMix] at n
  exact ⟨fun t => n (by rw [t,zero_smul]),fun t => n (by rw [t,smul_zero])⟩

theorem Exact.illum (h : d.Exact) (k : K) : ∃ t, d.D k (d.U none) t ≠ 0 := by
  obtain ⟨i,act⟩ := someActive (d.C (d.U k))
  exact ⟨_,(h.beam act).2⟩

theorem Exact.thinNonzero (h : d.Exact) (si : ¬d.Wide i) :
    d.v none (d.b i) ≠ 0 := by
  intro off
  have eq : d.G none (d.b i) = d.B none (d.b i) := by
    rw [flag,off,zero_smul,add_zero]
  have yes := (h.mid i none i).1
  have own := (h.mid i none i).2.2 rfl
  rw [eq] at yes own
  have a : d.A i (d.A none (d.E i)) = 0 := by
    by_contra nz
    exact own.nz ((thin si nz (d.H none (d.E i))).kill (h.edge i i).1)
  have b : d.A i (d.A none (d.Y i)) = 0 := by
    by_contra nz
    exact yes.nz ((thin si nz (d.H none (d.Y i))).kill (h.edge i i).2)
  obtain ⟨p,hp⟩ := cover h.wide d.x
  have no := vanish (f := (d.A i).comp (d.A none)) (h.alive i) (h.ready i).free a b p
  rw [LinearMap.comp_apply,hp] at no
  exact h.alive i no


private theorem point {f : V →ₗ[ℚ] X} {p q : V} (p0 : p ≠ 0) (e : f p = 0)
    (hq : Pure (f q) i) (ik : i ≠ k) (v : V) : f v k = 0 := by
  have ne : ¬Along p q := fun dep => hq.nz (dep.kill e)
  obtain ⟨a,b,rfl⟩ := plane p0 ne v
  rw [map_add,map_smul,map_smul,e,smul_zero,zero_add,Pi.smul_apply,hq.off ik,smul_zero]

theorem Exact.atCorner (h : d.Exact) (wi : d.Wide i)
    (e : d.v none (d.b i) = 0) : ∀ k, i ≠ k → ∀ p, d.C (d.U i) p k = 0 := by
  have eq : d.G none (d.b i) = d.B none (d.b i) := by rw [flag,e,zero_smul,add_zero]
  have yes := (h.mid i none i).1
  have own := (h.mid i none i).2.2 rfl
  rw [eq] at yes own
  have m := (h.edge i i).2
  have a := (h.edge i i).1
  have inj : Injective ((d.A i).comp (d.A none)) := wi.comp h.wide
  have xp : d.x ≠ 0 := live (h.alive i)
  have yp : d.Y i ≠ 0 := nonzero (h.flagWide i) xp
  have nz : d.v i (d.B none (d.b i)) ≠ 0 := by
    intro no
    rw [d.flag,no,zero_smul,add_zero] at m
    exact own.nz (vanish (nonzero inj (h.alive i))
      (fun t => (h.ready i).free (t.pull inj)) a m _)
  intro k ik p
  have l := point (nonzero inj (h.alive i)) a own ik p
  have r := point (nonzero inj yp) m yes ik p
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,l,zero_add] at r
  exact Classical.byContradiction fun t => smul_ne_zero nz t r

theorem Exact.wideNonzero (h : d.Exact) (wi : d.Wide i)
    (wj : d.Wide j) (ij : i ≠ j) : d.v none (d.b i) ≠ 0 := by
  obtain ⟨k,ik,jk⟩ := last i j
  intro e
  have off := h.atCorner wi e
  have aj : d.Acts i j := fun ⟨p,hp⟩ => hp.on (off j ij p)
  have kill : d.D i (d.G none (d.b j)) (d.A j (d.H none (d.E i))) = 0 :=
    d.silence i ((h.mid j none i).2.1 ij)
  rw [h.blankMix] at kill
  have nz := (h.beam aj).2
  have small : ¬Injective (d.D i (d.U none)) := by
    intro keep
    exact smul_ne_zero (h.beam aj).1 (nonzero keep (nonzero wj (nonzeroPair h i none))) kill
  have dep := thin small nz (d.A k (d.H none (d.Y i)))
  let v := d.C (d.G i (d.G none (d.b j))) (d.A j (d.H none (d.Y i)))
  let u := d.C (d.G i (d.G none (d.b k))) (d.A k (d.H none (d.Y i)))
  let π := (LinearMap.range (d.C (d.U i))).mkQ
  have rel : Along (π v) (π u) := by
    change Along (d.view i (d.G i (d.G none (d.b j))) (d.A j (d.H none (d.Y i))))
      (d.view i (d.G i (d.G none (d.b k))) (d.A k (d.H none (d.Y i))))
    rw [d.erase,d.erase,h.blankMix,h.blankMix]
    have a : Along (d.D i (d.U none) (d.A j (d.H none (d.Y i))))
        (d.v none (d.b j) • d.D i (d.U none) (d.A j (d.H none (d.Y i)))) := ⟨_,rfl⟩
    exact (a.symm (smul_ne_zero (h.beam aj).1 nz)).trans (dep.trans ⟨_,rfl⟩)
  obtain ⟨m,eq⟩ := rel
  obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (show π (u - m • v) = 0 from by rw [map_sub,map_smul,eq,sub_self])
  have hj : Pure v j := (h.mid j none i).1
  have hk : Pure u k := (h.mid k none i).1
  have bad := off k ik p
  rw [hp,Pi.sub_apply,Pi.smul_apply,hj.off jk,smul_zero,sub_zero] at bad
  exact hk.on bad

theorem Exact.dark (h : d.Exact) (ki : k ≠ i) (n0 : d.v none (d.b i) ≠ 0) :
    d.D k (d.U none) (d.A i (d.H none (d.E k))) = 0 := by
  have n : d.D k (d.G none (d.b i)) (d.A i (d.H none (d.E k))) = 0 :=
    d.silence k ((h.mid i none k).2.1 ki)
  rw [h.blankMix] at n
  exact Classical.byContradiction fun t => smul_ne_zero n0 t n

theorem Exact.silent (h : d.Exact) (off : ¬d.Acts k i) (n0 : d.v none (d.b i) ≠ 0) (z : V) :
    d.D k (d.U none) (d.A i (d.H none z)) = 0 := by
  have a : d.D k (d.U none) (d.A i (d.H none (d.Y k))) = 0 := by
    have r := (d.response k (h.mid i none k).1).not.mpr off
    rw [d.erase,h.blankMix] at r
    exact Classical.byContradiction fun n => r (smul_ne_zero n0 n)
  have b : d.D k (d.U none) (d.A i (d.H none (d.E k))) = 0 := by
    by_cases ki : k = i
    · subst k
      have r := (d.response i ((h.mid i none i).2.2 rfl)).not.mpr off
      change ¬d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at r
      rw [h.blankMix] at r
      exact Classical.byContradiction fun n => r (smul_ne_zero n0 n)
    exact h.dark ki n0
  exact vanish (f := (d.D k (d.U none)).comp ((d.A i).comp (d.H none)))
    (h.alive k) (h.ready k).free b a z

theorem Exact.sleep (h : d.Exact) (off : ¬d.Acts k i) (n0 : d.v none (d.b i) ≠ 0) (z : V) :
    d.D k (d.U none) (d.A i z) = 0 := by
  have q := h.flagWide none
  obtain ⟨x,rfl⟩ := cover q z
  exact h.silent off n0 x

theorem Exact.bothThin (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (ij : i ≠ j) (early : d.v i = d.v none) : d.Acts i j := by
  by_contra off
  obtain ⟨a,ha⟩ : ∃ t, Pure (d.C (d.U i) t) j := Classical.byContradiction fun t => off t
  have hide : d.D i (d.U none) (d.E j) = 0 := h.sleep off (h.thinNonzero sj) d.x
  have sm : ¬Injective (d.D i (d.U none)) := fun e => nonzero e (h.alive j) hide
  have inj : Injective (d.C (d.U i)) := by
    by_contra skip
    obtain ⟨k,ik,jk⟩ := last i j
    have act : d.Acts i i := fun ⟨p,hp⟩ =>
      ha.apart hp ij.symm (thin skip ha.nz p)
    have nz := (h.beam act).2
    have line := thin sm nz (d.A k (d.H none (d.Y i)))
    let v := d.C (d.G i (d.G none (d.b i))) (d.A i (d.H none (d.Y i)))
    let u := d.C (d.G i (d.G none (d.b k))) (d.A k (d.H none (d.Y i)))
    let π := (LinearMap.range (d.C (d.U i))).mkQ
    have rel : Along (π v) (π u) := by
      change Along (d.view i (d.G i (d.G none (d.b i))) (d.A i (d.H none (d.Y i))))
        (d.view i (d.G i (d.G none (d.b k))) (d.A k (d.H none (d.Y i))))
      rw [d.erase,d.erase,h.blankMix,h.blankMix]
      have a : Along (d.D i (d.U none) (d.A i (d.H none (d.Y i))))
          (d.v none (d.b i) • d.D i (d.U none) (d.A i (d.H none (d.Y i)))) := ⟨_,rfl⟩
      exact (a.symm (smul_ne_zero (h.beam act).1 nz)).trans (line.trans ⟨_,rfl⟩)
    obtain ⟨m,eq⟩ := rel
    obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (show π (u - m • v) = 0 from by rw [map_sub,map_smul,eq,sub_self])
    have hj : Pure v i := (h.mid i none i).1
    have hk : Pure u k := (h.mid k none i).1
    obtain ⟨r,q⟩ := thin skip ha.nz p
    have bad : d.C (d.U i) p k = 0 := by
      rw [q,Pi.smul_apply,ha.off jk,smul_zero]
    rw [hp,Pi.sub_apply,Pi.smul_apply,hj.off ik,smul_zero,sub_zero] at bad
    exact hk.on bad
  have first : ¬d.Acts i i := by
    intro act
    have hit := h.thinNonzero si
    rw [← early] at hit
    exact nonzero inj (h.twiceLive i) (conserve (thin si (h.twiceLive i) (d.Y i))
      (h.one i).own ((h.one i).yes i) act hit)
  have shut : d.D i (d.U none) (d.E i) = 0 := h.sleep first (h.thinNonzero si) d.x
  obtain ⟨p,np⟩ := h.illum i
  have eq := kernel np (h.alive i) shut hide
  have hit := eq.move (h.twiceLive j)
  have test := h.offAxis sj (diff ij) hit
  have zero := (h.one i).own.off ij
  have mark := ((h.one i).yes i).off ij
  obtain ⟨c,ce⟩ := thin si (h.twiceLive i) (d.Y i)
  have t : d.C (d.B i (d.b i)) (d.A i (d.Y i)) j = 0 := by
    rw [ce,map_smul,Pi.smul_apply,zero,smul_zero]
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    t,zero_add,early] at mark
  have gone : d.C (d.U i) (d.A i (d.Y i)) j = 0 :=
    Classical.byContradiction fun n => smul_ne_zero (h.thinNonzero si) n mark
  obtain ⟨m,e⟩ := ((thin si (h.alive i) (d.Y i)).symm (live ((h.one i).yes i).nz)).trans eq
  exact test.on (by rw [e,map_smul,Pi.smul_apply,gone,smul_zero])

theorem Exact.loud (h : d.Exact) (i : K) : d.v none (d.b i) ≠ 0 := by
  by_cases wi : d.Wide i
  · obtain ⟨j,ij,early⟩ := h.secondShared i
    obtain ⟨k,ik,jk⟩ := last i j
    by_cases wj : d.Wide j
    · exact h.wideNonzero wi wj ij
    by_cases wk : d.Wide k
    · exact h.wideNonzero wi wk ik
    intro e
    have off := h.atCorner wi e
    have aj : d.Acts i j := fun ⟨p,hp⟩ => hp.on (off j ij p)
    have ak : d.Acts i k := fun ⟨p,hp⟩ => hp.on (off k ik p)
    have dep := kernel (h.twiceLive k) (h.alive i) (h.fails wk (diff ik) ak)
      (h.fails wk (diff jk) (h.bothThin wj wk jk early))
    exact h.twiceLive j (dep.kill (h.fails wj (diff ij) aj))
  exact h.thinNonzero wi

theorem Exact.lit (h : d.Exact) (ai : d.Acts i i) :
    d.D i (d.U none) (d.A i (d.H none (d.E i))) ≠ 0 := by
  have t := (d.response i ((h.mid i none i).2.2 rfl)).mpr ai
  change d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at t
  rw [h.blankMix] at t
  exact fun e => t (by rw [e,smul_zero])

theorem Exact.active (h : d.Exact) (wi : d.Wide i) (k : K) : d.Acts k i := by
  by_contra off
  obtain ⟨t,nt⟩ := h.illum k
  obtain ⟨q,rfl⟩ := cover wi t
  exact nt (h.sleep off (h.loud i) q)

theorem Exact.bottom (h : d.Exact) (k : K) (z : V) : d.D k (d.b none) z = 0 := by
  obtain ⟨x,rfl⟩ := cover h.wide z
  have t := d.silence k (h.endBlank k).2
  rw [d.erase] at t
  exact vanish (f := (d.D k (d.b none)).comp (d.A none)) (h.alive k)
    (h.ready k).free (d.silence k (h.endBlank k).1) t x

theorem Exact.bottomPair (h : d.Exact) (wi : d.Wide i) (k : K) (z : V) :
    d.D k (d.B none (d.b i)) z = 0 := by
  obtain ⟨q,rfl⟩ := cover wi z
  exact h.blankKill k i q

theorem Exact.delta (h : d.Exact) (wi : d.Wide i) (k : K) (z : V) :
    d.D k (d.B i (d.b i)) z = d.q i (d.b i) • d.D k (d.c i) z := by
  rw [h.change i,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    h.bottomPair wi,zero_add]

theorem Exact.spot (h : d.Exact) (wi : d.Wide i) (j : K) :
    d.q i (d.b i) ≠ 0 ∧ d.D (some j) (d.c i) ≠ 0 := by
  have z := (h.twice i).on (h.active wi j)
  rw [h.delta wi] at z
  exact ⟨fun e => z (by rw [e,zero_smul]), fun e => z (by rw [e];simp)⟩

theorem Exact.fixed (h : d.Exact) (wi : d.Wide i) (ij : i ≠ j) :
    Along (d.E (some j)) (d.A i (d.E (some j))) := by
  have a := (h.one i).off (diff ij.symm)
  change d.D (some j) (d.B i d.y) (d.A i (d.E (some j))) = 0 at a
  rw [h.change i,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at a
  have z : d.D (some j) (d.B none d.y) (d.A i (d.E (some j))) = 0 := h.bottom j _
  rw [z,zero_add] at a
  have n := (h.one i).on (h.active wi j)
  change d.D (some j) (d.B i d.y) (d.A i (d.Y (some j))) ≠ 0 at n
  rw [h.change i,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at n
  have z' : d.D (some j) (d.B none d.y) (d.A i (d.Y (some j))) = 0 := h.bottom j _
  rw [z',zero_add] at n
  have nz : d.q i d.y ≠ 0 := fun e => n (by rw [e,zero_smul])
  have no : d.D (some j) (d.c i) (d.A i (d.E (some j))) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero nz t a
  have off : d.D (some j) (d.B i (d.b i)) (d.A i (d.E (some j))) = 0 := by
    rw [h.delta wi,no,smul_zero]
  exact (kernel ((h.twice i).on (h.active wi j)) (nonzero wi (h.alive j))
    off ((h.twice i).off (diff ij.symm))).pull wi

theorem Exact.meet (h : d.Exact) (wi : d.Wide i) (wj : d.Wide j) (ij : i ≠ j) :
    d.B i (d.b (some j)) = d.B none (d.b (some j)) := by
  have e : d.D (some j) (d.B i (d.b (some j))) = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨p,rfl⟩ := cover wj z
    obtain ⟨q,rfl⟩ := cover wi p
    exact (h.wrong i j ij).zero (h.ready j) q
  have no : d.D (some j) (d.B none (d.b (some j))) = 0 := by
    apply LinearMap.ext
    exact h.bottomPair wj j
  rw [h.change i,map_add,map_smul,no,zero_add] at e
  have kill : d.q i (d.b (some j)) = 0 :=
    Classical.byContradiction fun n => smul_ne_zero n (h.spot wi j).2 e
  rw [h.change i,kill,zero_smul,add_zero]


theorem Exact.align (h : d.Exact) (wi : d.Wide i) (wj : d.Wide j) (ij : i ≠ j) :
    Along (d.E none) (d.E i) := by
  let f := d.view i (d.B i (d.b (some j)))
  have a : f (d.A (some j) (d.E i)) = 0 := (h.one j).off (diff ij)
  have b : f (d.A (some j) (d.E none)) = 0 := by
    unfold f
    rw [h.meet wi wj ij]
    exact d.silence i ((h.one j).no none (by simp))
  have n : f (d.A (some j) (d.Y i)) ≠ 0 := (h.one j).on (h.active wj i)
  exact (kernel n (nonzero wj h.start) b a).pull wj

theorem Exact.notTwoWide (h : d.Exact) (wi : d.Wide i) (wj : d.Wide j) (ij : i ≠ j) :
    False := by
  obtain ⟨k,ik,jk⟩ := last i j
  have dep := ((h.align wj wi ij.symm).symm (h.alive j)).trans (h.align wi wj ij)
  have x : Along (d.E (some j)) d.x :=
    (((h.fixed wi ij).symm (nonzero wi (h.alive j))).trans dep).pull wi
  have nz : d.A k (d.H none (d.E (some j))) ≠ 0 :=
    (x.map (d.H none)).move (live ((h.one k).yes none).nz)
  have own := h.lit (h.active wj j)
  have p := nonzero wj (nonzeroPair h i none)
  obtain ⟨t,nt⟩ := h.illum i
  have e := kernel nt p (h.dark ij (h.loud j)) (h.dark ik (h.loud k))
  have u := ((dep.symm (h.alive i)).map (d.H none)).map (d.A k)
  have v := ((dep.symm (h.alive i)).map (d.H none)).map (d.A (some j))
  exact own ((((u.symm nz).trans (e.symm (fun z => nz (u.zero z)))).trans v).kill
    (h.dark jk (h.loud k)))

theorem Exact.onlyWide (h : d.Exact) (wi : d.Wide i) : False := by
  obtain ⟨j,ij,early⟩ := h.secondShared i
  obtain ⟨k,ik,jk⟩ := last i j
  have sj : ¬d.Wide j := fun w => h.notTwoWide wi w ij
  have sk : ¬d.Wide k := fun w => h.notTwoWide wi w ik
  have ak := h.bothThin sj sk jk early
  have q := h.fails sk (diff jk) ak
  have fix := kernel (h.twiceLive k) (h.alive j) q (h.failsBlank sk jk ak)
  have apart : ¬Along (d.E j) (d.E k) := fun e => h.twiceLive k (e.kill q)
  have aj : d.Acts k j := by
    by_contra off
    have kill : d.D k (d.U none) (d.E j) = 0 := h.sleep off (h.loud j) d.x
    have f := fix.map (d.A i)
    obtain ⟨t,nt⟩ := h.illum k
    have fp := (h.fixed wi ij).trans f
    have van := kernel nt (h.alive j) kill (h.dark ik.symm (h.loud i))
    have inv := fp.symm (nonzero wi (nonzeroPair h j none))
    exact apart (((inv.trans van).pull wi).pull (h.flagWide none))
  have p := h.fails sj (diff jk.symm) aj
  by_cases a : d.Acts i j
  · have dep := kernel (h.twiceLive j) (h.alive k) p (h.fails sj (diff ij) a)
    have x : Along (d.E k) d.x :=
      (((h.fixed wi ik).symm (nonzero wi (h.alive k))).trans dep).pull wi
    exact h.alive j (x.kill p)
  by_cases b : d.Acts i k
  · have dep := kernel (h.twiceLive k) (h.alive j) q (h.fails sk (diff ik) b)
    have x : Along (d.E j) d.x :=
      (((h.fixed wi ij).symm (nonzero wi (h.alive j))).trans dep).pull wi
    exact h.alive k (x.kill q)
  obtain ⟨t,nt⟩ := h.illum i
  exact apart (kernel nt (h.alive j) (h.sleep a (h.loud j) d.x) (h.sleep b (h.loud k) d.x))

theorem Exact.finish (h : d.Exact) : False := by
  obtain ⟨i,j,ij,a,b⟩ := h.pair
  obtain ⟨k,ik,jk⟩ := last i j
  have small : ∀ i : K, ¬d.Wide i := fun _ hi => h.onlyWide hi
  have off : ∀ i j : K, i ≠ j → d.v i = d.v none → d.A j (d.E i) = 0 :=
    fun r s rs v => h.fails (small s) (diff rs) (h.bothThin (small r) (small s) rs v)
  have dep := kernel (h.twiceLive k) (h.alive i) (off i k ik a) (off j k jk b)
  exact h.twiceLive j (dep.kill (off i j ij a))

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
    (wide : Injective (d.A none))
    (step : ∀ s z, d.H s z = d.A s z + d.r s z • d.a s)
    (side : ∀ i : K, d.a i = d.a none ∨ d.r i = d.r none)
    (edit : ∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ), ∀ z, d.A i z = d.A none z + b z • a)
    (change : ∀ (i : K) z, d.B i z = d.B none z + d.q i z • d.c i)
    (early : ∀ i : K, ∃ t : ℚ, d.U i = d.U none + t • d.c i)
    (row : ∀ i : K, ∃ t : ℚ, ∀ z, d.v i z = d.v none z + t * d.q i z)
    (eitherFlag : ∀ i : K, d.U i = d.U none ∨ d.v i = d.v none)
    (pair : ∃ i j : K, i ≠ j ∧ d.v i = d.v none ∧ d.v j = d.v none) : d.Exact where
  wide := wide
  step := step
  side := side
  edit := edit
  change := change
  early := early
  row := row
  eitherFlag := eitherFlag
  pair := pair
  endBlank s := ⟨h.no [FC s, FC none] (by simp [legal,FC]) (by simp [good,FC]),
    h.no [GC s, FC none] (by simp [legal,FC,GC]) (by simp [good,FC,GC])⟩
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




theorem fitOne {B : L → Mat n} {s t : K → ℕ} (b : fit n B s t)
    (one : ∀ i, s i = 1) (cuts : ∀ i, t i ≤ 1) :
    ∃ (U : I → Y n) (v : I → Y n →ₗ[ℚ] ℚ) (c : K → Y n) (q : K → Y n →ₗ[ℚ] ℚ),
      (∀ i z, action (B (GC i)) z = action (B (FC i)) z + v i z • U i) ∧
      (∀ (i : K) z, action (B (FC i)) z = action (B DC) z + q i z • c i) ∧
      (∀ i : K, ∃ h : ℚ, U i = U none + h • c i) ∧
      (∀ i : K, ∃ h : ℚ, ∀ z, v i z = v none z + h * q i z) ∧
      (∀ i : K, U i = U none ∨ v i = v none) ∧
      (∀ i : K, t i = 0 → v i = v none) := by
  obtain ⟨u,v,sw,ch⟩ := b
  obtain ⟨a,cha⟩ := Classical.axiomOfChoice ch
  obtain ⟨b,chb⟩ := Classical.axiomOfChoice cha
  obtain ⟨h,col⟩ := Classical.axiomOfChoice chb
  let U : I → Y n
    | none => liftZ u
    | some i => if t i = 0 then liftZ (fun m => u m + h i 0 * a i 0 m)
      else liftZ u
  let f : I → Y n →ₗ[ℚ] ℚ
    | none => dot v
    | some i => if t i = 0 then dot v else dot (fun j => v j + h i 0 * b i 0 j)
  refine ⟨U,f,fun i => liftZ (a i 0),fun i => dot (b i 0),?_,?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact update sw
    by_cases i0 : t i = 0
    · simp only [U,f,if_pos i0]
      apply update
      intro m j
      simpa [FC,GC,i0,one,Fin.sum_univ_two] using (col i m j).2
    have i1 : t i = 1 := by
      have := cuts i
      omega
    simp only [U,f,if_neg i0]
    apply update
    intro m j
    simpa [FC,GC,i1,one,Fin.sum_univ_two] using (col i m j).2
  · intro i
    apply update
    intro m j
    simpa [FC,DC,one,Fin.sum_univ_two] using (col i m j).1
  · intro i
    by_cases i0 : t i = 0
    · refine ⟨(h i 0 : ℚ),?_⟩
      funext m
      simp [U,i0,liftZ]
    exact ⟨0,by simp [U,i0]⟩
  · intro i
    by_cases i0 : t i = 0
    · exact ⟨0,by simp [f,i0]⟩
    refine ⟨(h i 0 : ℚ),?_⟩
    intro z
    simp only [f,if_neg i0,dot,LinearMap.coe_mk,AddHom.coe_mk,Int.cast_add,Int.cast_mul,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  · intro i
    by_cases i0 : t i = 0
    · exact Or.inr (by simp [f,i0])
    exact Or.inl (by simp [U,i0])
  · intro i i0
    simp [f,i0]

theorem wideMap {T : Mat 2} (det : T 0 0 * T 1 1 ≠ T 0 1 * T 1 0) :
    Injective (action T) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have n : (T 0 0 : ℚ) * T 1 1 - (T 0 1 : ℚ) * T 1 0 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast det)
  have f (i : Fin 2) : (T i 0 : ℚ) * z 0 + T i 1 * z 1 = 0 := by
    simpa [action,Fin.sum_univ_two] using congrFun hz i
  funext i
  change z i = 0
  apply (mul_eq_zero.mp ?_).resolve_left n
  fin_cases i
  · change ((T 0 0 : ℚ) * T 1 1 - (T 0 1 : ℚ) * T 1 0) * z 0 = 0
    calc
      _ = T 1 1 * ((T 0 0 : ℚ) * z 0 + T 0 1 * z 1) -
          T 0 1 * ((T 1 0 : ℚ) * z 0 + T 1 1 * z 1) := by ring
      _ = 0 := by rw [f,f,mul_zero,mul_zero,sub_zero]
  · change ((T 0 0 : ℚ) * T 1 1 - (T 0 1 : ℚ) * T 1 0) * z 1 = 0
    calc
      _ = T 0 0 * ((T 1 0 : ℚ) * z 0 + T 1 1 * z 1) -
          T 1 0 * ((T 0 0 : ℚ) * z 0 + T 0 1 * z 1) := by ring
      _ = 0 := by rw [f,f,mul_zero,mul_zero,sub_zero]

theorem coordinate {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit 4 B s t)
    (one : ∀ i, r i = 1) (leftCut : ∀ i, p i ≤ 1)
    (two : ∀ i, s i = 1) (rightCut : ∀ i, t i ≤ 1)
    (pair : ∃ i j : K, i ≠ j ∧ t i = 0 ∧ t j = 0)
    (det : A DC 0 0 * A DC 1 1 ≠ A DC 0 1 * A DC 1 0)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,w,m,rw0,hw,ed,_,_,side,_⟩ := fitOne a one leftCut
  obtain ⟨U,v,c,q,hv,ch,hc,hr,hs,hh⟩ := fitOne b two rightCut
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
  obtain ⟨i,j,ij,hi,hj⟩ := pair
  exact (Reader.ofTests h (wideMap det) hw side (fun l => ⟨m l,rw0 l,ed l⟩)
    ch hc hr hs ⟨i,j,ij,hh i hi,hh j hj⟩).finish

end ClearPlane

theorem OG.S10de157ca4a1979cfd57cfee7b7b64f7 : let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,1] ![1,0,0] ∧
  fit 4 B ![1,1,1] ![0,1,0] ∧
  run 2 A x [(none, false)] 0 * run 2 A x [(none, true)] 1 ≠ run 2 A x [(none, false)] 1 * run 2 A x [(none, true)] 0 ∧
  A (none, false) 0 0 * A (none, false) 1 1 ≠ A (none, false) 0 1 * A (none, false) 1 0 ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M L fit run h
  obtain ⟨A,B,x,y,C,_,_,ha,hb,_,hdet,ok⟩ := h
  exact ClearPlane.coordinate (x:=x) (y:=y) (C:=C) ha hb
    (by decide) (by decide) (by decide) (by decide) (by decide) hdet ok
