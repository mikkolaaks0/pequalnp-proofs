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

end ClearPlane

namespace NarrowPlane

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
  small : ¬Injective (d.A none)
  branch : d.a (some 0) = d.a none
  leaf : ∀ i : K, i ≠ 0 → d.r i = d.r none
  red : d.U (some 0) = d.U none
  shared : ∀ i : K, i ≠ 0 → d.v i = d.v none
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
  bothFlags : ∀ i l k : K, d.C (d.G i (d.G l d.y)) (d.H l (d.Y i)) k ≠ 0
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

theorem Exact.blankAlive (h : d.Exact) : ∃ t, d.A none t ≠ 0 := by
  by_contra! no
  have a (v : V) : Along (d.a none) (d.H none v) :=
    ⟨d.r none v,by rw [h.step,no,zero_add]⟩
  let p : V := ![1,0]
  let q : V := ![0,1]
  have np : p ≠ 0 := fun e => one_ne_zero (show (1 : ℚ) = 0 from congrFun e 0)
  have dep := ((a p).symm (nonzero (h.flagWide none) np)).trans (a q)
  obtain ⟨r,e⟩ := dep.pull (h.flagWide none)
  have t := congrFun e 1
  change (1 : ℚ) = r • (0 : ℚ) at t
  exact one_ne_zero (t.trans (smul_zero _))

theorem Exact.blankReady (h : d.Exact) (n : d.E none ≠ 0) : d.Ready none := by
  obtain ⟨i,act⟩ := someActive (d.C (d.U none))
  exact ⟨n,h.free act (by simp)⟩

theorem Exact.rowLive (h : d.Exact) (start : d.E none ≠ 0) : d.r none d.x ≠ 0 := by
  intro e
  apply (h.blankReady start).free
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

theorem Exact.lateUnready (h : d.Exact) (start : d.E none ≠ 0) (si : ¬d.Wide i) (eq : Along (d.E i) (d.Y i)) :
    d.a i = d.a none := by
  rcases h.side i with e|e
  · exact e
  have n : d.r i d.x ≠ 0 := by rw [e];exact h.rowLive start
  obtain ⟨r,t⟩ := eq
  have one : d.r i d.x • d.a i = (r - 1) • d.E i := by
    rw [sub_smul,one_smul,← t,Y,h.step,E,add_sub_cancel_left]
  exact (h.outside si ⟨(d.r i d.x)⁻¹ * (r - 1),by rw [mul_smul,← one,inv_smul_smul₀ n]⟩).elim

theorem Exact.notBlank (h : d.Exact) (start : d.E none ≠ 0) (si : ¬d.Wide i) (late : d.a i = d.a none) :
    ¬d.Acts none i := by
  intro act
  have dead := h.fails si (by simp) act
  have q := h.failsFlag si (by simp) act i
  have z : d.H i (d.E none) = d.r i (d.E none) • d.a none := by
    rw [h.step,late,dead,zero_add]
  have n : d.r i (d.E none) ≠ 0 := by
    intro e
    exact nonzero (h.flagWide i) start (by rw [z,e,zero_smul])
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

theorem Exact.thinLine (h : d.Exact) (si : ¬d.Wide i) (dead : d.E none = 0)
    (z : V) : Along (d.E i) (d.A none z) := by
  obtain ⟨a,b,eq⟩ := h.edit i
  have dep : Along a (d.E i) := ⟨b d.x,by rw [E,eq,show d.A none d.x = 0 from dead,zero_add]⟩
  obtain ⟨c,m⟩ := dep.symm (h.alive i)
  obtain ⟨r,t⟩ := thin si (h.alive i) z
  change d.A i z = r • d.E i at t
  exact ⟨r-b z*c,by rw [sub_smul,mul_smul,← m,← t,eq,add_sub_cancel_right]⟩

theorem Exact.follows (h : d.Exact) (dep : Along (d.E i) (d.Y i))
    (wj : d.Wide j) (ij : i ≠ j) : Along (d.E i) (d.E j) := by
  have a := (h.locked dep ij).2
  have c := contrast ((dep.map (d.A j)).map (d.A j)) ((h.twice j).no i (diff ij))
    ((h.twice j).yes i)
  have e : Along (d.E i) (d.A j (d.E i)) := ((a.dep c.2).pull (h.lock dep).1).pull wj
  exact e.trans (h.otherLine dep ij)

theorem Exact.thinReady (h : d.Exact) (si : ¬d.Wide i) : d.Ready i := by
  refine ⟨h.alive i,?_⟩
  intro dep
  have start : d.E none ≠ 0 := by
    intro dead
    obtain ⟨z,nz⟩ := h.blankAlive
    have same {j : K} (ij : i ≠ j) : Along (d.E i) (d.E j) := by
      by_cases wj : d.Wide j
      · exact h.follows dep wj ij
      exact (h.thinLine si dead z).trans ((h.thinLine wj dead z).symm nz)
    obtain ⟨j,k,ij,ik,jk⟩ := three i
    exact h.separate dep ij ik jk (((same ij).symm (h.alive j)).trans (same ik))
  have late := h.lateUnready start si dep
  have early : d.v i = d.v none := by
    rcases h.eitherFlag i with v|v
    · obtain ⟨j,k,ij,ik,jk⟩ := three i
      have act := missThird (h.locked dep ij).2 (h.locked dep ik).2 jk ij.symm ik.symm
      rw [v] at act
      exact False.elim (h.notBlank start si late act)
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
  have z : d.A i (d.A none (d.E i)) = 0 := by
    by_contra nz
    have own := (h.mid i none i).2.2 rfl
    rw [d.flag,n,zero_smul,add_zero] at own
    exact own.nz ((thin si nz _).kill (h.edge i i).1)
  have q : d.A i (d.H none (d.E i)) = 0 := by
    rw [h.step,map_add,map_smul,z,flag.kill dead,smul_zero,add_zero]
  have r := (h.steady dep ij none).kill dead
  have inv := cover (h.flagWide none) d.x
  obtain ⟨w,hw⟩ := inv
  have eq := vanish (f := (d.A i).comp (d.H none)) (h.alive j)
    (fun e => h.twiceLive i (e.kill dead)) r q w
  rw [LinearMap.comp_apply,hw] at eq
  exact h.alive i eq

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
    exact (h.thinReady wi).free dep
  exact a.1 (by rw [h.shared i i0,← h.shared j j0,(h.lock back).2])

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
  obtain ⟨r,e⟩ := h.row 0
  intro t
  exact diff (by rw [e,t,mul_zero,add_zero])

theorem Exact.eqRed (h : d.Exact) {z : W}
    (e : d.q 0 z = 0) : d.v (some 0) z = d.v none z :=
  Classical.byContradiction fun n => h.chanRed n e

theorem Exact.held (h : d.Exact) (sj : ¬d.Wide j)
    (kj : k ≠ j) (inj : Injective (d.C (d.U k))) (hit : d.A j (d.E k) ≠ 0)
    (l : K) : Along (d.E j) (d.H l (d.E j)) := by
  have one := h.offAxis sj (diff kj) hit
  have cmp := (thin sj hit (d.Y k)).map (d.H l)
  have test := (contrast cmp (h.tailOff j l k kj) (h.tail j l k)).2
  have dep := (one.dep test).pull inj
  exact dep.trans (((thin sj (h.alive j) (d.E k)).symm hit).map _)

theorem Exact.offFlag (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (l : K) (n : d.A i (d.H l (d.E s)) ≠ 0) : Pure (d.C (d.U s) (d.E i)) i := by
  have cmp := thin si n (d.H l (d.Y s))
  have a := (contrast cmp ((h.head i l).no s ne) ((h.head i l).yes s)).2
  obtain ⟨_,e⟩ := (thin si (h.alive i) (d.H l (d.E s))).map (d.C (d.U s))
  exact Pure.back e a

theorem Exact.offBlank (h : d.Exact) (si : ¬d.Wide i) (ne : j ≠ i)
    (n : d.A i (d.H none (d.E j)) ≠ 0) : Pure (d.C (d.U j) (d.E i)) i := by
  have cmp := thin si n (d.H none (d.Y j))
  have a := (contrast cmp ((h.mid i none j).2.1 ne) ((h.mid i none j).1)).2
  obtain ⟨_,e⟩ := (thin si (h.alive i) (d.H none (d.E j))).map (d.C (d.U j))
  exact Pure.back e a

theorem Exact.offRed (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (ns : d.E s ≠ 0) (rp : d.a s = d.a i) : Pure (d.C (d.U s) (d.E i)) i := by
  by_cases z : d.A i (d.E s) = 0
  · have nz : d.A i (d.a i) ≠ 0 := by
      intro e
      exact live ((h.one i).yes s).nz (by rw [Y,h.step,rp,map_add,map_smul,e,smul_zero,add_zero]; exact z)
    have flag := nonzero (h.flagWide i) ns
    rw [h.step,z,zero_add] at flag
    have r : d.r i (d.E s) ≠ 0 := fun e => flag (by rw [e,zero_smul])
    apply h.offFlag si ne i
    rw [h.step,z,zero_add,map_smul]
    exact smul_ne_zero r nz
  exact h.offAxis si ne z

theorem Exact.seed (h : d.Exact) (si : ¬d.Wide i) (late : d.a i = d.a none)
    (n : d.E none ≠ 0) : Pure (d.C (d.U none) (d.E i)) i :=
  h.offRed si (by simp) n late.symm

theorem Exact.edgeThin (h : d.Exact) (si : ¬d.Wide i)
    (n : d.A i (d.E none) ≠ 0) : d.v none (d.b i) ≠ 0 := by
  exact (contrast (thin si n (d.Y none)) ((h.one i).no none (by simp)) ((h.one i).yes none)).1

theorem Exact.silentThin (_h : d.Exact) (si : ¬d.Wide i) {l : I}
    {z : W} (a : Pure (d.C (d.B i z) (d.A i (d.H l (d.E i)))) i)
    (b : Pure (d.C (d.G i z) (d.A i (d.H l (d.Y i)))) i)
    (hit : d.v i z ≠ 0) (ij : i ≠ j) : d.C (d.U i) (d.E i) j = 0 := by
  obtain ⟨r,e⟩ := thin si (live a.nz) (d.H l (d.Y i))
  have vanish : d.C (d.B i z) (d.A i (d.H l (d.Y i))) j = 0 := by
    rw [e,map_smul,Pi.smul_apply,a.off ij,smul_zero]
  have zero := b.off ij
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    vanish,zero_add] at zero
  have deleted : d.C (d.U i) (d.A i (d.H l (d.Y i))) j = 0 :=
    Classical.byContradiction fun n => smul_ne_zero hit n zero
  obtain ⟨m,eq⟩ := thin si (live b.nz) d.x
  rw [E,eq,map_smul,Pi.smul_apply,deleted,smul_zero]

theorem Exact.selfThin (h : d.Exact) (si : ¬d.Wide i)
    (hit : d.v i (d.b i) ≠ 0) (ij : i ≠ j) : d.C (d.U i) (d.E i) j = 0 := by
  have a := (h.one i).own
  have b := (h.one i).yes i
  obtain ⟨r,e⟩ := thin si (h.twiceLive i) (d.Y i)
  have vanish : d.C (d.B i (d.b i)) (d.A i (d.Y i)) j = 0 := by
    rw [e,map_smul,Pi.smul_apply,a.off ij,smul_zero]
  have zero := b.off ij
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    vanish,zero_add] at zero
  have deleted : d.C (d.U i) (d.A i (d.Y i)) j = 0 :=
    Classical.byContradiction fun n => smul_ne_zero hit n zero
  obtain ⟨m,eq⟩ := thin si (live b.nz) d.x
  rw [E,eq,map_smul,Pi.smul_apply,deleted,smul_zero]

theorem Exact.sharesKer (h : d.Exact) (si : ¬d.Wide i)
    (apart : ¬Along (d.E i) (d.E none)) (z : V) (zero : d.A none z = 0) :
    d.A i z = 0 := by
  by_contra n
  obtain ⟨a,f,edit⟩ := h.edit i
  have eq : Along a (d.A i z) := ⟨f z,by rw [edit,zero,zero_add]⟩
  obtain ⟨c,t⟩ := (thin si (h.alive i) z).trans (eq.symm n)
  apply apart
  refine ⟨1-f d.x*c,?_⟩
  change d.A none d.x = (1-f d.x*c) • d.A i d.x
  rw [sub_smul,one_smul,mul_smul,← t,edit,add_sub_cancel_right]

theorem Exact.nil (h : d.Exact) (si : ¬d.Wide i)
    (start : d.E none ≠ 0) (zero : d.A i (d.E none) = 0) :
    d.A none (d.E none) = 0 := by
  have off : ¬Along (d.E i) (d.E none) :=
    fun e => h.twiceLive i ((e.symm start).kill zero)
  by_contra nz
  obtain ⟨r,t⟩ := thin h.small nz d.x
  have u := h.sharesKer si off (d.x - r • d.E none) (by rw [map_sub,map_smul,← t,sub_self])
  rw [map_sub,map_smul,zero,smul_zero,sub_zero] at u
  exact h.alive i u

theorem Exact.seenOff (h : d.Exact) (si : ¬d.Wide i)
    (start : d.E none ≠ 0) (zero : d.A i (d.E none) = 0)
    (z : V) (nz : z ≠ 0) : d.A i z ≠ 0 ∨ d.A i (d.H none z) ≠ 0 := by
  by_cases a : d.A i z = 0
  · right
    have dep := kernel (h.twiceLive i) start zero a
    have away : ¬Along (d.E none) (d.H none (d.E none)) := by
      intro rel
      obtain ⟨m,e⟩ := rel
      rw [h.step,h.nil si start zero,zero_add] at e
      have n : d.r none (d.E none) ≠ 0 := by
        intro q
        exact nonzero (h.flagWide none) start
          (by rw [h.step,h.nil si start zero,q,zero_smul,zero_add])
      have dir : Along (d.E none) (d.a none) :=
        ⟨(d.r none (d.E none))⁻¹*m,by rw [mul_smul,← e,inv_smul_smul₀ n]⟩
      obtain ⟨r,t⟩ := dir
      apply (h.blankReady start).free
      refine ⟨1+d.r none d.x*r,?_⟩
      rw [Y,h.step,t,add_smul,one_smul,mul_smul]
      rfl
    intro b
    exact away ((kernel (h.twiceLive i) start zero b).trans ((dep.symm nz).map _))
  exact Or.inl a

theorem Exact.nilOff (h : d.Exact) (si : ¬d.Wide i)
    (start : d.E none ≠ 0) (zero : d.A i (d.E none) = 0)
    (ji : j ≠ i) : Pure (d.C (d.U j) (d.E i)) i := by
  rcases h.seenOff si start zero (d.E j) (h.alive j) with n|n
  · exact h.offAxis si (diff ji) n
  exact h.offBlank si ji n

theorem Exact.apartEarly (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (ij : i ≠ j) (i0 : i ≠ 0) : ¬Along (d.E i) (d.E j) := by
  intro dep
  have a := h.offAxis sj (diff ij) (dep.move (h.twiceLive j))
  have no : d.v none (d.b i) = 0 := by
    by_contra v
    have e : d.C (d.U i) (d.E i) j = 0 := h.selfThin si (by rw [h.shared i i0];exact v) ij
    obtain ⟨c,r⟩ := dep
    exact a.on (by rw [r,map_smul,Pi.smul_apply,e,smul_zero])
  have zero : d.A i (d.E none) = 0 :=
    Classical.byContradiction fun n => h.edgeThin si n no
  obtain ⟨k,ik,jk⟩ := last i j
  by_cases start : d.E none ≠ 0
  · have off : ¬Along (d.E j) (d.E none) := fun e =>
      h.twiceLive i (((dep.trans e).symm start).kill zero)
    have z := h.sharesKer sj off _ (h.nil si start zero)
    exact (h.nilOff si start zero ik.symm).apart (h.nilOff sj start z jk.symm)
      ij (dep.map _)
  have dead : d.E none = 0 := Classical.byContradiction start
  by_cases j0 : j = 0
  · have k0 : k ≠ 0 := fun t => jk (j0.trans t.symm)
    by_cases wk : d.Wide k
    · exact h.firstHidden si wk ik.symm (by rw [h.shared k k0,no])
    obtain ⟨z,nz⟩ := h.blankAlive
    have ex := (h.thinLine si dead z).trans ((h.thinLine wk dead z).symm nz)
    have x := (ex.symm (h.alive k)).move (h.twiceLive i)
    have y := ((ex.symm (h.alive k)).trans dep).move (h.twiceLive j)
    exact (h.offAxis si (diff ik.symm) x).apart (h.offAxis sj (diff jk.symm) y) ij (dep.map _)
  have x := (dep.symm (h.alive j)).move (h.twiceLive i)
  have n := (contrast (thin si x (d.Y j)) ((h.one i).no j (diff ij.symm))
    ((h.one i).yes j)).1
  exact n (by rw [h.shared j j0,no])

theorem Exact.apart (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (ij : i ≠ j) : ¬Along (d.E i) (d.E j) := by
  by_cases n : i = 0
  · exact fun a => h.apartEarly sj si ij.symm (fun e => ij (n.trans e.symm))
      (a.symm (h.alive j))
  exact h.apartEarly si sj ij n

theorem Exact.begin (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (ij : i ≠ j) : d.E none ≠ 0 := by
  intro dead
  obtain ⟨z,nz⟩ := h.blankAlive
  exact h.apart si sj ij ((h.thinLine si dead z).trans ((h.thinLine sj dead z).symm nz))

theorem Exact.missing (h : d.Exact) (si : ¬d.Wide i)
    (start : d.E none ≠ 0) (i0 : i ≠ 0) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Pure (d.C (d.U i) (d.E j)) j) (b : Pure (d.C (d.U i) (d.E k)) k) : False := by
  have off : ∀ l : K, i ≠ l → d.C (d.U i) (d.E i) l = 0 := by
    intro l il
    by_cases zero : d.A i (d.E none) = 0
    · obtain ⟨m,im,eq⟩ := h.secondShared i
      rcases h.seenOff si start zero _ (h.alive m) with n|n
      · have p := (contrast (thin si n (d.Y m)) ((h.one i).no m (diff im.symm))
          ((h.one i).yes m)).1
        exact h.selfThin si (by rw [h.shared i i0,← eq]; exact p) il
      have u := (contrast (thin si n (d.H none (d.Y m))) ((h.mid i none m).2.1 im.symm)
        (h.mid i none m).1).1
      exact h.silentThin si ((h.mid i none i).2.2 rfl) (h.mid i none i).1
        (by rw [h.shared i i0,← eq];exact u) il
    exact h.selfThin si (by rw [h.shared i i0]; exact h.edgeThin si zero) il
  have z : d.C (d.U i) (d.E i) = 0 := by
    funext l
    by_cases e : i = l
    · subst l
      exact imageOff a b jk ij.symm ik.symm _
    exact off l e
  exact nonzero (distinctImage a b jk) (h.alive i) z

theorem Exact.twoNil (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j) (sk : ¬d.Wide k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : d.A i (d.E none) = 0) (b : d.A j (d.E none) = 0) : False := by
  have n := h.begin si sj ij
  by_cases k0 : k = 0
  · have i0 : i ≠ 0 := fun e => ik (e.trans k0.symm)
    have j0 : j ≠ 0 := fun e => jk (e.trans k0.symm)
    by_cases z : d.A k (d.E i) = 0
    · have x : d.A k (d.E j) ≠ 0 := fun v =>
        h.apart si sj ij (kernel (h.twiceLive k) (h.alive i) z v)
      exact h.missing sj n j0 ij.symm jk ik (h.nilOff si n a ij.symm)
        (h.offAxis sk (diff jk) x)
    exact h.missing si n i0 ij ik jk (h.nilOff sj n b ij)
      (h.offAxis sk (diff ik) z)
  exact h.missing sk n k0 ik.symm jk.symm ij (h.nilOff si n a ik.symm)
    (h.nilOff sj n b jk.symm)

theorem Exact.oneNil (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j) (sk : ¬d.Wide k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : d.A i (d.E none) = 0) : False := by
  have n := h.begin si sj ij
  by_cases e : Along (d.E j) (d.E none)
  · have t : ¬Along (d.E k) (d.E none) :=
      fun c => h.apart sj sk jk (e.trans (c.symm n))
    exact h.twoNil si sk sj ik ij jk.symm a (h.sharesKer sk t _ (h.nil si n a))
  exact h.twoNil si sj sk ij ik jk a (h.sharesKer sj e _ (h.nil si n a))

theorem Exact.notThree (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j) (sk : ¬d.Wide k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  by_cases a : d.A i (d.E none) = 0
  · exact h.oneNil si sj sk ij ik jk a
  by_cases b : d.A j (d.E none) = 0
  · exact h.oneNil sj si sk ij.symm jk ik b
  by_cases c : d.A k (d.E none) = 0
  · exact h.oneNil sk si sj ik.symm jk.symm ij c
  exact missThird (h.offAxis si (s := none) (by simp) a)
    (h.offAxis sj (s := none) (by simp) b) ij ik jk ⟨_,h.offAxis sk (s := none) (by simp) c⟩

theorem Exact.fixedRow (h : d.Exact) (si : ¬d.Wide i) (i0 : i ≠ 0)
    (fix : Along (d.E i) (d.H i (d.E i))) : d.r none (d.E i) = 0 := by
  by_contra n
  obtain ⟨m,e⟩ := fix
  obtain ⟨t,a⟩ := thin si (h.alive i) (d.E i)
  change d.A i (d.E i) = t • d.E i at a
  have eq : d.r none (d.E i) • d.a i = (m - t) • d.E i := by
    rw [sub_smul,← e,← a,h.step,h.leaf i i0,add_sub_cancel_left]
  exact h.outside si ⟨(d.r none (d.E i))⁻¹*(m - t),by rw [mul_smul,← eq,inv_smul_smul₀ n]⟩

theorem Exact.blankHeld (h : d.Exact) (si : ¬d.Wide i)
    (inj : Injective (d.C (d.U none))) (hit : d.A i (d.E none) ≠ 0)
    (l : K) : Along (d.E i) (d.H l (d.E i)) := by
  have one := h.offAxis si (s := none) (by simp) hit
  have cmp := (thin si hit (d.Y none)).map (d.H l)
  have test := (contrast cmp (h.blankTail i l).2 (h.blankTail i l).1).2
  have dep := (one.dep test).pull inj
  exact dep.trans (((thin si (h.alive i) (d.E none)).symm hit).map _)

theorem Exact.narrowShift (h : d.Exact) (sj : ¬d.Wide j)
    (ready : d.Ready s) (off : ¬d.Acts s j) (n : d.v j (d.b j) ≠ 0) :
    d.D s (d.U j) (d.E j) = 0 := by
  have t := h.inactive ready off j d.x
  have zero : d.D s (d.U j) (d.A j (d.E j)) = 0 :=
    Classical.byContradiction fun m => smul_ne_zero n m t
  exact ((thin sj (h.alive j) (d.E j)).symm (h.twiceLive j)).kill zero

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

theorem earlyWide (h : d.Twin i j k) (ri : d.A i (d.E none) ≠ 0)
    (rj : d.A j (d.E none) ≠ 0) : k ≠ 0 := by
  intro k0
  have inj := distinctImage (h.toExact.offAxis h.si (s := none) (by simp) ri)
    (h.toExact.offAxis h.sj (s := none) (by simp) rj) h.ij
  have ei := h.toExact.fixedRow h.si (fun e => h.ik (e.trans k0.symm))
    (h.toExact.blankHeld h.si inj ri i)
  have ej := h.toExact.fixedRow h.sj (fun e => h.jk (e.trans k0.symm))
    (h.toExact.blankHeld h.sj inj rj j)
  exact h.toExact.rowLive h.start (vanish (h.alive i) h.ne ei ej d.x)

theorem bothHit (h : d.Twin i j k) (ri : d.A i (d.E none) ≠ 0)
    (rj : d.A j (d.E none) ≠ 0) (j0 : j ≠ 0) : False := by
  have k0 := h.earlyWide ri rj
  have i0 : i = 0 := by
    have test : ∀ i j k : K, i ≠ j → i ≠ k → j ≠ k → j ≠ 0 → k ≠ 0 → i = 0 := by decide
    exact test i j k h.ij h.ik h.jk j0 k0
  have u : d.U i = d.U none := by rw [i0,h.red]
  have a : Pure (d.C (d.U i) (d.E i)) i := by
    rw [u]; exact h.toExact.offAxis h.si (by simp) ri
  have b : Pure (d.C (d.U i) (d.E j)) j := by
    rw [u]; exact h.toExact.offAxis h.sj (by simp) rj
  have inj : Injective (d.C (d.U none)) := by
    rw [← u];exact distinctImage a b h.ij
  have f := h.toExact.blankHeld h.sj inj rj
  have r := h.toExact.fixedRow h.sj j0 (f j)
  have fk := f k
  rw [h.step,h.leaf k k0,r,zero_smul,add_zero] at fk
  have axis := missThird a b h.ij h.ik h.jk
  have e := h.toExact.thinReady h.si
  have n : d.v j (d.b j) ≠ 0 := by
    rw [h.shared j j0]
    exact h.toExact.edgeThin h.sj rj
  have z := h.toExact.narrowShift h.sj e (fun x => x ⟨_,b⟩) n
  have dep := (h.toExact.offset e axis h.wk h.jk (diff h.ik)).mp
    (by rw [fk.kill z,smul_zero])
  exact h.ne ((h.toExact.blankHeld h.si inj ri j).trans dep)

theorem atBlank (h : d.Twin i j k) : Pure (d.C (d.U none) (d.E i)) i := by
  by_cases a : d.A i (d.E none) = 0
  · by_cases i0 : i = 0
    · exact h.toExact.seed h.si (by rw [i0,h.branch]) h.start
    rw [← h.red]
    exact h.toExact.nilOff h.si h.start a (Ne.symm i0)
  exact h.toExact.offAxis h.si (by simp) a

theorem lit (h : d.Twin i j k) : d.Acts none k :=
  missThird h.atBlank h.flip.atBlank h.ij h.ik h.jk

theorem cold (h : d.Twin i j k) : ¬d.Acts none i :=
  fun a => a ⟨_,h.atBlank⟩

theorem nilBlock (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (zero : ∀ z, d.D none (d.U i) z = 0) : False := by
  have dep := (h.toExact.offset (h.toExact.blankReady h.start) h.lit h.wk h.ik
    (by simp)).mp (by rw [zero,smul_zero])
  have n := nonzero (h.flagWide i) h.start
  have line : Along (d.a i) (d.H i (d.E none)) :=
    ⟨d.r i (d.E none),by rw [h.step,ri,zero_add]⟩
  exact h.toExact.outside h.si ((dep.symm (h.alive i)).trans (line.symm n))

theorem doubleVoid (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) = 0) (i0 : i ≠ 0) : False := by
  have ne : d.A i (d.E j) ≠ 0 := by
    intro z
    have line := kernel (h.twiceLive i) h.start ri z
    exact h.twiceLive j (line.kill rj)
  have ex : d.A j (d.E i) ≠ 0 := by
    intro z
    have line := kernel (h.twiceLive j) h.start rj z
    exact h.twiceLive i (line.kill ri)
  have n : d.v i (d.b i) ≠ 0 := by
    rw [h.shared i i0]
    by_cases j0 : j = 0
    · have k0 : k ≠ 0 := fun e => h.jk (j0.trans e.symm)
      rw [← h.shared k k0]
      exact h.toExact.firstHidden h.si h.wk h.ik.symm
    rw [← h.shared j j0]
    exact (contrast (thin h.si ne (d.Y j)) ((h.one i).no j (diff h.ij.symm))
      ((h.one i).yes j)).1
  have m := (contrast (thin h.sj ex (d.Y i)) ((h.one j).no i (diff h.ij))
    ((h.one j).yes i)).1
  have ready := h.toExact.blankReady h.start
  have a := h.toExact.narrowShift h.si ready h.cold n
  have test := h.toExact.inactive ready h.flip.cold i d.x
  have z : d.D none (d.U i) (d.A j (d.E i)) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero m t test
  have b := ((thin h.sj (h.alive j) (d.E i)).symm ex).kill z
  exact h.nilBlock ri (vanish (h.alive i) h.ne a b)

theorem nilOther (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) : Along (d.E none) (d.E j) := by
  by_contra off
  have t : ¬Along (d.E j) (d.E none) := fun e => off (e.symm h.start)
  exact rj (h.toExact.sharesKer h.sj t _ (h.toExact.nil h.si h.start ri))

theorem redOnly (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) : j = 0 := by
  by_contra j0
  have inj := distinctImage h.atBlank h.flip.atBlank h.ij
  have row := h.toExact.fixedRow h.sj j0 (h.toExact.blankHeld h.sj inj rj j)
  have z := (h.nilOther ri rj).kill (h.toExact.nil h.si h.start ri)
  exact nonzeroPair h.toExact j none (by rw [h.step,z,row,zero_smul,add_zero])

theorem redAt (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) {l : K} (lj : l ≠ j) :
    Pure (d.C (d.U l) (d.E j)) j := by
  by_cases z : d.A j (d.E l) = 0
  · by_cases q : d.A j (d.H j (d.E l)) = 0
    · have eq : d.a j = d.a none := by rw [h.redOnly ri rj,h.branch]
      have dep : Along (d.a none) (d.H j (d.E l)) :=
        ⟨d.r j (d.E l),by rw [h.step,eq,z,zero_add]⟩
      have dead := (dep.symm (nonzeroPair h.toExact l j)).kill q
      apply h.toExact.offBlank h.sj lj
      intro e
      rw [h.step,map_add,map_smul,dead,smul_zero,add_zero] at e
      have u : d.A none (d.E l) = 0 := by
        by_contra n
        exact rj (((thin h.small h.start (d.E l)).symm n).kill e)
      have t := kernel h.start h.start (h.toExact.nil h.si h.start ri) u
      exact rj ((t.symm (h.alive l)).kill z)
    exact h.toExact.offFlag h.sj (diff lj) j q
  exact h.toExact.offAxis h.sj (diff lj) z

theorem onLine (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) : Along (d.E none) (d.E k) := by
  by_cases n : d.A i (d.E k) ≠ 0
  · have a := h.toExact.offAxis h.si (diff h.ik.symm) n
    have b := h.redAt ri rj h.jk.symm
    have held := h.toExact.held h.si h.ik.symm (distinctImage a b h.ij) n i
    have i0 : i ≠ 0 := fun e => h.ij (e.trans (h.redOnly ri rj).symm)
    have row := h.toExact.fixedRow h.si i0 held
    have seen := (h.mid i none i).2.2 rfl
    have q : d.A i (d.H none (d.E i)) ≠ 0 := live seen.nz
    rw [h.step,row,zero_smul,add_zero] at q
    exact False.elim (q ((thin h.small h.start (d.E i)).kill ri))
  exact kernel (h.twiceLive i) h.start ri (Classical.byContradiction n)

theorem blankOff (h : d.Twin i j k) (p : V) : d.C (d.U none) p k = 0 :=
  imageOff h.atBlank h.flip.atBlank h.ij h.ik h.jk p

theorem leftOff (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) (p : V) : d.C (d.U i) p k = 0 := by
  obtain ⟨r,t,rfl⟩ := plane (h.alive i) h.ne p
  have i0 : i ≠ 0 := fun e => h.ij (e.trans (h.redOnly ri rj).symm)
  have k0 : k ≠ 0 := fun e => h.jk ((h.redOnly ri rj).trans e.symm)
  have n : d.v i (d.b i) ≠ 0 := by
    rw [h.shared i i0,← h.shared k k0]
    exact h.toExact.firstHidden h.si h.wk h.ik.symm
  have a := h.toExact.selfThin h.si n h.ik
  have b := h.redAt ri rj h.ij
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    a,b.off h.jk,smul_zero,smul_zero,add_zero]

theorem rightOff (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) (p : V) : d.C (d.U k) p k = 0 :=
  imageOff (h.toExact.nilOff h.si h.start ri h.ik.symm) (h.redAt ri rj h.jk.symm)
    h.ij h.ik h.jk p

theorem shiftedRow (h : d.Twin i j k) {l : K} (no : ∀ p, d.C (d.U l) p k = 0)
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

theorem sameU (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) (miss : ¬ Along (d.E none) (d.E i)) :
    d.U i = d.U none := by
  by_contra e
  let L : V →ₗ[ℚ] ℚ := (LinearMap.proj k).comp ((d.C (d.B none (d.b k))).comp (d.A k))
  have a : L (d.E none) = 0 :=
    congrFun ((h.one k).no none (by simp)) k
  have b : L (d.E i) = 0 :=
    (h.shiftedRow (h.leftOff ri rj) e _).symm.trans (congrFun ((h.one k).no i (diff h.ik)) k)
  have m := ((h.one k).yes i).on
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,h.leftOff ri rj,smul_zero,add_zero,h.shiftedRow (h.leftOff ri rj) e] at m
  exact m (vanish h.start miss a b _)

theorem sameK (h : d.Twin i j k) (ri : d.A i (d.E none) = 0)
    (rj : d.A j (d.E none) ≠ 0) (line : Along (d.E none) (d.E k)) :
    d.U k = d.U none := by
  by_contra e
  have yes := (h.one k).own.on
  rw [h.shiftedRow (h.rightOff ri rj) e] at yes
  exact yes (congrFun ((line.map (d.A k)).kill ((h.one k).no none (by simp))) k)

theorem oneVoid (h : d.Twin i j k) (ri : d.A i (d.E none) = 0) : False := by
  by_cases rj : d.A j (d.E none) = 0
  · by_cases i0 : i = 0
    · exact h.flip.doubleVoid rj ri (fun e => h.ij (i0.trans e.symm))
    exact h.doubleVoid ri rj i0
  have off : ¬Along (d.E none) (d.E i) := fun e => h.twiceLive i (e.kill ri)
  have eq := (h.sameU ri rj off).trans (h.sameK ri rj (h.onLine ri rj)).symm
  apply h.nilBlock ri
  rw [eq]
  have r := h.toExact.blankReady h.start
  exact vanish (h.alive i) h.ne (h.toExact.still r h.cold h.si h.ik.symm h.wk)
    (h.toExact.still r h.flip.cold h.sj h.jk.symm h.wk)

theorem impossible (h : d.Twin i j k) : False := by
  by_cases ri : d.A i (d.E none) = 0
  · exact h.oneVoid ri
  by_cases rj : d.A j (d.E none) = 0
  · exact h.flip.oneVoid rj
  by_cases j0 : j = 0
  · exact h.flip.bothHit rj ri (fun e => h.ij (e.trans j0.symm))
  exact h.bothHit ri rj j0

end Twin

theorem Exact.cornerOff (h : d.Exact) (ji : j ≠ i)
    (wi : d.Wide i) (wj : d.Wide j) (e : d.v j (d.b i) = 0) :
    d.v i (d.B j (d.b i)) ≠ 0 ∧ ∀ k, i ≠ k → ∀ p, d.C (d.U i) p k = 0 := by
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
  intro k ik p
  have l := point (nonzero inj (h.alive i)) a own ik p
  have r := point (nonzero inj yp) m yes ik p
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,l,zero_add] at r
  exact Classical.byContradiction fun t => smul_ne_zero nz t r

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

theorem witnessAt (h : d.Fork i j k) (s : K) (ready : d.Ready s)
    (sk : s ≠ k) (a : d.Acts s j) (ak : d.Acts s k) :
    ∃ p, d.C (d.U s) p k ≠ 0 ∧ d.C (d.U s) p i = 0 := by
  have kill := h.toExact.signalOff ready ak h.ik h.wi (diff sk)
  have n := nonzero h.wk (nonzeroPair h.toExact s i)
  have inj : ¬Injective (d.D s (d.U i)) := by
    intro keep
    exact nonzero keep n kill
  have nz := (h.toExact.signal ready a h.ij h.wi).2
  have dep := thin inj nz (d.A k (d.H i (d.Y s)))
  have scaled {a b : d.Zq s} {r t : ℚ} (nr : r ≠ 0) (na : a ≠ 0) (e : Along a b) :
      Along (r • a) (t • b) :=
    ((show Along a (r • a) from ⟨r,rfl⟩).symm (smul_ne_zero nr na)).trans
      (e.trans ⟨t,rfl⟩)
  have hj := (h.head j i).yes s
  have hk := (h.head k i).yes s
  let v := d.C (d.G s (d.G i (d.b j))) (d.A j (d.H i (d.Y s)))
  let w := d.C (d.G s (d.G i (d.b k))) (d.A k (d.H i (d.Y s)))
  let π := (LinearMap.range (d.C (d.U s))).mkQ
  have rel : Along (π v) (π w) := by
    change Along (d.view s (d.G s (d.G i (d.b j))) (d.A j (d.H i (d.Y s))))
      (d.view s (d.G s (d.G i (d.b k))) (d.A k (d.H i (d.Y s))))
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

theorem cross (h : d.Fork i j k) : d.v k (d.b i) ≠ 0 := by
  intro e
  have a := (h.toExact.atCorner h.ik.symm h.wi h.wk e).2
  obtain ⟨p,n,_⟩ := h.witnessAt i h.ready h.ik (a j h.ij) (a k h.ik)
  exact n ((h.toExact.cornerOff h.ik.symm h.wi h.wk e).2 k h.ik p)

theorem low (h : d.Fork i j k) (ready : d.Ready s) (off : ¬d.Acts s j) :
    d.D s (d.U k) (d.E j) = 0 := h.toExact.still ready off h.sj h.jk.symm h.wk

theorem fromThird (h : d.Fork i j k) (a : d.Acts j j) : d.Acts j i :=
  h.toExact.doubly (h.toExact.thinReady h.sj) a h.wk h.jk.symm h.wi h.cross

theorem witness (h : d.Fork i j k) (a : d.Acts j j) :
    ∃ p, d.C (d.U j) p k ≠ 0 ∧ d.C (d.U j) p i = 0 :=
  h.witnessAt j (h.toExact.thinReady h.sj) h.jk a (h.flip.fromThird a)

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
  exact h.toExact.outside h.sj (every (d.a j))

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

theorem firstLive (h : d.Fork i j k) : d.v none (d.b j) ≠ 0 := by
  by_cases i0 : i = 0
  · have k0 : k ≠ 0 := fun t => h.ik (i0.trans t.symm)
    rw [← h.shared k k0]
    exact h.toExact.firstHidden h.sj h.wk h.jk.symm
  rw [← h.shared i i0]
  exact h.toExact.firstHidden h.sj h.wi h.ij

theorem redThin (h : d.Fork i j k) (a : d.Acts j j) : j = 0 := by
  by_contra n
  have v : d.v j (d.b j) ≠ 0 := by rw [h.shared j n];exact h.firstLive
  exact nonzero (h.injective a) (h.twiceLive j)
    (conserve (thin h.sj (h.twiceLive j) _) (h.one j).own ((h.one j).yes j) a v)

theorem blankZero (h : d.Fork i j k) (a : d.Acts j j) : d.E none = 0 := by
  by_contra n
  have t := h.toExact.seed h.sj (by rw [h.redThin a,h.branch]) n
  have e : d.U j = d.U none := by rw [h.redThin a,h.red]
  exact a ⟨_,by rw [e];exact t⟩

theorem redDead (h : d.Fork i j k) (redJ : j = 0) (dead : d.E none = 0)
    (l : K) (lj : l ≠ j) : ¬d.Acts l j := by
  intro act
  have miss := h.toExact.fails h.sj (diff lj) act
  have f := h.toExact.failsFlag h.sj (diff lj) act j
  have b := h.toExact.failsBlank h.sj lj act
  have same : d.a j = d.a none := by rw [redJ,h.branch]
  have line : Along (d.a none) (d.H j (d.E l)) :=
    ⟨d.r j (d.E l),by rw [h.step,miss,zero_add,same]⟩
  have u := (line.symm (nonzeroPair h.toExact l j)).kill f
  have q : d.A j (d.H none d.x) = 0 := by
    rw [h.step,show d.A none d.x = 0 from dead,zero_add,map_smul,u,smul_zero]
  have rel := kernel (show d.A j d.x ≠ 0 from h.alive j)
    (nonzeroPair h.toExact l none) b q
  exact h.alive j ((rel.pull (h.flagWide none)).kill miss)

theorem noThird (h : d.Fork i j k) : ¬d.Acts j j := by
  intro act
  have gone := h.redDead (h.redThin act) (h.blankZero act)
  have hiddenJ := gone k h.jk.symm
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
      exact Classical.byContradiction fun m => hiddenJ ((d.response k test).mp m)
    exact ((thin h.sj (h.alive j) (d.H none (d.Y k))).symm (live test.nz)).kill t
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a,zero_add] at byes
  have t : d.D k (d.U none) (d.E j) = 0 :=
    Classical.byContradiction fun m => smul_ne_zero v m byes
  have cut {l : K} (lj : l ≠ j) : d.U l ≠ d.U none := by
    intro e
    apply gone l lj
    change Active (d.C (d.U l)) j
    rw [e,← r]
    exact act
  have ci := h.toExact.chan i (cut h.ij) (h.flip.low h.flip.ready hiddenJ) t
  have ck := h.toExact.chan k (cut h.jk.symm) (h.low h.flip.ready hiddenJ) t
  have rep : d.D k (d.B j (d.b j)) (d.E j) = 0 :=
    ((thin h.sj (h.alive j) (d.E j)).symm (h.twiceLive j)).kill
      ((h.twice j).zero h.flip.ready hiddenJ d.x)
  have cj := h.toExact.chanBack j q rep a
  have one : d.D k (d.b i) (d.E j) = 0 := by
    rw [b,h.toExact.unchanged i k _ _ ci,← h.toExact.unchanged j k _ _ cj]
    exact (h.one j).zero h.flip.ready hiddenJ d.x
  have nz : d.v i (d.b i) ≠ 0 := by
    rw [h.shared i i0,← h.shared k k0]
    exact h.cross
  have lit := h.toExact.support h.flip.ready h.wi nz
  exact h.flip.apart (h.blankZero act)
    (h.collinear h.flip.ready lit (diff h.ik.symm) one ci ck).1

end Fork

structure Solo (d : Reader) (s : I) (i j k : K) : Prop where
  ready : d.Ready s
  yes : d.Acts s i
  no : ¬d.Acts s k
  dark : ¬d.Acts s j

namespace Fork
variable {d : Reader}

theorem anotherAt (h : d.Fork i j k) (ready : d.Ready s) (oj : ¬d.Acts s j) (off : ¬d.Acts s k) :
    d.Solo s i j k := by
  refine ⟨ready,?_,off,oj⟩
  obtain ⟨l,a⟩ := someActive (d.C (d.U s))
  have all : ∀ i j k l : K, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
  rcases all i j k l h.ij h.ik h.jk with e|e|e
  · exact e ▸ a
  · exact False.elim (oj (e ▸ a))
  · exact False.elim (off (e ▸ a))

theorem alignedAt (h : d.Fork i j k) (ready : d.Ready s) (oj : ¬d.Acts s j)
    (ai : d.Acts s i) (ne : s ≠ some i) :
    Along (d.E j) (d.A i (d.H k (d.E s))) :=
  kernel (h.toExact.signal ready ai h.ik.symm h.wk).2 (h.alive j)
    (h.low ready (oj))
    (h.toExact.signalOff ready ai h.ik.symm h.wk ne)

theorem ownAt (h : d.Fork i j k) (oj : ¬d.Acts i j) (ai : d.Acts i i) :
    ¬Along (d.E j) (d.A i (d.H k (d.E i))) :=
  fun dep => h.toExact.signalOwn h.ready ai h.ik.symm h.wk
    (dep.kill (h.low h.ready oj))

theorem inactiveSelf (h : d.Fork i j k) (p : d.Solo s i j k) :
    d.v k (d.b k) = 0 := by
  by_contra n
  exact p.no (h.toExact.support p.ready h.wk n)

theorem split (h : d.Fork i j k) (p : d.Solo s i j k) :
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

theorem displaced (h : d.Fork i j k) (p : d.Solo s i j k) (ne : s ≠ some i) :
    Along (d.E j) (d.E s) ∧ Along (d.E j) (d.A i (d.E j)) ∧
      Along (d.E j) (d.H k (d.E j)) := by
  obtain ⟨ci,ck⟩ := h.omitted p
  have one : d.D s (d.b i) (d.E j) = 0 := by
    rw [b,h.toExact.unchanged i s _ _ ci,← h.toExact.unchanged k s _ _ ck]
    obtain ⟨v,hv⟩ := cover h.wk (d.E j)
    rw [← hv]
    exact (h.one k).zero p.ready p.no v
  obtain ⟨r,t⟩ := h.collinear p.ready p.yes ne one ci ck
  have u := ((t.symm (nonzero h.wi (h.alive j))).trans (h.alignedAt p.ready p.dark p.yes ne)).pull h.wi
  exact ⟨r,t,u.trans ((r.symm p.ready.nonzero).map _)⟩

theorem soloOwn (h : d.Fork i j k) (p : d.Solo i i j k)
    (nv : i ≠ 0 → d.v i (d.b i) = 0) (line : Along (d.E j) (d.E none)) :
    Along (d.E j) (d.A i (d.E j)) := by
  have t := (d.response i ((h.mid i none i).2.2 rfl)).mpr p.yes
  change d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at t
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at t
  have hit : d.D i (d.B none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 := by
    by_cases i0 : i = 0
    · have off := h.toExact.shut p.ready p.no h.wk h.wi h.flip.cross
      have u : d.U i = d.U none := by rw [i0,h.red]
      rwa [← u,off,smul_zero,add_zero] at t
    have n := nv i0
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
  have off := (h.toExact.offAxis h.sj (diff h.jk.symm)
    ((tk.symm (h.alive k)).move (h.twiceLive j))).off h.jk
  have zero := (h.toExact.offAxis h.sj (s := none) (by simp)
    ((tp.symm n).move (h.twiceLive j))).off h.jk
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
    have hid : ¬d.Acts k j := fun t => t ⟨_,h.toExact.offAxis h.sj (diff h.jk.symm)
      ((tk.symm (h.alive k)).move (h.twiceLive j))⟩
    have oj : ¬d.Acts none j := by
      change ¬Active (d.C (d.U none)) j
      rw [← r]
      exact hid
    have aligned := h.flip.alignedAt (h.toExact.blankReady n) oj act (by simp)
    exact h.flip.ownAt hid lit (aligned.trans ((((tp.symm n).trans tk).map (d.H i)).map (d.A k)))
  have got : ∃ p, Pure (d.C (d.U k) p) k := Classical.byContradiction fun no => off no
  obtain ⟨_,hp⟩ := got
  exact distinctImage (h.toExact.offAxis h.sj (diff h.jk.symm)
    ((tk.symm (h.alive k)).move (h.twiceLive j))) hp h.jk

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

end Fork

structure Hidden (d : Reader) (i j k : K) : Prop extends d.Fork i j k where
  dark : ∀ {s}, d.Ready s → ¬d.Acts s j

namespace Hidden
variable {d : Reader}

theorem flip (h : d.Hidden i j k) : d.Hidden k j i :=
  ⟨h.toFork.flip,h.dark⟩

theorem another (h : d.Hidden i j k) (ready : d.Ready s) (off : ¬d.Acts s k) :
    d.Solo s i j k := h.toFork.anotherAt ready (h.dark ready) off

theorem aligned (h : d.Hidden i j k) (ready : d.Ready s)
    (ai : d.Acts s i) (ne : s ≠ some i) :
    Along (d.E j) (d.A i (d.H k (d.E s))) :=
  h.toFork.alignedAt ready (h.dark ready) ai ne

theorem own (h : d.Hidden i j k) (ai : d.Acts i i) :
    ¬Along (d.E j) (d.A i (d.H k (d.E i))) :=
  h.toFork.ownAt (h.dark h.ready) ai

theorem apartCase (h : d.Hidden i j k) (p : d.Solo s i j k) (ne : s ≠ some i) : False := by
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
      (fun _ => h.inactiveSelf p) tp))
  have r := (h.redWide tk tp flag).1
  rcases (h.split p).1 with e|e
  · have u : d.U i = d.U none := by rw [e,h.red]
    exact (h.split p).2 (u.trans r.symm)
  exact h.double tk tp fix flag e

theorem must (h : d.Hidden i j k) (ready : d.Ready s) (ne : s ≠ some k) :
    d.Acts s i := Classical.byContradiction fun off =>
  h.flip.apartCase (h.flip.another ready off) ne

theorem solo (h : d.Hidden i j k) : d.Solo i i j k := by
  have act := h.must h.ready (diff h.ik)
  refine ⟨h.ready,act,?_,h.dark h.ready⟩
  intro lit
  have r := h.toExact.thinReady h.sj
  have e := h.flip.aligned r (h.flip.must r (diff h.ij.symm)) (diff h.jk)
  have f := h.flip.aligned h.ready lit (diff h.ik)
  have same := (((e.symm (nonzero h.wk (nonzeroPair h.toExact j i))).trans f).pull
    h.wk).pull (h.flagWide i)
  have a := h.aligned r (h.must r (diff h.jk)) (diff h.ij.symm)
  exact h.own act (a.trans ((same.map (d.H k)).map (d.A i)))

theorem goneBlank (h : d.Hidden i j k) : d.E none = 0 := by
  by_contra n
  have r := h.toExact.blankReady n
  rcases (h.split h.solo).1 with e|e
  · have u : d.U i = d.U none := by rw [e,h.red]
    exact h.solo.no (by change Active (d.C (d.U i)) k;rw [u];exact h.flip.must r (by simp))
  have u : d.U k = d.U none := by rw [e,h.red]
  exact h.flip.solo.no (by change Active (d.C (d.U k)) i;rw [u];exact h.must r (by simp))

theorem impossible (h : d.Hidden i j k) : False := by
  have t : Along (d.E j) (d.E none) := ⟨0,by rw [h.goneBlank,zero_smul]⟩
  have fix := h.soloOwn h.solo (fun _ => h.flip.inactiveSelf h.flip.solo) t
  have fix' := h.flip.soloOwn h.flip.solo (fun _ => h.inactiveSelf h.solo) t
  have ready := h.toExact.thinReady h.sj
  have e := h.aligned ready (h.must ready (diff h.jk)) (diff h.ij.symm)
  exact h.commonFlag fix fix' (((fix.symm (nonzero h.wi (h.alive j))).trans e).pull h.wi)

end Hidden

namespace Fork
variable {d : Reader}

theorem visible (h : d.Fork i j k) : d.Acts i j ∨ d.Acts k j := by
  by_contra fail
  have off (s : K) : ¬d.Acts s j := by
    have all : ∀ i j k l : K, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
    rcases all i j k s h.ij h.ik h.jk with e|e|e
    · subst s;exact fun a => fail (Or.inl a)
    · subst s;exact h.noThird
    subst s
    exact fun a => fail (Or.inr a)
  apply Hidden.impossible (d := d) (i := i) (j := j) (k := k)
  refine ⟨h,?_⟩
  intro s _
  cases s with
  | none =>
    change ¬Active (d.C (d.U none)) j
    rw [← h.red]
    exact off 0
  | some l => exact off l

theorem lit (h : d.Fork i j k) (ready : d.Ready s) (act : d.Acts s j) : d.Acts s i :=
  h.toExact.doubly ready act h.wk h.jk.symm h.wi h.cross

theorem base (h : d.Fork i j k) (line : Along (d.E j) (d.E none)) (z : V) :
    Along (d.E j) (d.A none z) := by
  obtain ⟨p,n,u⟩ := h.blankDir line
  exact u.trans (thin h.small n z)

theorem atEnd (h : d.Fork i j k) (line : Along (d.E j) (d.E none)) :
    d.D j (d.b none) (d.E j) = 0 := by
  have r := h.toExact.thinReady h.sj
  let f := (d.D j (d.b none)).comp (d.A none)
  have a : f (d.E j) = 0 := d.silence j (h.endBlank j).1
  have b : d.D j (d.b none) (d.A none (d.Y j)) = 0 := by
    rw [← d.erase]
    exact d.silence j (h.endBlank j).2
  obtain ⟨z,n,t⟩ := h.blankDir line
  exact (t.symm n).kill (vanish (f := f) r.nonzero r.free a b z)

theorem atEdge (h : d.Fork i j k) (line : Along (d.E j) (d.E none)) (l : K) :
    d.D j (d.B none (d.b l)) (d.A l (d.E j)) = 0 := by
  obtain ⟨z,n,t⟩ := h.blankDir line
  exact ((t.symm n).map (d.A l)).kill (h.toExact.edgeZero (h.toExact.thinReady h.sj) l z)

theorem atShift (h : d.Fork i j k) (line : Along (d.E j) (d.E none)) :
    d.D j (d.U none) (d.E j) = 0 := by
  have a : d.D j (d.B none (d.b j)) (d.E j) = 0 :=
    ((thin h.sj (h.alive j) (d.E j)).symm (h.twiceLive j)).kill (h.atEdge line j)
  have byes : d.D j (d.G none (d.b j)) (d.E j) = 0 := by
    have test := (h.mid j none j).1
    have t : d.D j (d.G none (d.b j)) (d.A j (d.H none (d.Y j))) = 0 := by
      rw [← d.erase]
      exact Classical.byContradiction fun m => h.noThird ((d.response j test).mp m)
    exact ((thin h.sj (h.alive j) (d.H none (d.Y j))).symm (live test.nz)).kill t
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a,zero_add] at byes
  exact Classical.byContradiction fun m => smul_ne_zero h.firstLive m byes

theorem atChange (h : d.Fork i j k) (line : Along (d.E j) (d.E none))
    (off : d.U i ≠ d.U none) : d.D j (d.c i) (d.E j) = 0 :=
  h.toExact.chan i off (h.flip.low (h.toExact.thinReady h.sj) h.noThird) (h.atShift line)

theorem atSingle (h : d.Fork i j k) (line : Along (d.E j) (d.E none))
    (ci : d.D j (d.c i) (d.E j) = 0) : d.D j (d.b i) (d.E j) = 0 := by
  rw [b,h.toExact.unchanged i j _ _ ci]
  exact h.atEnd line

theorem hold (h : d.Fork i j k) (ai : d.Acts j i)
    (miss : d.D j (d.b i) (d.E j) = 0) : Along (d.E j) (d.A i (d.E j)) :=
  kernel ((h.one i).on ai) (h.alive j) miss ((h.one i).off (diff h.ij.symm))

theorem pin (h : d.Fork i j k) (ai : d.Acts j i)
    (rel : Along (d.E j) (d.A i (d.E j))) : Along (d.E j) (d.H k (d.E j)) :=
  ((rel.symm (nonzero h.wi (h.alive j))).trans
    (h.alignedAt (h.toExact.thinReady h.sj) h.noThird ai (diff h.ij.symm))).pull h.wi

theorem soloRow (h : d.Fork i j k) (p : d.Solo j i j k) (j0 : j ≠ 0) :
    d.r none (d.E j) = 0 := by
  have n : d.v j (d.b j) ≠ 0 := by rw [h.shared j j0];exact h.firstLive
  have shift := h.toExact.narrowShift h.sj p.ready p.dark n
  have one : d.D j (d.b j) (d.E j) = 0 := (h.one j).zero p.ready p.dark d.x
  have a : d.D j (d.G j d.y) (d.E j) = 0 := by
    rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,shift,smul_zero,add_zero]
    exact one
  have b : d.D j (d.G j d.y) (d.H j (d.E j)) = 0 :=
    Classical.byContradiction fun t => p.dark ((d.response j (h.first j j)).mp t)
  have c : d.D j (d.G j d.y) (d.H j (d.Y j)) ≠ 0 := by
    rw [← d.erase]
    intro t
    obtain ⟨z,e⟩ := (Submodule.Quotient.mk_eq_zero _).mp t
    obtain ⟨_,u⟩ := (Classical.byContradiction fun w => p.dark w :
      ∃ v, Pure (d.C (d.U j) v) j)
    obtain ⟨_,v⟩ := (Classical.byContradiction fun w => p.no w :
      ∃ z, Pure (d.C (d.U j) z) k)
    apply h.bothFlags j j i
    rw [← e]
    exact imageOff u v h.jk h.ij.symm h.ik.symm z
  exact h.toExact.fixedRow h.sj j0 (kernel c (h.alive j) a b)

theorem marked (h : d.Fork i j k) (ai : d.Acts j i) :
    d.D j (d.G none (d.b i)) (d.A i (d.H none (d.Y j))) ≠ 0 := by
  rw [← d.erase]
  exact (d.response j (h.mid i none j).1).mpr ai

theorem markedOff (h : d.Fork i j k) :
    d.D j (d.G none (d.b i)) (d.A i (d.H none (d.E j))) = 0 :=
  d.silence j ((h.mid i none j).2.1 h.ij.symm)

theorem noSolo (h : d.Fork i j k) (p : d.Solo j i j k) (j0 : j ≠ 0)
    (line : Along (d.E j) (d.E none)) : False := by
  have row := h.soloRow p j0
  obtain ⟨_,fix,flag⟩ := h.displaced p (diff h.ij.symm)
  apply h.commonFlag fix _ flag
  by_cases k0 : k = 0
  · have eq : d.U k = d.U none := by rw [k0,h.red]
    have i0 : i ≠ 0 := fun u => h.ik (u.trans k0.symm)
    have v : d.v none (d.b k) ≠ 0 := by rw [← h.shared i i0];exact h.flip.cross
    have q : d.H none (d.E j) = d.A none (d.E j) := by
      rw [h.step,row,zero_smul,add_zero]
    have pe : d.A none (d.E j) ≠ 0 := by rw [← q];exact nonzeroPair h.toExact j none
    have a := h.flip.markedOff
    rw [q,d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      h.toExact.edgeZero p.ready k (d.E j),zero_add] at a
    have z : d.D j (d.U none) (d.A k (d.A none (d.E j))) = 0 :=
      Classical.byContradiction fun t => smul_ne_zero v t a
    have test := (h.toExact.signal p.ready p.yes h.ik.symm h.wk).2
    rw [eq] at test
    exact kernel test (h.alive j) (h.atShift line)
      ((((h.base line _).symm pe).map (d.A k)).kill z)
  rwa [h.step,h.leaf k k0,row,zero_smul,add_zero] at flag

theorem atThin (h : d.Fork i j k) (line : Along (d.E j) (d.E none)) :
    d.Acts j i := by
  by_contra n
  have p := h.flip.anotherAt (h.toExact.thinReady h.sj) h.noThird n
  by_cases j0 : j = 0
  · rcases (h.flip.split p).1 with e|e
    · exact h.jk (j0.trans e.symm)
    exact h.ij (e.trans j0.symm)
  exact h.flip.noSolo p j0 line

theorem lock (h : d.Fork i j k) (act : d.Acts i j) :
    d.A j (d.E i) = 0 := h.toExact.fails h.sj (diff h.ij) act

theorem fixed (h : d.Fork i j k) (act : d.Acts i j) (l : I) :
    Along (d.E i) (d.H l (d.E i)) := by
  apply kernel (show d.A j d.x ≠ 0 from h.alive j) (h.alive i) (h.lock act)
  cases l with
  | none => exact h.toExact.failsBlank h.sj h.ij act
  | some l => exact h.toExact.failsFlag h.sj (diff h.ij) act l

theorem consistent (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j) :
    Along (d.E i) (d.E k) :=
  kernel (show d.A j d.x ≠ 0 from h.alive j) (h.alive i) (h.lock a) (h.flip.lock b)

theorem cycle (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j) :
    d.D i (d.B k (d.b k)) (d.A k (d.E i)) ≠ 0 := by
  intro t
  have act := h.flip.lit h.ready a
  have u := kernel ((h.twice k).on act) (nonzero h.wk (h.alive i)) t
    ((h.twice k).off (diff h.ik))
  have stay : Along (d.E i) (d.A k (d.E i)) := u.pull h.wk
  have lock : Along (d.E i) d.x :=
    ((stay.symm (nonzero h.wk (h.alive i))).trans (h.consistent a b)).pull h.wk
  exact h.alive j (lock.kill (h.lock a))

theorem filter (h : d.Fork i j k) (act : d.Acts i j) :
    d.D i (d.U i) (d.A k (d.E i)) = 0 :=
  (((h.fixed act i).symm (nonzeroPair h.toExact i i)).map (d.A k)).kill
    (h.toExact.signalOff h.ready (h.flip.lit h.ready act) h.ik h.wi (diff h.ik))

theorem raw (h : d.Fork i j k) (act : d.Acts i j) :
    d.C (d.B i (d.b k)) (d.A k (d.Y i)) ≠ 0 := by
  intro zero
  exact (h.one k).on (h.flip.lit h.ready act) (d.silence i zero)

theorem unrelated (h : d.Fork i j k) (_a : d.Acts i j) (b : d.Acts k j)
    (sep : ¬ Along (d.A k (d.E i)) (d.A i (d.E k))) :
    ¬ Along (d.C (d.B i (d.b k))) (d.C (d.B k (d.b i))) := by
  intro same
  have vanish : d.C (d.B k (d.b i)) (d.A k (d.E i)) = 0 := by
    obtain ⟨r,z⟩ := same
    rw [z,LinearMap.smul_apply,(h.one k).no i (diff h.ik),smul_zero]
  exact sep (kernel (h.flip.raw b) (nonzero h.wk (h.alive i)) vanish
    ((h.one i).no k (diff h.ik.symm)))

theorem coldMap (h : d.Fork i j k) (ready : d.Ready s) :
    d.D s (d.B i (d.b k)) = 0 := LinearMap.ext (h.mixedPair ready)

theorem spill (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j)
    (sep : ¬ Along (d.A k (d.E i)) (d.A i (d.E k))) :
    d.D j (d.b k) (d.E j) = 0 := by
  have large : d.C (d.B i (d.b k)) ≠ 0 := fun t => h.raw a (by rw [t];rfl)
  have old := (h.one k).on (h.flip.lit h.ready a)
  have miss := (h.one k).off (diff h.ik)
  have hit := h.cycle a b
  have nz : d.D i (d.b k) ≠ 0 := fun t => old (by rw [t];rfl)
  have different : ¬ Along (d.D i (d.b k)) (d.D i (d.B k (d.b k))) := by
    rintro ⟨r,e⟩
    exact hit (by rw [e,LinearMap.smul_apply,miss,smul_zero])
  obtain ⟨r,t,l,m,e⟩ := spanFour large (h.unrelated a b sep) (h.coldMap h.ready)
    (h.flip.coldMap h.ready) nz different (d.U i)
  have eq := congrArg (d.D i) e
  rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    h.coldMap h.ready,h.flip.coldMap h.ready,smul_zero,smul_zero,add_zero,zero_add] at eq
  have off := h.filter a
  rw [eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    miss,smul_zero,zero_add] at off
  have zm : m = 0 := Classical.byContradiction fun n => smul_ne_zero n hit off
  have nl : l ≠ 0 := by
    intro zl
    exact (h.toExact.signal h.ready a h.ij h.wi).2 (by rw [eq,zl,zm,zero_smul,zero_smul,add_zero];rfl)
  have ready := h.toExact.thinReady h.sj
  have off' := h.flip.low ready h.noThird
  rw [e,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    h.coldMap ready,h.flip.coldMap ready,smul_zero,smul_zero,add_zero,zero_add,
    zm,zero_smul,add_zero,LinearMap.smul_apply] at off'
  exact Classical.byContradiction fun n => smul_ne_zero nl n off'

theorem equalLine (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j)
    (line : Along (d.E j) (d.E none)) : Along (d.A k (d.E i)) (d.A i (d.E k)) := by
  by_contra sep
  have sep' : ¬ Along (d.A i (d.E k)) (d.A k (d.E i)) :=
    fun t => sep (t.symm (nonzero h.wk (h.alive i)))
  have ai := h.atThin line
  have fix := h.hold ai (h.flip.spill b a sep')
  exact h.commonFlag fix (h.flip.hold (h.flip.atThin line) (h.spill a b sep)) (h.pin ai fix)

theorem quiet (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j)
    (line : Along (d.E j) (d.E none)) :
    d.D i (d.U i) (d.A i (d.E i)) = 0 := by
  have rel := ((h.equalLine a b line).trans ((h.flip.consistent b a).map (d.A i)))
  exact rel.kill (h.filter a)

theorem shifted (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j)
    (line : Along (d.E j) (d.E none)) : d.U k ≠ d.U i := by
  intro u
  have own := h.toExact.signalOwn h.ready (h.lit h.ready a) h.ik.symm h.wk
  rw [u] at own
  exact own (((h.fixed a k).map (d.A i)).kill (h.quiet a b line))

theorem finalChange (h : d.Fork i j k) (line : Along (d.E j) (d.E none))
    (uk : d.U k ≠ d.U none) :
    d.q k (d.b i) = 0 := by
  have r := h.toExact.thinReady h.sj
  have ai := h.atThin line
  have ak := h.flip.atThin line
  have ck := h.flip.atChange line uk
  have fk := h.flip.hold ak (h.flip.atSingle line ck)
  have miss : ¬ Along (d.E j) (d.A i (d.E j)) :=
    fun fi => h.commonFlag fi fk (h.pin ai fi)
  have ci : d.D j (d.c i) (d.E j) ≠ 0 :=
    fun z => miss (h.hold ai (h.atSingle line z))
  have edge : d.D j (d.B none (d.b k)) (d.E j) = 0 :=
    (fk.symm (nonzero h.wk (h.alive j))).kill (h.atEdge line k)
  have qi : d.q i (d.b k) = 0 :=
    Classical.byContradiction fun n => ci (h.toExact.chanBack i n (h.mixedPair r _) edge)
  have flat := h.coldMap r
  rw [h.change i,qi,zero_smul,add_zero] at flat
  have two := (h.twice k).on ak
  rw [h.change k,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,flat,
    LinearMap.zero_apply,zero_add] at two
  have hit : d.D j (d.c k) (d.A k (d.A k (d.Y j))) ≠ 0 :=
    fun z => two (by rw [LinearMap.comp_apply,z,smul_zero])
  by_contra n
  exact miss (kernel hit (h.alive j) ck (h.toExact.chanBack k n (h.flip.mixedPair r _)
    (h.atEdge line i)))

theorem narrowBoth (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j)
    (line : Along (d.E j) (d.E none)) (ui : d.U i = d.U none) : False := by
  have uk : d.U k ≠ d.U none := fun t => h.shifted a b line (t.trans ui.symm)
  have flat := h.flip.coldMap h.ready
  rw [h.change k,h.finalChange line uk,zero_smul,add_zero] at flat
  have own := (d.response i ((h.mid i none i).2.2 rfl)).mpr (h.lit h.ready a)
  change d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at own
  have quiet := ((h.fixed a none).map (d.A i)).kill (h.quiet a b line)
  exact own (by rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    flat,LinearMap.zero_apply,← ui,quiet,smul_zero,zero_add])

theorem notBoth (h : d.Fork i j k) (a : d.Acts i j) (b : d.Acts k j)
    (line : Along (d.E j) (d.E none)) : False := by
  by_cases ui : d.U i = d.U none
  · exact h.narrowBoth a b line ui
  by_cases uk : d.U k = d.U none
  · exact h.flip.narrowBoth b a line uk
  have ai := h.atThin line
  have fi := h.hold ai (h.atSingle line (h.atChange line ui))
  have fk := h.flip.hold (h.flip.atThin line) (h.flip.atSingle line (h.flip.atChange line uk))
  exact h.commonFlag fi fk (h.pin ai fi)

theorem agree (h : d.Fork i j k) {s t : I} (rs : d.Ready s)
    (rt : d.Ready t) (os : ¬d.Acts s j) (ot : ¬d.Acts t j)
    (as' : d.Acts s i) (at' : d.Acts t i) (ns : s ≠ some i) (nt : t ≠ some i) :
    Along (d.E s) (d.E t) := by
  have fst := h.alignedAt rs os as' ns
  have snd := h.alignedAt rt ot at' nt
  have n := nonzero h.wi (nonzero (h.flagWide k) rs.nonzero)
  exact (((fst.symm n).trans snd).pull h.wi).pull (h.flagWide k)

theorem only (h : d.Fork i j k) (os : ¬d.Acts i j)
    (ai : d.Acts j k) (ak : d.Acts i k) : Along (d.E j) (d.E i) :=
  h.flip.agree (h.toExact.thinReady h.sj) h.ready h.noThird os ai ak
    (diff h.jk) (diff h.ik)

theorem conflict (h : d.Fork i j k) {s : I} (r : d.Ready s)
    (oj : ¬d.Acts i j) (os : ¬d.Acts s j)
    (nsi : s ≠ some i) (nsk : s ≠ some k)
    (xi : d.Acts s i) (xk : d.Acts s k)
    (ai : d.Acts i i) (ak : d.Acts i k) : False := by
  have same := h.flip.agree r h.ready os oj xk ak nsk (diff h.ik)
  have old := h.alignedAt r os xi nsi
  exact h.ownAt oj ai (old.trans ((same.map (d.H k)).map (d.A i)))

theorem redAll (h : d.Fork i j k) (j0 : j = 0) (r : d.Ready s) :
    d.Acts s i := by
  apply h.toExact.support r h.wi
  have i0 : i ≠ 0 := fun t => h.ij (t.trans j0.symm)
  have k0 : k ≠ 0 := fun t => h.jk (j0.trans t.symm)
  rw [h.shared i i0,← h.shared k k0]
  exact h.cross

theorem redSight (h : d.Fork i j k) (j0 : j = 0) : d.Acts i j := by
  by_contra off
  have r := h.toExact.thinReady h.sj
  exact h.conflict r off h.noThird (diff h.ij.symm) (diff h.jk)
    (h.redAll j0 r) (h.flip.redAll j0 r) (h.redAll j0 h.ready) (h.flip.redAll j0 h.ready)

theorem redBlock (h : d.Fork i j k) (j0 : j = 0) : False := by
  apply h.notBoth (h.redSight j0) (h.flip.redSight j0)
  by_cases dead : d.E none = 0
  · exact ⟨0,by rw [dead,zero_smul]⟩
  have r := h.toExact.thinReady h.sj
  have u := h.toExact.blankReady dead
  have off : ¬d.Acts none j := by
    have eq : d.U j = d.U none := by rw [j0,h.red]
    change ¬Active (d.C (d.U none)) j
    rw [← eq]
    exact h.noThird
  exact h.agree r u h.noThird off (h.redAll j0 r) (h.redAll j0 u)
    (diff h.ij.symm) (by simp)

theorem liveBlank (h : d.Fork i j k) (n : d.E none ≠ 0) (i0 : i = 0) :
    ¬d.Acts i j := by
  intro act
  apply act
  refine ⟨d.E j,?_⟩
  by_cases t : d.A j (d.E none) = 0
  · exact h.toExact.nilOff h.sj n t h.ij
  have eq : d.U i = d.U none := by rw [i0,h.red]
  rw [eq]
  exact h.toExact.offAxis h.sj (by simp) t

theorem flagLine (h : d.Fork i j k) (line : Along (d.E j) (d.E none))
    (n : d.E none ≠ 0) (fix : Along (d.E j) (d.H none (d.E j))) :
    d.r none (d.E j) = 0 := by
  by_contra u
  obtain ⟨m,e⟩ := fix
  obtain ⟨t,a⟩ := h.base line (d.E j)
  have f : d.r none (d.E j) • d.a none = (m-t) • d.E j := by
    rw [sub_smul,← e,← a,h.step,add_sub_cancel_left]
  have v : Along (d.E j) (d.a none) :=
    ⟨(d.r none (d.E j))⁻¹*(m-t),by rw [mul_smul,← f,inv_smul_smul₀ u]⟩
  obtain ⟨w,z⟩ := (line.symm n).trans v
  apply (h.toExact.blankReady n).free
  refine ⟨1 + d.r none d.x*w,?_⟩
  rw [Y,h.step,z,add_smul,one_smul,mul_smul]
  rfl

theorem redSolo (h : d.Fork i j k) (p : d.Solo none i j k) (i0 : i = 0) : False := by
  obtain ⟨line,fix,flag⟩ := h.displaced p (by simp)
  have k0 : k ≠ 0 := fun t => h.ik (i0.trans t.symm)
  have v := h.inactiveSelf p
  rw [h.shared k k0] at v
  have eq : d.G none (d.b k) = d.B none (d.b k) := by
    rw [d.flag,v,zero_smul,add_zero]
  have z := h.flip.marked (h.flip.atThin line)
  have t := h.flip.markedOff
  rw [eq] at z t
  have same := (kernel z (nonzero h.wk (h.alive j)) (h.atEdge line k) t).pull h.wk
  have row := h.flagLine line p.ready.nonzero same
  apply h.commonFlag fix _ flag
  rwa [h.step,h.leaf k k0,row,zero_smul,add_zero] at flag

theorem redLive (h : d.Fork i j k) (n : d.E none ≠ 0) (i0 : i = 0) : False := by
  have r := h.toExact.blankReady n
  have oj := h.liveBlank n i0
  have eq : d.U i = d.U none := by rw [i0,h.red]
  have same (l : K) : d.Acts i l ↔ d.Acts none l := by
    change Active (d.C (d.U i)) l ↔ Active (d.C (d.U none)) l
    rw [eq]
  have os : ¬d.Acts none j := fun t => oj ((same j).mpr t)
  by_cases ai : d.Acts none i
  · by_cases ak : d.Acts none k
    · exact h.conflict r oj os (by simp) (by simp) ai ak ((same i).mpr ai) ((same k).mpr ak)
    exact h.redSolo (h.anotherAt r os ak) i0
  have p := h.flip.anotherAt r os ai
  obtain ⟨tp,fix,flag⟩ := h.flip.displaced p (by simp)
  have miss : ¬d.Acts i i := fun t => ai ((same i).mp t)
  have tk := (h.flip.displaced (h.flip.anotherAt h.ready oj miss) (diff h.ik)).1
  exact h.flip.double tk tp fix flag i0

theorem absent (h : d.Fork i j k) (dead : d.E none = 0) (off : ¬d.Acts i j) :
    d.Solo i i j k := by
  have line : Along (d.E j) (d.E none) := ⟨0,by rw [dead,zero_smul]⟩
  apply h.anotherAt h.ready off
  intro act
  exact h.apart dead (h.only off (h.flip.atThin line) act)

theorem lateFix (h : d.Fork i j k) (ai : d.Acts j i)
    (n : d.v i (d.b i) = 0) : Along (d.H i (d.E j)) (d.A i (d.E j)) := by
  have off := (h.head i i).off (diff h.ij.symm)
  rw [d.flag,n,zero_smul,add_zero] at off
  have hit := (h.twice i).on ai
  exact (kernel hit (nonzero h.wi (nonzeroPair h.toExact j i)) off
    ((h.twice i).off (diff h.ij.symm))).pull h.wi

theorem redVoid (h : d.Fork i j k) (dead : d.E none = 0) (i0 : i = 0) : False := by
  have line : Along (d.E j) (d.E none) := ⟨0,by rw [dead,zero_smul]⟩
  have ui : d.U i = d.U none := by rw [i0,h.red]
  have uk : d.U k ≠ d.U none := by
    intro e
    have same : d.Acts i j ↔ d.Acts k j := by
      change Active (d.C (d.U i)) j ↔ Active (d.C (d.U k)) j
      rw [ui,e]
    rcases h.visible with a|b
    · exact h.notBoth a (same.mp a) line
    exact h.notBoth (same.mpr b) b line
  have ak := h.flip.atThin line
  have fk := h.flip.hold ak (h.flip.atSingle line (h.flip.atChange line uk))
  have flag := h.flip.pin ak fk
  apply h.flip.commonFlag fk _ flag
  by_cases a : d.Acts i j
  · have off : ¬d.Acts k j := fun b => h.notBoth a b line
    exact flag.trans (h.lateFix (h.atThin line) (h.flip.inactiveSelf (h.flip.absent dead off)))
  exact h.soloOwn (h.absent dead a) (fun t => False.elim (t i0)) line

theorem redSide (h : d.Fork i j k) (i0 : i = 0) : False := by
  by_cases n : d.E none = 0
  · exact h.redVoid n i0
  exact h.redLive n i0

theorem impossible (h : d.Fork i j k) : False := by
  have all : ∀ i j k : K, i ≠ j → i ≠ k → j ≠ k → i = 0 ∨ j = 0 ∨ k = 0 := by decide
  rcases all i j k h.ij h.ik h.jk with e|e|e
  · exact h.redSide e
  · exact h.redBlock e
  exact h.flip.redSide e

end Fork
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
    (small : ¬Injective (d.A none))
    (branch : d.a (some 0) = d.a none)
    (leaf : ∀ i : K, i ≠ 0 → d.r i = d.r none)
    (red : d.U (some 0) = d.U none)
    (shared : ∀ i : K, i ≠ 0 → d.v i = d.v none)
    (step : ∀ s z, d.H s z = d.A s z + d.r s z • d.a s)
    (side : ∀ i : K, d.a i = d.a none ∨ d.r i = d.r none)
    (edit : ∀ i : K, ∃ (a : V) (b : V →ₗ[ℚ] ℚ), ∀ z, d.A i z = d.A none z + b z • a)
    (change : ∀ (i : K) z, d.B i z = d.B none z + d.q i z • d.c i)
    (early : ∀ i : K, ∃ t : ℚ, d.U i = d.U none + t • d.c i)
    (row : ∀ i : K, ∃ t : ℚ, ∀ z, d.v i z = d.v none z + t * d.q i z)
    (eitherFlag : ∀ i : K, d.U i = d.U none ∨ d.v i = d.v none)
    (pair : ∃ i j : K, i ≠ j ∧ d.v i = d.v none ∧ d.v j = d.v none) : d.Exact where
  small := small
  branch := branch
  leaf := leaf
  red := red
  shared := shared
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
  bothFlags i l k := (h [GC i,GC l] (by simp [legal,GC]) k).mpr (by simp [good,GC])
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
      (∀ i : K, t i = 0 → v i = v none) ∧
      (∀ i : K, t i = 1 → U i = U none) := by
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
  refine ⟨U,f,fun i => liftZ (a i 0),fun i => dot (b i 0),?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact update sw
    by_cases i0 : t i = 0
    · simp only [U,f,ite_eq_left i0]
      apply update
      intro m j
      simpa [FC,GC,i0,one,Fin.sum_univ_two] using (col i m j).2
    have i1 : t i = 1 := by
      have := cuts i
      omega
    simp only [U,f,ite_eq_right i0]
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
    simp only [f,ite_eq_right i0,dot,LinearMap.coe_mk,AddHom.coe_mk,Int.cast_add,Int.cast_mul,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  · intro i
    by_cases i0 : t i = 0
    · exact Or.inr (by simp [f,i0])
    exact Or.inl (by simp [U,i0])
  · intro i i0
    simp [f,i0]

  · intro i i1
    simp [U,i1]

theorem coordinate {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4}
    (a : fit 2 A ![1,1,1] ![1,0,0]) (b : fit 4 B ![1,1,1] ![1,0,0])
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  have count : ∀ i : K, (![1,1,1] : K → ℕ) i = 1 := by decide
  have cuts : ∀ i : K, (![1,0,0] : K → ℕ) i ≤ 1 := by decide
  have cut : ∀ i : K, i ≠ 0 → (![1,0,0] : K → ℕ) i = 0 := by decide
  obtain ⟨u,w,m,rw0,hw,ed,_,_,side,wa,ua⟩ := fitOne a count cuts
  obtain ⟨U,v,c,q,hv,ch,hc,hr,hs,hh,uu⟩ := fitOne b count cuts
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
  have pair : ∃ i j : K, i ≠ j ∧ v i = v none ∧ v j = v none :=
    ⟨1,2,by decide,hh 1 rfl,hh 2 rfl⟩
  by_cases wide : Injective (d.A none)
  · let e : ClearPlane.Reader := ⟨d.A,d.H,d.B,d.U,d.v,d.c,d.q,d.a,d.r,d.x,d.y,d.C⟩
    exact (ClearPlane.Reader.ofTests (d := e) h wide hw side (fun l => ⟨m l,rw0 l,ed l⟩)
      ch hc hr hs pair).finish
  exact (Reader.ofTests h wide (ua 0 rfl) (fun i ne => wa i (cut i ne))
    (uu 0 rfl) (fun i ne => hh i (cut i ne))
    hw side (fun l => ⟨m l,rw0 l,ed l⟩) ch hc hr hs pair).finish

end NarrowPlane

theorem OG.Sea3f0c987c233a342ed4003aa90d9a50 : let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,1] ![1,0,0] ∧
  fit 4 B ![1,1,1] ![1,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  dsimp only
  rintro ⟨A,B,x,y,C,_,_,_,a,b,ok⟩
  exact NarrowPlane.coordinate (x := x) (y := y) (C := C) a b ok
