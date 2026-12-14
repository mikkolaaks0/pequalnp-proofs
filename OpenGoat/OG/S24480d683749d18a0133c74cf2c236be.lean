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

namespace NextBlank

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
  firstU : d.U (some 0) = d.U none
  wide : Injective (d.A none)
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

theorem Exact.two (h : d.Exact) : d.Wide 2 := by
  unfold Wide
  rw [h.lastA]
  exact h.wide

theorem Exact.flagWide (h : d.Exact) (l : K) : Injective (d.H l) := by
  by_contra fail
  have n : d.H l (d.E none) ≠ 0 := by
    rw [← h.same]
    exact nonzeroPair h 2 l
  obtain ⟨i,act⟩ := someActive (d.C (d.U none))
  have a := (thin fail n (d.Y none)).map (d.A i)
  exact act ⟨_,(contrast a ((h.head i l).no none (by simp))
    ((h.head i l).yes none)).2⟩

theorem Exact.ready (h : d.Exact) (i : K) : d.Ready i := by
  by_cases e : i = 2
  · subst i
    exact h.lastReady
  let j : K := 2
  have wj : d.Wide j := h.two
  have ij : i ≠ j := e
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
  exact h.lastReady.free back

theorem Exact.side (h : d.Exact) (si : ¬d.Wide i) (ne : s ≠ some i)
    (z : d.A i (d.E s) ≠ 0) : Pure (d.C (d.U s) (d.E i)) i := by
  have a := (contrast (thin si z (d.Y s)) ((h.one i).no s ne)
    ((h.one i).yes s)).2
  obtain ⟨_,e⟩ := (thin si (h.alive i) (d.E s)).map (d.C (d.U s))
  exact Pure.back e a

theorem Exact.offAxis (h : d.Exact) (si : ¬d.Wide 0)
    (ne : s ≠ some 0) (ns : d.E s = d.E none) : Pure (d.C (d.U s) (d.E (some 0))) 0 := by
  let i : K := 0
  by_cases z : d.A i (d.E s) = 0
  · have nz : d.A i d.a ≠ 0 := by
      intro e
      rw [ns] at z
      exact live ((h.one i).yes none).nz
        (by rw [Y,h.late none (Or.inl rfl),map_add,map_smul,e,smul_zero,add_zero]; exact z)
    have flag := nonzero (h.flagWide i) (show d.E s ≠ 0 from by rw [ns]; exact h.start)
    rw [h.late i (Or.inr rfl),z,zero_add] at flag
    have r : d.r i (d.E s) ≠ 0 := fun e => flag (by rw [e,zero_smul])
    have n : d.A i (d.H i (d.E s)) ≠ 0 := by
      rw [h.late i (Or.inr rfl),z,zero_add,map_smul]
      exact smul_ne_zero r nz
    have a := (contrast (thin si n (d.H i (d.Y s))) ((h.head i i).no s ne)
      ((h.head i i).yes s)).2
    obtain ⟨_,e⟩ := (thin si (h.alive i) (d.H i (d.E s))).map (d.C (d.U s))
    exact Pure.back e a
  exact h.side si ne z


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

theorem Exact.edgeZero (h : d.Exact) (ready : d.Ready k) (i : K) (z : V) :
    d.D k (d.B none (d.b i)) (d.A i (d.A none z)) = 0 := by
  let f := (d.D k (d.B none (d.b i))).comp ((d.A i).comp (d.A none))
  have a : f (d.E k) = 0 := d.silence k (h.edge i k).1
  have b : d.D k (d.B none (d.b i)) (d.A i (d.A none (d.Y k))) = 0 := by
    rw [← d.erase]
    exact d.silence k (h.edge i k).2
  exact vanish (f := f) ready.nonzero ready.free a b z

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

theorem Exact.loud (h : d.Exact) (i : K) : d.v none (d.b i) ≠ 0 := by
  by_cases wi : d.Wide i
  · by_cases eq : i = 2
    · subst i
      by_cases z : d.Wide 0
      · exact h.wideNonzero h.two z (by decide)
      intro e
      exact (h.offAxis z (by decide : some (2 : K) ≠ some 0) h.same).on
        (h.atCorner h.two e 0 (by decide) _)
    exact h.wideNonzero wi h.two eq
  exact h.thinNonzero wi

theorem Exact.dark (h : d.Exact) (ki : k ≠ i) :
    d.D k (d.U none) (d.A i (d.H none (d.E k))) = 0 := by
  have n : d.D k (d.G none (d.b i)) (d.A i (d.H none (d.E k))) = 0 :=
    d.silence k ((h.mid i none k).2.1 ki)
  rw [h.blankMix] at n
  exact Classical.byContradiction fun t => smul_ne_zero (h.loud i) t n

theorem Exact.lit (h : d.Exact) (ai : d.Acts i i) :
    d.D i (d.U none) (d.A i (d.H none (d.E i))) ≠ 0 := by
  have t := (d.response i ((h.mid i none i).2.2 rfl)).mpr ai
  change d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at t
  rw [h.blankMix] at t
  exact fun e => t (by rw [e,smul_zero])

theorem Exact.silent (h : d.Exact) (off : ¬d.Acts k i) (z : V) :
    d.D k (d.U none) (d.A i (d.H none z)) = 0 := by
  have a : d.D k (d.U none) (d.A i (d.H none (d.Y k))) = 0 := by
    have r := (d.response k (h.mid i none k).1).not.mpr off
    rw [d.erase,h.blankMix] at r
    exact Classical.byContradiction fun n => r (smul_ne_zero (h.loud i) n)
  have b : d.D k (d.U none) (d.A i (d.H none (d.E k))) = 0 := by
    by_cases ki : k = i
    · subst k
      have r := (d.response i ((h.mid i none i).2.2 rfl)).not.mpr off
      change ¬d.D i (d.G none (d.b i)) (d.A i (d.H none (d.E i))) ≠ 0 at r
      rw [h.blankMix] at r
      exact Classical.byContradiction fun n => r (smul_ne_zero (h.loud i) n)
    exact h.dark ki
  exact vanish (f := (d.D k (d.U none)).comp ((d.A i).comp (d.H none)))
    (h.alive k) (h.ready k).free b a z

theorem Exact.sleep (h : d.Exact) (off : ¬d.Acts k i) (z : V) :
    d.D k (d.U none) (d.A i z) = 0 := by
  have q : Injective (d.H none) := by
    rw [← h.lastH]
    exact h.flagWide 2
  obtain ⟨x,rfl⟩ := cover q z
  exact h.silent off x

theorem Exact.active (h : d.Exact) (wi : d.Wide i) (k : K) : d.Acts k i := by
  by_contra off
  obtain ⟨t,nt⟩ := h.illum k
  obtain ⟨q,rfl⟩ := cover wi t
  exact nt (h.sleep off q)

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

theorem Exact.delta (h : d.Exact) (wi : d.Wide i) (ie : i ≠ 2) (k : K) (z : V) :
    d.D k (d.B i (d.b i)) z = d.q i (d.b i) • d.D k (d.c i) z := by
  rw [h.change i ie,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    h.bottomPair wi,zero_add]

theorem Exact.spot (h : d.Exact) (wi : d.Wide i) (ie : i ≠ 2) :
    d.q i (d.b i) ≠ 0 ∧ d.D (some 2) (d.c i) ≠ 0 := by
  have z := (h.twice i).on (h.active wi 2)
  rw [h.delta wi ie] at z
  exact ⟨fun e => z (by rw [e,zero_smul]), fun e => z (by rw [e];simp)⟩

theorem Exact.lock (h : d.Exact) (wi : d.Wide i) (ie : i ≠ 2) :
    Along (d.E (some 2)) (d.A i (d.E (some 2))) := by
  have a := (h.one i).off (diff ie.symm)
  change d.D (some 2) (d.B i d.y) (d.A i (d.E (some 2))) = 0 at a
  rw [h.change i ie,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at a
  have z : d.D (some 2) (d.B none d.y) (d.A i (d.E (some 2))) = 0 := h.bottom 2 _
  rw [z,zero_add] at a
  have n := (h.one i).on (h.active wi 2)
  change d.D (some 2) (d.B i d.y) (d.A i (d.Y (some 2))) ≠ 0 at n
  rw [h.change i ie,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at n
  have z' : d.D (some 2) (d.B none d.y) (d.A i (d.Y (some 2))) = 0 := h.bottom 2 _
  rw [z',zero_add] at n
  have nz : d.q i d.y ≠ 0 := fun e => n (by rw [e,zero_smul])
  have no : d.D (some 2) (d.c i) (d.A i (d.E (some 2))) = 0 :=
    Classical.byContradiction fun t => smul_ne_zero nz t a
  have off : d.D (some 2) (d.B i (d.b i)) (d.A i (d.E (some 2))) = 0 := by
    rw [h.delta wi ie,no,smul_zero]
  exact (kernel ((h.twice i).on (h.active wi 2)) (nonzero wi (h.alive 2))
    off ((h.twice i).off (diff ie.symm))).pull wi

theorem Exact.meet (h : d.Exact) (wi : d.Wide i) (ie : i ≠ 2) :
    d.B i (d.b (some 2)) = d.B none (d.b (some 2)) := by
  have e : d.D (some 2) (d.B i (d.b (some 2))) = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨p,rfl⟩ := cover h.two z
    obtain ⟨q,rfl⟩ := cover wi p
    exact (h.wrong i 2 ie).zero (h.ready 2) q
  have no : d.D (some 2) (d.B none (d.b (some 2))) = 0 := by
    apply LinearMap.ext
    exact h.bottomPair h.two 2
  rw [h.change i ie,map_add,map_smul,no,zero_add] at e
  have kill : d.q i (d.b (some 2)) = 0 :=
    Classical.byContradiction fun n => smul_ne_zero n (h.spot wi ie).2 e
  rw [h.change i ie,kill,zero_smul,add_zero]


theorem Exact.align (h : d.Exact) (wi : d.Wide i) (ie : i ≠ 2) :
    Along (d.E (some 2)) (d.E i) := by
  let f := d.view i (d.B i (d.b (some 2)))
  have a : f (d.A (some 2) (d.E i)) = 0 := (h.one 2).off (diff ie)
  have b : f (d.A (some 2) (d.E (some 2))) = 0 := by
    unfold f
    rw [h.meet wi ie,h.same]
    exact d.silence i ((h.one 2).no none (by simp))
  have n : f (d.A (some 2) (d.Y i)) ≠ 0 := (h.one 2).on (h.active h.two i)
  exact (kernel n (nonzero h.two (h.alive 2)) b a).pull h.two

theorem Exact.otherThin (h : d.Exact) (ie : i ≠ 2) : ¬d.Wide i := by
  intro wi
  obtain ⟨j,ij,ej⟩ := last i 2
  have dep := h.align wi ie
  have x : Along (d.E (some 2)) d.x :=
    (((h.lock wi ie).symm (nonzero wi (h.alive 2))).trans dep).pull wi
  have nz : d.A j (d.H none (d.E (some 2))) ≠ 0 :=
    (x.map (d.H none)).move (live ((h.one j).yes none).nz)
  have own := h.lit (h.active h.two 2)
  have p := nonzero h.two (nonzeroPair h i none)
  obtain ⟨t,nt⟩ := h.illum i
  have e := kernel nt p (h.dark ie) (h.dark ij)
  have u := ((dep.symm (h.alive i)).map (d.H none)).map (d.A j)
  have v := ((dep.symm (h.alive i)).map (d.H none)).map (d.A (some 2))
  exact own ((((u.symm nz).trans (e.symm (fun z => nz (u.zero z)))).trans v).kill (h.dark ej))

theorem Exact.hidden (h : d.Exact) (si : ¬d.Wide 0)
    (k : K) (hk : k = 0 ∨ k = 2) : Pure (d.C (d.U k) (d.E (some 0))) 0 := by
  rcases hk with rfl|rfl
  · rw [h.firstU]
    exact h.offAxis si (s := none) (by simp) rfl
  exact h.offAxis si (by decide) h.same

theorem Exact.separate (h : d.Exact) (si : ¬d.Wide 0) (sj : ¬d.Wide 1) :
    ¬Along (d.E (some 0)) (d.E (some 1)) := by
  intro dep
  have one := h.hidden si 0 (Or.inl rfl)
  have two := h.side sj (by decide : some (0 : K) ≠ some 1) (dep.move (h.twiceLive 1))
  exact one.apart two (by decide) (dep.map _)

theorem Exact.low (h : d.Exact) (si : ¬d.Wide 0)
    (k : K) (hk : k = 0 ∨ k = 2) : d.D k (d.U none) (d.E (some 0)) = 0 :=
  h.sleep (i := 0) (fun act => act ⟨_,h.hidden si k hk⟩) d.x

theorem Exact.line (h : d.Exact) (si : ¬d.Wide 0) (sj : ¬d.Wide 1)
    (k : K) (hk : k = 0 ∨ k = 2) : d.A (some 1) (d.H none (d.E k)) = 0 := by
  by_contra n
  have ne : k ≠ 1 := by rcases hk with rfl|rfl <;> decide
  obtain ⟨t,nt⟩ := h.illum k
  have dep := kernel nt (h.alive 0) (h.low si k hk) (h.dark ne)
  exact h.separate si sj (dep.trans ((thin sj (h.alive 1) (d.H none (d.E k))).symm n))

theorem Exact.finish (h : d.Exact) : False := by
  have si := h.otherThin (by decide : (0 : K) ≠ 2)
  have sj := h.otherThin (by decide : (1 : K) ≠ 2)
  have n := nonzeroPair h 0 none
  have dep := kernel (show d.A (some 1) d.x ≠ 0 from h.alive 1) n
    (h.line si sj 0 (Or.inl rfl)) (h.line si sj 2 (Or.inr rfl))
  obtain ⟨t,nt⟩ := h.illum 0
  have rel := kernel nt (h.alive 0) (h.low si 0 (Or.inl rfl))
    (h.dark (by decide : (0 : K) ≠ 2))
  exact h.lit (h.active h.two 2)
    ((rel.trans (dep.map (d.A (some 2)))).kill (h.low si 2 (Or.inr rfl)))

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
    (firstU : d.U (some 0) = d.U none)
    (wide : Injective (d.A none))
    (change : ∀ i : K, i ≠ 2 → ∀ z, d.B i z = d.B none z + d.q i z • d.c i) :
    d.Exact where
  late := late
  lastA := lastA
  lastH := lastH
  firstU := firstU
  change := change
  wide := wide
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
    (lastZ : p 2 = 0) (two : r 2 = 0) (late : r 0 ≤ p 0) :
    ∃ (u : V) (w : I → V →ₗ[ℚ] ℚ),
      (∀ i, i = none ∨ i = some 0 → ∀ z, action (A (GC i)) z = action (A (FC i)) z + w i z • u) ∧
      action (A (FC (some 2))) = action (A DC) ∧
      action (A (GC (some 2))) = action (A UC) := by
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
  exact ⟨liftZ u,w,wh,congrArg action ea,congrArg action eb⟩

theorem fitRight {B : L → Mat N} {s t : K → ℕ} (b : fit N B s t)
    (one : ∀ i, i ≠ 2 → s i ≤ 1) (right : s 0 ≤ t 0) :
    ∃ (U : I → W N) (v : I → W N →ₗ[ℚ] ℚ) (c : K → W N) (q : K → W N →ₗ[ℚ] ℚ),
      (∀ i z, action (B (GC i)) z = action (B (FC i)) z + v i z • U i) ∧
      U (some 0) = U none ∧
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
  · have neg (k : Fin 2) : ¬(t 0 ≤ k.val ∧ k.val < s 0) := by omega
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

theorem nonsingular {T : Mat 2} (det : T 0 0 * T 1 1 ≠ T 0 1 * T 1 0) :
    Injective (action T) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have a := congrFun hz 0
  have b := congrFun hz 1
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,Fin.sum_univ_two,Pi.zero_apply] at a b
  have n : (T 0 0 : ℚ) * T 1 1 - (T 0 1 : ℚ) * T 1 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast det
  funext i
  change z i = 0
  apply (mul_eq_zero.mp (show ((T 0 0 : ℚ) * T 1 1 - (T 0 1 : ℚ) * T 1 0) * z i = 0 from ?_)).resolve_left n
  fin_cases i
  · change ((T 0 0 : ℚ) * T 1 1 - (T 0 1 : ℚ) * T 1 0) * z 0 = 0
    linear_combination (T 1 1 : ℚ) * a - (T 0 1 : ℚ) * b
  change ((T 0 0 : ℚ) * T 1 1 - (T 0 1 : ℚ) * T 1 0) * z 1 = 0
  linear_combination (T 0 0 : ℚ) * b - (T 1 0 : ℚ) * a

theorem coordinate {A : L → Mat 2} {B : L → Mat N} {x : Z 2} {y : Z N}
    {C : K → Fin 2 → Z N} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit N B s t)
    (lastZ : p 2 = 0) (two : r 2 = 0) (late : r 0 ≤ p 0)
    (one : ∀ i, i ≠ 2 → s i ≤ 1) (right : s 0 ≤ t 0)
    (det : A DC 0 0 * A DC 1 1 ≠ A DC 0 1 * A DC 1 0)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,w,hw,fa,fh⟩ := fitLeft a lastZ two late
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
  exact (Reader.ofTests h hw fa fh fu (nonsingular det) ch).finish

end NextBlank

set_option maxHeartbeats 3200000 in
theorem OG.S24480d683749d18a0133c74cf2c236be : let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,0] ![1,0,0] ∧
  fit 4 B ![1,1,2] ![1,0,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M L fit run
  rintro ⟨A,B,x,y,C,_,_,det,ha,hb,test⟩
  apply NextBlank.coordinate (x := x) (y := y) (C := C) ha hb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact det
  · exact test
