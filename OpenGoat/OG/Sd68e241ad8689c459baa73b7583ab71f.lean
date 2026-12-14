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
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace CommonTriple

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

variable {i j k l s : K}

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

structure Reader where
  A : K → EndV
  H : K → EndV
  B : K → EndW
  T : EndW
  U : W
  r : K → W →ₗ[ℚ] ℚ
  c : K → W
  q : K → W →ₗ[ℚ] ℚ
  x : V
  y : W
  C : Output


namespace Reader
variable (d : Reader)

def Simple := ∀ i, i ≠ 2 → ∀ z, d.B i z = d.T z + d.q i z • d.c i

def G (i : K) : EndW := d.B i + (d.r i).smulRight d.U

theorem flag (i : K) (z : W) : d.G i z = d.B i z + d.r i z • d.U := rfl

def E (i : K) := d.A i d.x
def Y (i : K) := d.H i d.x
def b (i : K) := d.B i d.y

structure Clean (i : K) (P : EndV) (z : W) : Prop where
  yes : ∀ s, Pure (d.C (d.G s z) (P (d.Y s))) i
  own : Pure (d.C (d.B i z) (P (d.E i))) i
  no : ∀ s, s ≠ i → d.C (d.B s z) (P (d.E s)) = 0

structure Mixed (P : EndV) (z : W) : Prop where
  kept : ∀ s, d.C (d.B s z) (P (d.E s)) = 0
  mark : ∀ s, d.C (d.G s z) (P (d.Y s)) = 0

structure Exact : Prop where
  single : ∀ i, Pure (d.C (d.b i) (d.E i)) i
  first : ∀ s l, Pure (d.C (d.B s (d.G l d.y)) (d.H l (d.E s))) s
  one : ∀ i, d.Clean i (d.A i) (d.b i)
  head : ∀ i l, d.Clean i ((d.A i).comp (d.H l)) (d.G l (d.b i))
  tail : ∀ i l, d.Clean i ((d.H l).comp (d.A i)) (d.B i (d.G l d.y))
  twice : ∀ i, d.Clean i ((d.A i).comp (d.A i)) (d.B i (d.b i))
  wrong : ∀ l i, l ≠ i → d.Mixed ((d.A i).comp (d.A l)) (d.B l (d.b i))

abbrev Wide (i : K) := Injective (d.A i)
abbrev Acts (i : K) := Active (d.C d.U) i
abbrev Free (s : K) := ¬Along (d.E s) (d.Y s)
abbrev Zq := X ⧸ LinearMap.range (d.C d.U)
def view : W →ₗ[ℚ] V →ₗ[ℚ] d.Zq where
  toFun z := (LinearMap.range (d.C d.U)).mkQ.comp (d.C z)
  map_add' := by intro z t; ext p; simp
  map_smul' := by intro a z; ext p; simp

def D (s : K) := d.view.comp (d.B s)

theorem erase (s : K) (z : W) : d.view (d.G s z) = d.D s z := by
  apply LinearMap.ext
  intro p
  have e : d.view d.U p = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨p,rfl⟩
  rw [flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,e,smul_zero,add_zero]
  rfl

theorem response {z : W} {p : V} (h : Pure (d.C z p) i) :
    d.view z p ≠ 0 ↔ d.Acts i := by
  constructor
  · rintro live ⟨t,ht⟩
    obtain ⟨c,e⟩ := ht.dep h
    apply live
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨c • t,by rw [map_smul,e]⟩
  · intro act e
    obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
    exact act ⟨t,by rw [ht]; exact h⟩

theorem silence {z : W} {p : V} (h : d.C z p = 0) : d.view z p = 0 := by
  change (LinearMap.range (d.C d.U)).mkQ (d.C z p) = 0
  rw [h,map_zero]

end Reader
namespace Reader

variable {d : Reader} {P : EndV} {z : W}

theorem Exact.alive (h : d.Exact) (i : K) : d.E i ≠ 0 := live (h.single i).nz

theorem Exact.twiceLive (h : d.Exact) (i : K) : d.A i (d.E i) ≠ 0 :=
  live (h.one i).own.nz

theorem Clean.on (h : d.Clean i P z) (act : d.Acts i) (s : K) :
    d.D s z (P (d.Y s)) ≠ 0 := by
  rw [← d.erase]
  exact (d.response (h.yes s)).mpr act

theorem Clean.self (h : d.Clean i P z) (act : d.Acts i) :
    d.D i z (P (d.E i)) ≠ 0 := (d.response h.own).mpr act

theorem Clean.off (h : d.Clean i P z) (ne : s ≠ i) :
    d.D s z (P (d.E s)) = 0 := d.silence (h.no s ne)

theorem Exact.free (h : d.Exact) (act : d.Acts i) (ne : s ≠ i) : d.Free s :=
  fun dep => (h.one i).on act s ((dep.map _).kill ((h.one i).off ne))

theorem Mixed.zero (h : d.Exact) (g : d.Mixed P z) (free : d.Free s)
    (v : V) : d.D s z (P v) = 0 := by
  have a : d.D s z (P (d.Y s)) = 0 := by
    rw [← d.erase]
    exact d.silence (g.mark s)
  exact vanish (f := (d.D s z).comp P) (h.alive s) free (d.silence (g.kept s)) a v

theorem Clean.zero (h : d.Exact) (g : d.Clean i P z) (free : d.Free s)
    (off : ¬d.Acts i) (v : V) : d.D s z (P v) = 0 := by
  have a : d.D s z (P (d.Y s)) = 0 := by
    rw [← d.erase]
    exact Classical.byContradiction fun n => off ((d.response (g.yes s)).mp n)
  have b : d.D s z (P (d.E s)) = 0 := by
    by_cases ne : s = i
    · subst s
      exact Classical.byContradiction fun n => off ((d.response g.own).mp n)
    exact g.off ne
  exact vanish (f := (d.D s z).comp P) (h.alive s) free b a v


theorem Clean.force (h : d.Clean i P z) (small : ¬Injective P)
    (ne : j ≠ i) (nz : P (d.E j) ≠ 0) : Pure (d.C d.U (P (d.E j))) i := by
  have dep := thin small nz (d.Y j)
  have eq := dep.kill (h.no j ne)
  have test := h.yes j
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,eq,
    zero_add] at test
  obtain ⟨r,t⟩ := dep
  rw [t,map_smul,smul_smul] at test
  exact Pure.back rfl test

theorem Exact.pair (h : d.Exact) (si : ¬d.Wide i) (sj : ¬d.Wide j)
    (ne : i ≠ j) : ¬Along (d.E i) (d.E j) := by
  intro dep
  have rev := dep.symm (h.alive j)
  have aa := (h.one i).force si ne.symm (rev.move (h.twiceLive i))
  have bb := (h.one j).force sj ne (dep.move (h.twiceLive j))
  have line := ((thin si (h.alive i) (d.E j)).symm (rev.move (h.twiceLive i))).trans dep
  exact aa.apart bb ne ((line.trans (thin sj (h.alive j) (d.E i))).map _)

theorem Exact.flagWide (h : d.Exact) (l : K) : Injective (d.H l) := by
  by_contra fail
  have small (i : K) : ¬Injective ((d.H l).comp (d.A i)) := by
    intro keep
    have inj : Injective (d.A i) := fun _ _ e => keep (congrArg (d.H l) e)
    apply fail
    intro x y e
    obtain ⟨x,rfl⟩ := cover inj x
    obtain ⟨y,rfl⟩ := cover inj y
    exact congrArg (d.A i) (keep e)
  let f := (d.C d.U).comp (d.H l)
  have atMost {i j : K} (ij : i ≠ j) (a : ¬Active f i) (b : ¬Active f j) : False := by
    obtain ⟨p,hp⟩ := Classical.byContradiction (p := ∃ p, Pure (f p) i) a
    obtain ⟨q,hq⟩ := Classical.byContradiction (p := ∃ p, Pure (f p) j) b
    exact hp.apart hq ij ((thin fail (live (f := d.C d.U) hp.nz) q).map _)
  have many : ∃ i j : K, i ≠ j ∧ Active f i ∧ Active f j := by
    obtain ⟨i,hi⟩ := someActive f
    obtain ⟨j,k,ij,ik,jk⟩ := three i
    by_cases e : Active f j
    · exact ⟨i,j,ij,hi,e⟩
    exact ⟨i,k,ik,hi,Classical.byContradiction (atMost jk e)⟩
  obtain ⟨i,j,ij,ai,aj⟩ := many
  obtain ⟨k,ik,jk⟩ := last i j
  have kill {m s : K} (a : Active f m) (ms : m ≠ s) :
      ((d.H l).comp (d.A m)) (d.E s) = 0 :=
    Classical.byContradiction fun n =>
      a ⟨d.A m (d.E s),(h.tail m l).force (small m) ms.symm n⟩
  have dep := kernel (live (h.tail i l).own.nz) (h.alive k) (kill ai ik) (kill ai ij)
  exact live (h.tail j l).own.nz (dep.kill (kill aj jk))

theorem Exact.hidden (h : d.Exact) (a : d.Acts i) (sm : ¬d.Wide i)
    (ne : j ≠ i) : d.A i (d.E j) = 0 := by
  by_contra nz
  exact a ⟨_,(h.one i).force sm ne nz⟩

theorem Exact.same (h : d.Exact) (a : d.Acts i) (sm : ¬d.Wide i)
    (ji : j ≠ i) (ki : k ≠ i) : Along (d.E j) (d.E k) :=
  kernel (h.twiceLive i) (h.alive j) (h.hidden a sm ji) (h.hidden a sm ki)

theorem Exact.hold (h : d.Exact) (a : d.Acts i) (sm : ¬d.Wide i)
    (ji : j ≠ i) (l : K) : Along (d.E j) (d.H l (d.E j)) := by
  apply kernel (h.twiceLive i) (h.alive j) (h.hidden a sm ji)
  by_contra nz
  exact (h.head i l).on a j ((thin sm nz _).kill ((h.head i l).off ji))

theorem Exact.block (h : d.Exact) (a : d.Acts i) (sm : ¬d.Wide i)
    (ji : j ≠ i) (wj : d.Wide j) : ¬Along (d.E j) (d.A j (d.E j)) := by
  intro dep
  have hit : Along d.x (d.E j) := dep.pull wj
  exact h.alive i ((hit.symm (h.alive j)).kill (h.hidden a sm ji))

end Reader
namespace Reader

variable {d : Reader} {P : EndV} {z : W}

theorem Exact.flags (h : d.Exact) (i j : K) :
    d.H i (d.E j) ≠ 0 := nonzero (h.flagWide i) (h.alive j)

theorem Exact.freeAll (h : d.Exact) (ai : d.Acts i) (aj : d.Acts j)
    (ij : i ≠ j) (s : K) : d.Free s := by
  by_cases ne : s = i
  · subst s
    exact h.free aj ij
  exact h.free ai ne

theorem Exact.notTwo (h : d.Exact) (ai : d.Acts i) (aj : d.Acts j)
    (ij : i ≠ j) (si : ¬d.Wide i) (sj : ¬d.Wide j) : False := by
  obtain ⟨k,ik,jk⟩ := last i j
  exact h.pair si sj ij ((h.same aj sj ij jk.symm).trans (h.same ai si ik.symm ij.symm))

theorem Exact.firstHidden (h : d.Exact) (si : ¬d.Wide i) (wj : d.Wide j)
    (ji : j ≠ i) (free : d.Free i) : d.r j (d.b i) ≠ 0 := by
  intro off
  have eq : d.G j (d.b i) = d.B j (d.b i) := by rw [flag,off,zero_smul,add_zero]
  have yes := (h.head i j).yes i
  have own := (h.head i j).own
  rw [eq] at yes own
  have a : d.A i (d.A j (d.E i)) = 0 := by
    by_contra nz
    exact own.nz ((thin si nz _).kill ((h.wrong j i ji).kept i))
  have b : d.A i (d.A j (d.Y i)) = 0 := by
    by_contra nz
    exact yes.nz ((thin si nz _).kill ((h.wrong j i ji).mark i))
  obtain ⟨p,hp⟩ := cover wj d.x
  have no := vanish (f := (d.A i).comp (d.A j)) (h.alive i) free a b p
  rw [LinearMap.comp_apply,hp] at no
  exact h.alive i no

theorem Exact.mix (h : d.Exact) (free : d.Free s) (ne : j ≠ i) (v : V) :
    d.D s (d.G j (d.b i)) (d.A i (d.A j v)) =
      d.r j (d.b i) • d.D s d.U (d.A i (d.A j v)) := by
  have z : d.D s (d.B j (d.b i)) (d.A i (d.A j v)) = 0 :=
    (h.wrong j i ne).zero h free v
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,z,zero_add]

theorem Exact.mixWide (h : d.Exact) (free : d.Free s) (ne : j ≠ i)
    (wj : d.Wide j) (v : V) : d.D s (d.G j (d.b i)) (d.A i v) =
      d.r j (d.b i) • d.D s d.U (d.A i v) := by
  obtain ⟨p,rfl⟩ := cover wj v
  exact h.mix free ne p

theorem Exact.signal (h : d.Exact) (free : d.Free s) (ai : d.Acts i)
    (ne : j ≠ i) (wj : d.Wide j) :
    d.r j (d.b i) ≠ 0 ∧ d.D s d.U (d.A i (d.H j (d.Y s))) ≠ 0 := by
  have t := (h.head i j).on ai s
  rw [LinearMap.comp_apply,h.mixWide free ne wj] at t
  exact ⟨fun e => t (by rw [e,zero_smul]),fun e => t (by rw [e,smul_zero])⟩

theorem Exact.signalOwn (h : d.Exact) (free : d.Free i) (ai : d.Acts i)
    (ne : j ≠ i) (wj : d.Wide j) :
    d.D i d.U (d.A i (d.H j (d.E i))) ≠ 0 := by
  have t := (h.head i j).self ai
  rw [LinearMap.comp_apply,h.mixWide free ne wj] at t
  exact fun e => t (by rw [e,smul_zero])

theorem Exact.signalOff (h : d.Exact) (ai : d.Acts i)
    (ne : j ≠ i) (wj : d.Wide j) (si : s ≠ i) :
    d.D s d.U (d.A i (d.H j (d.E s))) = 0 := by
  have free := h.free ai si
  have t := (h.head i j).off si
  rw [LinearMap.comp_apply,h.mixWide free ne wj] at t
  exact Classical.byContradiction fun n => smul_ne_zero (h.signal free ai ne wj).1 n t


theorem Exact.inactive (h : d.Exact) (free : d.Free s) (off : ¬d.Acts i)
    (j : K) (z : V) : d.r j (d.b i) • d.D s d.U (d.A i (d.A j z)) = 0 := by
  obtain ⟨p,hp⟩ := cover (h.flagWide j) (d.A j z)
  have miss := (h.head i j).zero h free off p
  rw [LinearMap.comp_apply,hp] at miss
  by_cases e : j = i
  · subst j
    have old : d.D s (d.B i (d.b i)) (d.A i (d.A i z)) = 0 :=
      (h.twice i).zero h free off z
    rwa [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,old,zero_add] at miss
  rwa [h.mix free e] at miss

theorem Exact.noChange (h : d.Exact) (free : d.Free s) (off : ¬d.Acts i)
    (wi : d.Wide i) (wj : d.Wide j) {p : V} (nz : d.D s d.U p ≠ 0) :
    d.r j (d.b i) = 0 := by
  obtain ⟨z,rfl⟩ := cover wi p
  obtain ⟨v,rfl⟩ := cover wj z
  exact Classical.byContradiction fun n => smul_ne_zero n nz (h.inactive free off j v)

theorem Exact.still (h : d.Exact) (free : d.Free s) (off : ¬d.Acts i)
    (si : ¬d.Wide i) (fi : d.Free i) (ne : j ≠ i) (wj : d.Wide j) :
    d.D s d.U (d.E i) = 0 := by
  obtain ⟨v,hv⟩ := cover wj d.x
  have t := h.inactive free off j v
  rw [hv] at t
  exact Classical.byContradiction fun n => smul_ne_zero (h.firstHidden si wj ne fi) n t

theorem Exact.offset (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (ji : j ≠ i) (si : s ≠ i) :
    d.r j (d.b i) • d.D s d.U (d.A i (d.E j)) = 0 ↔
      Along (d.H j (d.E s)) (d.E j) := by
  rw [show d.r j (d.b i) • d.D s d.U (d.A i (d.E j)) =
      d.D s (d.G j (d.b i)) (d.A i (d.E j)) from (h.mix (h.free ai si) ji d.x).symm]
  constructor
  · intro zero
    exact (kernel ((h.head i j).on ai s) (nonzero wi (h.flags j s))
      ((h.head i j).off si) zero).pull wi
  · intro dep
    exact (dep.map (d.A i)).kill ((h.head i j).off si)

theorem Exact.spark (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (ji : j ≠ i) (si : s ≠ i) (miss : ¬Along (d.H j (d.E s)) (d.E j)) :
    d.r j (d.b i) ≠ 0 ∧ d.D s d.U (d.A i (d.E j)) ≠ 0 := by
  have nz := mt (h.offset ai wi ji si).mp miss
  exact ⟨fun e => nz (by rw [e,zero_smul]),fun e => nz (by rw [e,smul_zero])⟩

private theorem point {f : V →ₗ[ℚ] X} {p q : V} (p0 : p ≠ 0) (e : f p = 0)
    (hq : Pure (f q) i) (ik : i ≠ k) (v : V) : f v k = 0 := by
  have ne : ¬Along p q := fun dep => hq.nz (dep.kill e)
  obtain ⟨a,b,rfl⟩ := plane p0 ne v
  rw [map_add,map_smul,map_smul,e,smul_zero,zero_add,Pi.smul_apply,hq.off ik,smul_zero]

theorem Exact.atCorner (h : d.Exact) (fi : d.Free i) (ji : j ≠ i)
    (wi : d.Wide i) (wj : d.Wide j) (e : d.r j (d.b i) = 0) :
    d.r i (d.B j (d.b i)) ≠ 0 ∧ ∀ k, i ≠ k → d.Acts k := by
  have eq : d.G j (d.b i) = d.B j (d.b i) := by rw [flag,e,zero_smul,add_zero]
  have yes := (h.head i j).yes i
  have own := (h.head i j).own
  rw [eq] at yes own
  have m := (h.wrong j i ji).mark i
  have a := (h.wrong j i ji).kept i
  have inj : Injective ((d.A i).comp (d.A j)) := wi.comp wj
  have xp : d.x ≠ 0 := live (h.alive i)
  have yp : d.Y i ≠ 0 := nonzero (h.flagWide i) xp
  have nz : d.r i (d.B j (d.b i)) ≠ 0 := by
    intro no
    rw [d.flag,no,zero_smul,add_zero] at m
    exact own.nz (vanish (nonzero inj (h.alive i)) (fun t => fi (t.pull inj)) a m _)
  refine ⟨nz,?_⟩
  rintro k ik ⟨p,hp⟩
  have l := point (nonzero inj (h.alive i)) a own ik p
  have r := point (nonzero inj yp) m yes ik p
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,l,zero_add] at r
  exact smul_ne_zero nz hp.on r

end Reader
namespace Reader

variable {d : Reader} {P : EndV} {z : W}

/- With an active thin target the other two images coincide.
   If precisely one of those two is wide, the first marked
   letter of a three-letter test must act on this common line. -/
theorem Exact.thinTwo (h : d.Exact) (ak : d.Acts k) (sk : ¬d.Wide k)
    (wi : d.Wide i) (sj : ¬d.Wide j)
    (ik : i ≠ k) (jk : j ≠ k) (ij : i ≠ j) : False := by
  have off : ¬d.Acts j := fun aj => h.notTwo aj ak jk sj sk
  have dep := h.same ak sk ik jk
  have eig := h.hold ak sk ik j
  have offFlag : ¬Along (d.H j (d.E k)) (d.E j) := by
    intro e
    have line := e.trans (dep.symm (h.alive j))
    exact h.pair sk sj jk.symm
      (((line.trans eig).pull (h.flagWide j)).trans dep)
  have noFlag : ¬Along (d.H k (d.E j)) (d.E k) := by
    intro e
    exact h.pair sj sk jk ((h.hold ak sk jk k).trans e)
  have silent := h.still (h.free ak jk) off sj (h.free ak jk) ij wi
  by_cases ai : d.Acts i
  · have nz := (h.spark ai wi ij.symm ik.symm offFlag).1
    have zero := (h.offset ai wi ij.symm ij.symm).mpr
      ((h.hold ak sk jk j).symm (h.flags j j))
    have second : d.D j d.U (d.A i (d.E j)) = 0 :=
      Classical.byContradiction fun n => smul_ne_zero nz n zero
    have diff : ¬Along (d.E j) (d.A i (d.E j)) := by
      intro rel
      exact h.block ak sk ik wi ((dep.trans rel).trans ((dep.symm (h.alive j)).map _))
    exact (h.spark ai wi ik.symm ij.symm noFlag).2
      (vanish (h.alive j) diff silent second _)
  have live := (h.signal (h.free ak jk) ak ik wi).2
  have nz : d.D j d.U (d.A i (d.E i)) ≠ 0 := by
    intro e
    exact live (vanish (h.alive i) (h.block ak sk ik wi)
      ((dep.symm (h.alive j)).kill silent) e _)
  have nz' : d.D j d.U (d.A i (d.E j)) ≠ 0 :=
    ((dep.symm (h.alive j)).map _).move nz
  have e : d.r j (d.b i) = 0 :=
    Classical.byContradiction fun n =>
      smul_ne_zero n nz' (h.inactive (h.free ak jk) ai j d.x)
  have mark := (h.head i j).own
  rw [d.flag,e,zero_smul,add_zero] at mark
  have nj : d.A j (d.E i) ≠ 0 := dep.move (h.twiceLive j)
  have cmp := ((thin sj nj d.x).trans (dep.symm (h.alive j))).trans eig
  exact mark.nz ((cmp.map (d.A i)).kill ((h.wrong j i ij.symm).kept i))

theorem Exact.singleWide (h : d.Exact) (wi : d.Wide i)
    (sj : ¬d.Wide j) (sk : ¬d.Wide k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ai : d.Acts i) (aj : ¬d.Acts j) (ak : ¬d.Acts k) : False := by
  have dep (s : K) (si : s ≠ i) : Along (d.H j (d.E s)) (d.E j) := by
    by_contra miss
    have f := h.free ai si
    exact (h.spark ai wi ij.symm si miss).2 (vanish (h.alive j) (h.pair sj sk jk)
      (h.still f aj sj (h.free ai ij.symm) ij wi)
      (h.still f ak sk (h.free ai ik.symm) ik wi) _)
  exact h.pair sj sk jk
    (((dep j ij.symm).trans ((dep k ik.symm).symm (h.alive j))).pull (h.flagWide j))

theorem Exact.thinAlone (h : d.Exact) (ak : d.Acts k)
    (wi : d.Wide i) (wj : d.Wide j)
    (ik : i ≠ k) (jk : j ≠ k) (ij : i ≠ j)
    (ai : ¬d.Acts i) (aj : ¬d.Acts j) : False := by
  have f := h.free ak ik
  have nz := (h.signal f ak jk wj).2
  have off := h.noChange f ai wi wj nz
  exact aj ((h.atCorner f ij.symm wi wj off).2 j ij)

end Reader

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

namespace Reader
variable (d : Reader)

def obs : W →ₗ[ℚ] (K → V →ₗ[ℚ] d.Zq) :=
  LinearMap.pi (fun s => d.D s)

def Mid (i : K) := d.B i (d.b i)
def Mix (i j : K) := d.B i (d.b j)

variable {d} {v z : W} {p q : V}

theorem seen (nz : d.D s z p ≠ 0) : d.obs z ≠ 0 := by
  intro e
  exact nz (by change d.obs z s p = 0; rw [e]; rfl)

theorem lost (h : Along (d.obs z) (d.obs v)) (zero : d.D s z p = 0) :
    d.D s v p = 0 := by
  obtain ⟨r,e⟩ := h
  change d.obs v s p = 0
  rw [e,Pi.smul_apply,LinearMap.smul_apply]
  exact (congrArg (fun t => r • t) zero).trans (smul_zero r)

theorem Exact.invisible (h : d.Exact) (free : ∀ s, d.Free s) (ij : i ≠ j)
    (wi : d.Wide i) (wj : d.Wide j) : d.obs (d.Mix i j) = 0 := by
  funext s
  apply LinearMap.ext
  intro p
  obtain ⟨z,rfl⟩ := cover (f := (d.A j).comp (d.A i)) (wj.comp wi) p
  exact (h.wrong i j ij).zero h (free s) z

theorem Exact.viewLive (h : d.Exact) (ai : d.Acts i) (s : K) :
    d.view (d.Mix s i) (d.A i (d.Y s)) ≠ 0 := (h.one i).on ai s

theorem Exact.viewZero (h : d.Exact) (si : s ≠ i) :
    d.view (d.Mix s i) (d.A i (d.E s)) = 0 := (h.one i).off si

theorem Exact.test (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (si : s ≠ i) (p : V) :
    d.view (d.Mix s i) (d.A i p) = 0 ↔ Along (d.E s) p :=
  ⟨fun e => (kernel (h.viewLive ai s) (nonzero wi (h.alive s))
    (h.viewZero si) e).pull wi,fun dep => (dep.map _).kill (h.viewZero si)⟩


theorem Exact.twoTests (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (aj : d.Acts j) (ij : i ≠ j) (li : l ≠ i) (wl : d.Wide l) :
    ∃ z, ¬Along (d.obs (d.b i)) (d.obs z) := by
  by_contra! all
  have dep := kernel ((h.twice i).on ai j) (nonzero wi (nonzero wi (h.alive j)))
    ((h.twice i).off ij.symm) (lost (all (d.Mid i)) ((h.one i).off ij.symm))
  have own : Along (d.A i (d.E j)) (d.E j) := dep.pull wi
  have flagLine := kernel (h.signal (h.free ai ij.symm) ai li wl).2
    (nonzero wi (h.flags l j)) (h.signalOff ai li wl ij.symm)
    (lost (all d.U) ((h.one i).off ij.symm))
  have rel : Along (d.H l (d.E j)) (d.E j) := flagLine.pull wi
  have live := (d.response (h.first j l)).mpr aj
  exact live (lost (all (d.G l d.y))
    ((own.trans (rel.symm (h.alive j))).kill ((h.one i).off ij.symm)))

theorem Exact.sameAny (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (aj : d.Acts j) (ij : i ≠ j) (li : l ≠ i) (wl : d.Wide l)
    {a b : W} (na : a ≠ 0) (nb : ¬ Along a b)
    (oa : d.obs a = 0) (ob : d.obs b = 0) (ov : d.obs v = 0) :
    ∃ r s : ℚ, v = r • a + s • b := by
  obtain ⟨z,nz⟩ := h.twoTests ai wi aj ij li wl
  have fresh := seen ((h.one i).on ai i)
  obtain ⟨r,s,l,m,e⟩ := spanFour (f := LinearMap.id) na nb oa ob fresh nz v
  have test := congrArg d.obs e
  simp only [map_add,map_smul,oa,ob,ov,smul_zero,zero_add] at test
  obtain ⟨u,t⟩ := splitZero fresh nz test.symm
  exact ⟨r,s,by rw [e,u,t,zero_smul,zero_smul,add_zero,add_zero]⟩

theorem sameObsAny {w : W} (fresh : d.obs w ≠ 0)
    {a b : W} (na : d.view a ≠ 0) (nb : ¬ Along (d.view a) (d.view b))
    (oa : d.obs a = 0) (ob : d.obs b = 0)
    (n : d.D s w p = 0) (yes : d.D s z p ≠ 0) (van : d.D s v p = 0) :
    Along (d.obs w) (d.obs v) := by
  have miss : ¬Along (d.obs w) (d.obs z) := fun dep => yes (lost dep n)
  obtain ⟨r,t,l,m,e⟩ := spanFour na nb oa ob fresh miss v
  have test := congrArg d.obs e
  simp only [map_add,map_smul,oa,ob,smul_zero,zero_add] at test
  have atP := congrArg (fun w : K → V →ₗ[ℚ] d.Zq => w s p) test
  change d.D s v p = (l • d.D s w + m • d.D s z) p at atP
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,n,smul_zero,
    zero_add,van] at atP
  have zero : m = 0 := Classical.byContradiction fun t => smul_ne_zero t yes atP.symm
  exact ⟨l,by rw [test,zero,zero_smul,add_zero]⟩

end Reader
namespace Reader

variable {d : Reader} {P : EndV} {z : W}

theorem Exact.notParallel (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (wj : d.Wide j) (_wk : d.Wide k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ak : d.Acts k) (same : Along (d.E j) (d.E k)) : False := by
  have free := h.freeAll ai ak ik
  have p := nonzero wi (h.flags j j)
  have noK := h.signalOff ai ij.symm wj ik.symm
  have noJ := h.signalOff ai ij.symm wj ij.symm
  have dep := kernel (h.signal (free j) ai ij.symm wj).2 p noJ
    (h.signalOff ak ik wi jk)
  have transfer := ((same.symm (h.alive k)).map (d.H j)).map (d.A i)
  exact h.signalOwn (free k) ak ik wi (((transfer.trans dep).trans ((same.map (d.H i)).map _)).kill noK)

theorem Exact.faded (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (wj : d.Wide j) (off : ¬d.Acts j)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have fj := h.free ai ij.symm
  have nz := (h.signal fj ai ij.symm wj).2
  have e := h.noChange fj off wj wi nz
  obtain ⟨hit,other⟩ := h.atCorner fj ij wj wi e
  have ak := other k jk
  have free := h.freeAll ai ak ik
  have eye : d.obs (d.b j) = 0 := by
    funext s
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := cover wj v
    exact (h.one j).zero h (free s) off p
  have quiet : d.view (d.Mix i j) = 0 :=
    congrArg (fun t : K → V →ₗ[ℚ] d.Zq => t i) eye
  have diff : ¬Along (d.b j) (d.Mix i j) :=
    fun dep => hit (dep.kill (h.noChange fj off wj wj nz))
  have bLive : d.b j ≠ 0 := by
    intro t
    exact (h.single j).nz (by rw [t,map_zero];rfl)
  have no {v : W} (ov : d.obs v = 0) : d.view v (d.E j) = 0 := by
    obtain ⟨r,s,rv⟩ := h.sameAny ai wi ak ik ij.symm wj bLive diff eye
      (h.invisible free ij wi wj) ov
    have d0 : d.view (d.b j) (d.E j) = 0 :=
      Classical.byContradiction fun n => off ((d.response (h.single j)).mp n)
    rw [rv,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,quiet,d0,LinearMap.zero_apply,smul_zero,smul_zero,add_zero]
  have line {m : K} (mi : m ≠ i) (wm : d.Wide m) :
      Along (d.E j) (d.A i (d.E m)) :=
    kernel (h.viewLive ai m) (h.alive j) (no (h.invisible free mi wm wi)) (h.viewZero mi)
  have fixed := line ij.symm wj
  by_cases wk : d.Wide k
  · have cmp := (fixed.symm (nonzero wi (h.alive j))).trans (line ik.symm wk)
    exact h.notParallel ai wi wj wk ij ik jk ak (cmp.pull wi)
  have same := h.same ak wk ik jk
  exact h.block ak wk ik wi ((same.trans fixed).trans ((same.symm (h.alive j)).map _))

theorem Exact.inactiveThin (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (ak : d.Acts k) (wk : d.Wide k) (sj : ¬d.Wide j) (off : ¬d.Acts j)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have free := h.freeAll ai ak ik
  have still (l : K) := h.still (free l) off sj (free j) ij wi
  have dep (l : K) (li : l ≠ i) : Along (d.E j) (d.A i (d.H k (d.E l))) :=
    kernel (h.signal (free l) ai ik.symm wk).2 (h.alive j) (still l)
      (h.signalOff ai ik.symm wk li)
  have rel := ((dep j ij.symm).symm (nonzero wi (h.flags k j))).trans (dep k ik.symm)
  have aligned := (rel.pull wi).pull (h.flagWide k)
  have test := kernel (h.signal (free j) ai ik.symm wk).2 (h.alive j)
    (still j) (h.signalOff ak ik wi jk)
  exact h.signalOwn (free k) ak ik wi
    (((test.trans ((aligned.map (d.H i)).map (d.A k)))).kill (still k))

end Reader

theorem projective {f g : EndV} {p q r : V} (inj : Injective f)
    (np : p ≠ 0) (pq : ¬Along p q) (pr : ¬Along p r) (qr : ¬Along q r)
    (hp : Along (f p) (g p)) (hq : Along (f q) (g q))
    (hr : Along (f r) (g r)) (z : V) : Along (f z) (g z) := by
  obtain ⟨a,b,rfl⟩ := plane np pq r
  have na : a ≠ 0 := by
    intro e
    exact qr ⟨b,by rw [e,zero_smul,zero_add]⟩
  have nb : b ≠ 0 := by
    intro e
    exact pr ⟨a,by rw [e,zero_smul,add_zero]⟩
  obtain ⟨c,hc⟩ := hp
  obtain ⟨d,hd⟩ := hq
  obtain ⟨t,ht⟩ := hr
  rw [map_add,map_smul,map_smul,hc,hd,map_add,map_smul,map_smul,smul_add] at ht
  have eq : (a*c-t*a) • f p + (b*d-t*b) • f q = 0 := by
    rw [sub_smul,sub_smul,mul_smul,mul_smul,mul_smul,mul_smul,
      sub_add_sub_comm,ht,sub_self]
  obtain ⟨u,v⟩ := splitZero (nonzero inj np) (fun dep => pq (dep.pull inj)) eq
  have ec : c = t := mul_left_cancel₀ na (by rw [sub_eq_zero.mp u,mul_comm])
  have ed : d = t := mul_left_cancel₀ nb (by rw [sub_eq_zero.mp v,mul_comm])
  obtain ⟨x,y,rfl⟩ := plane np pq z
  exact ⟨t,by rw [map_add,map_smul,map_smul,hc,hd,ec,ed,map_add,map_smul,map_smul,
    smul_add,smul_comm x,smul_comm y]⟩

namespace Reader

structure Bright (d : Reader) : Prop extends d.Exact where
  basic : d.Simple
  active : ∀ i, d.Acts i
  wide : ∀ i, d.Wide i

namespace Bright
variable {d : Reader}

theorem free (h : d.Bright) (s : K) : d.Free s :=
  h.toExact.freeAll (h.active 0) (h.active 1) (by decide) s

theorem distinct (h : d.Bright) (jk : j ≠ k) : ¬Along (d.E j) (d.E k) := by
  obtain ⟨i,ji,ki⟩ := last j k
  exact h.toExact.notParallel (h.active i) (h.wide i) (h.wide j) (h.wide k)
    ji.symm ki.symm jk (h.active k)

theorem oneFlag (h : d.Bright) (s l : K) : Along (d.H s (d.E s)) (d.H l (d.E s)) := by
  obtain ⟨i,si,li⟩ := last s l
  have a := h.toExact.signalOff (h.active i) si (h.wide s) si
  have b := h.toExact.signalOff (h.active i) li (h.wide l) si
  have nz := (h.toExact.signal (h.free s) (h.active i) li (h.wide l)).2
  exact (kernel nz (nonzero (h.wide i) (h.flags s s)) a b).pull (h.wide i)

theorem common (h : d.Bright) (l s : K) (z : V) : Along (d.H l z) (d.H s z) := by
  have dep (i : K) := ((h.oneFlag i l).symm (h.flags l i)).trans (h.oneFlag i s)
  exact projective (h.flagWide l) (h.alive 0) (h.distinct (by decide : (0 : K) ≠ 1))
    (h.distinct (by decide)) (h.distinct (by decide)) (dep 0) (dep 1) (dep 2) z

theorem fresh (h : d.Bright) (i : K) : d.obs (d.Mid i) ≠ 0 :=
  seen ((h.twice i).on (h.active i) i)

theorem difference (h : d.Bright) (it : i ≠ 2) (jt : j ≠ 2) (k : K) :
    d.obs (d.Mix i k) - d.obs (d.Mix j k) =
      d.q i (d.b k) • d.obs (d.c i) - d.q j (d.b k) • d.obs (d.c j) := by
  rw [Mix,Mix,h.basic i it _,h.basic j jt _,map_add,map_smul,
    map_add,map_smul,add_sub_add_left_eq_sub]

theorem sameMiddle (h : d.Bright) (ij : i ≠ j) (it : i ≠ 2) (jt : j ≠ 2) :
    Along (d.obs (d.Mid i)) (d.obs (d.Mid j)) := by
  have silent {m l : K} (ml : m ≠ l) := h.toExact.invisible h.free ml (h.wide m) (h.wide l)
  have a := h.difference it jt i
  have b := h.difference jt it j
  rw [silent ij.symm,sub_zero] at a
  rw [silent ij,sub_zero] at b
  change d.obs (d.Mid i) = _ at a
  change d.obs (d.Mid j) = _ at b
  by_cases z : d.obs (d.c i) = 0
  · have l : Along (d.obs (d.c j)) (d.obs (d.Mid i)) :=
      ⟨-d.q j (d.b i),by rw [a,z,smul_zero,zero_sub,neg_smul]⟩
    exact (l.symm (h.fresh i)).trans ⟨d.q j (d.b j),by rw [b,z,smul_zero,sub_zero]⟩
  by_cases dep : Along (d.obs (d.c i)) (d.obs (d.c j))
  · obtain ⟨r,t⟩ := dep
    have l : Along (d.obs (d.c i)) (d.obs (d.Mid i)) :=
      ⟨d.q i (d.b i)-d.q j (d.b i)*r,by rw [a,t,sub_smul,mul_smul]⟩
    exact (l.symm (h.fresh i)).trans
      ⟨d.q j (d.b j)*r-d.q i (d.b j),by rw [b,t,sub_smul,mul_smul]⟩
  obtain ⟨k,ik,jk⟩ := last i j
  have e := (h.difference it jt k).symm
  rw [silent ik,silent jk,sub_zero,sub_eq_add_neg,← neg_smul (d.q j (d.b k)) (d.obs (d.c j))] at e
  obtain ⟨ei,ej⟩ := splitZero z dep e
  have eq : d.Mix i k = d.Mix j k := by
    rw [Mix,Mix,h.basic i it _,h.basic j jt _,ei,neg_eq_zero.mp ej,zero_smul,zero_smul]
  have zero := h.toExact.viewZero ik
  rw [eq] at zero
  exact (h.distinct ij.symm ((h.toExact.test (h.active k) (h.wide k) jk _).mp zero)).elim

end Bright
end Reader

namespace Reader.Bright
variable {d : Reader}

theorem rightFlag (_h : d.Bright) (i j : K) (z : V) :
    d.D s (d.B i (d.G j d.y)) z =
      d.D s (d.Mix i j) z + d.r j d.y • d.D s (d.B i d.U) z := by
  rw [d.flag,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rfl

theorem stable (h : d.Bright) (si : s ≠ i) (l : K) :
    Along (d.A i (d.A i (d.E s))) (d.H l (d.A i (d.E s))) := by
  have act := h.active i
  have hit := (h.twice i).on act s
  have dead := (h.twice i).off si
  have ni := h.wide i
  apply kernel hit (nonzero ni (nonzero ni (h.alive s))) dead
  obtain ⟨j,ij,_⟩ := last i i
  have silent := h.toExact.invisible h.free ij ni (h.wide j)
  have no (z : V) : d.D s (d.Mix i j) z = 0 := by
    change d.obs (d.Mix i j) s z = 0
    rw [silent]; rfl
  have yes := (h.tail i j).on act s
  rw [h.rightFlag,no,zero_add] at yes
  have nz : d.r j d.y ≠ 0 := fun e => yes (by rw [e,zero_smul])
  have off := (h.tail i j).off si
  rw [LinearMap.comp_apply,h.rightFlag,no,zero_add] at off
  have stop : d.D s (d.B i d.U) (d.H j (d.A i (d.E s))) = 0 :=
    Classical.byContradiction fun n => smul_ne_zero nz n off
  have test := (h.tail i i).off si
  rw [LinearMap.comp_apply,h.rightFlag,(h.common j i _).kill stop,smul_zero,add_zero] at test
  exact (h.common i l _).kill test

theorem agree (h : d.Bright) (si : s ≠ i) (sj : s ≠ j) (it : i ≠ 2) (jt : j ≠ 2) :
    Along (d.A i (d.E s)) (d.A j (d.E s)) := by
  by_cases e : i = j
  · subst j
    exact Along.refl _
  have zi := (h.twice i).off si
  have zj := (h.twice j).off sj
  have ni := nonzero (h.wide i) (h.alive s)
  have nj := nonzero (h.wide j) (h.alive s)
  have kill := lost (h.sameMiddle (Ne.symm e) jt it) zj
  have dep := kernel ((h.twice i).on (h.active i) s) (nonzero (h.wide i) ni) zi kill
  have first := (h.stable si i).symm (nonzero (h.flagWide i) ni)
  exact ((first.trans dep).trans (h.stable sj i)).pull (h.flagWide i)

theorem agreeMarked (h : d.Bright) (si : s ≠ i) (sj : s ≠ j) (l : K) :
    Along (d.A i (d.H l (d.E s))) (d.A j (d.H l (d.E s))) := by
  have a := (h.toExact.signal (h.free s) (h.active i) si (h.wide s)).2
  have z (m : K) (sm : s ≠ m) : d.D s d.U (d.A m (d.H l (d.E s))) = 0 :=
    ((h.common s l _).map _).kill (h.toExact.signalOff (h.active m) sm (h.wide s) sm)
  exact kernel a (nonzero (h.wide i) (h.flags l s)) (z i si) (z j sj)

theorem sharedAction (h : d.Bright) (si : s ≠ i) (sj : s ≠ j) (l : K)
    (it : i ≠ 2) (jt : j ≠ 2) :
    Along (d.A i (d.A i (d.E s))) (d.A j (d.A i (d.E s))) := by
  have t := h.agree si sj it jt
  have rev := (h.stable sj l).symm
    (nonzero (h.flagWide l) (nonzero (h.wide j) (h.alive s)))
  exact (((h.stable si l).trans (t.map _)).trans rev).trans
    ((t.symm (nonzero (h.wide j) (h.alive s))).map _)

theorem moved (h : d.Bright) (si : s ≠ i) : ¬ Along (d.E s) (d.A i (d.E s)) := by
  intro dep
  have rev := dep.symm (nonzero (h.wide i) (h.alive s))
  have stay := ((dep.trans (dep.map (d.A i))).trans (h.stable si i)).trans (rev.map _)
  have old := (rev.trans stay).kill ((h.one i).off si)
  have flag := (h.toExact.signalOff (h.active i) si (h.wide s) si)
  have step := ((h.common i s _).symm (h.flags s s)).trans (stay.symm (h.flags i s))
  have now := ((step.map (d.A i)).trans (rev.trans stay)).kill flag
  have live := (d.response (h.first s i)).mpr (h.active s)
  change d.D s (d.G i d.y) (d.H i (d.E s)) ≠ 0 at live
  rw [d.flag,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,now,smul_zero,add_zero] at live
  exact live old


theorem unique (h : d.Bright) (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j)
    (l : K) (same : Along (d.A i (d.E s)) (d.H l (d.E s))) :
    Along (d.E s) (d.A i (d.E j)) := by
  by_contra miss
  have act := projective (h.wide i) (h.alive s) (h.moved si) miss
    (fun dep => h.distinct sj (dep.pull (h.wide i))) same
    (h.stable si l) (h.stable ij.symm l) d.x
  have dep : Along (d.E i) (d.Y i) := act.trans (h.common l i d.x)
  exact h.free i dep

theorem compare (h : d.Bright) {w v z : W} {p : V} (nz : d.obs w ≠ 0)
    (zero : d.D s w p = 0) (van : d.D s v p = 0) (test : d.D s z p ≠ 0) :
    Along (d.obs w) (d.obs v) := by
  have n : d.view (d.Mix 1 0) ≠ 0 :=
    fun e => h.toExact.viewLive (h.active 0) 1 (by rw [e]; rfl)
  have diff : ¬ Along (d.view (d.Mix 1 0)) (d.view (d.Mix 2 0)) := by
    rintro ⟨r,e⟩
    have kill : d.view (d.Mix 2 0) (d.A 0 (d.E 1)) = 0 := by
      rw [e,LinearMap.smul_apply,h.toExact.viewZero (by decide : (1 : K) ≠ 0),smul_zero]
    exact h.distinct (by decide : (2 : K) ≠ 1)
      ((h.toExact.test (h.active 0) (h.wide 0) (by decide : (2 : K) ≠ 0) _).mp kill)
  exact sameObsAny nz n diff (h.toExact.invisible h.free (by decide) (h.wide 1) (h.wide 0))
    (h.toExact.invisible h.free (by decide) (h.wide 2) (h.wide 0)) zero test van

theorem marked (h : d.Bright) (si : s ≠ i) (l : K) :
    d.D s d.U (d.A i (d.H l (d.E s))) = 0 :=
  ((h.common s l _).map _).kill (h.toExact.signalOff (h.active i) si (h.wide s) si)

theorem input (h : d.Bright) (si : s ≠ i)
    (eq : Along (d.obs (d.Mid i)) (d.obs d.U)) (l : K) :
    Along (d.A i (d.E s)) (d.H l (d.E s)) := by
  have nz := (h.toExact.signal (h.free s) (h.active i) si (h.wide s)).2
  exact (kernel nz (nonzero (h.wide i) (nonzero (h.wide i) (h.alive s)))
    (lost eq ((h.twice i).off si)) (h.marked si l)).pull (h.wide i)

theorem collision (h : d.Bright) (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j)
    (eq : Along (d.obs (d.Mid i)) (d.obs d.U)) (l : K) :
    Along (d.E j) (d.H l (d.E s)) :=
  (h.unique ij.symm sj.symm si.symm l (h.input ij.symm eq l)).trans (h.input si eq l)

theorem hinge (h : d.Bright) (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j)
    (it : i ≠ 2) (jt : j ≠ 2) (l : K) : Along (d.E s) (d.H l (d.E s)) := by
  by_contra miss
  by_cases same : Along (d.A i (d.E s)) (d.H l (d.E s))
  · have off := (same.map (d.A i)).symm (nonzero (h.wide i) (h.flags l s))
    have test : d.D s (d.b i) (d.A i (d.A i (d.E s))) ≠ 0 := by
      intro e
      exact h.moved si ((kernel ((h.one i).on (h.active i) s)
        (nonzero (h.wide i) (h.alive s)) ((h.one i).off si) e).pull (h.wide i))
    have a := h.compare (h.fresh i) ((h.twice i).off si) (off.kill (h.marked si l)) test
    have b := (h.sameMiddle ij.symm jt it).trans a
    exact h.distinct ij ((h.collision sj si ij.symm b l).trans
      ((h.collision si sj ij a l).symm (h.flags l s)))
  have maps := projective (h.wide i) (h.alive s) (h.moved si) miss same
    (h.agree si sj it jt) (h.sharedAction si sj l it jt) (h.agreeMarked si sj l) d.x
  exact h.distinct ij maps

theorem propagate (h : d.Bright) (si : s ≠ i) (ji : j ≠ i) (l : K)
    (stay : Along (d.E s) (d.H l (d.E s))) : Along (d.E j) (d.H l (d.E j)) := by
  have off := (stay.map (d.A i)).symm (nonzero (h.wide i) (h.flags l s))
  have test : d.D s (d.Mid i) (d.A i (d.E s)) ≠ 0 := by
    intro e
    exact h.moved si ((kernel ((h.twice i).on (h.active i) s)
      (nonzero (h.wide i) (h.alive s)) e ((h.twice i).off si)).pull (h.wide i))
  have a := h.compare (seen ((h.one i).on (h.active i) i))
    ((h.one i).off si) (off.kill (h.marked si l)) test
  have nz := (h.toExact.signal (h.free j) (h.active i) ji (h.wide j)).2
  exact (kernel nz (nonzero (h.wide i) (h.alive j))
    (lost a ((h.one i).off ji)) (h.marked ji l)).pull (h.wide i)

theorem impossible (h : d.Bright) : False := by
  let f : EndV := LinearMap.id
  have idInj : Injective f := fun _ _ z => z
  have stay := h.hinge (by decide : (2 : K) ≠ 0) (by decide : (2 : K) ≠ 1)
    (by decide) (by decide) (by decide) 0
  have scalar (v : V) : Along v (d.H 0 v) :=
    projective idInj (h.alive 0) (h.distinct (by decide : (0 : K) ≠ 1))
      (h.distinct (by decide)) (h.distinct (by decide))
      (h.propagate (by decide : (2 : K) ≠ 1) (by decide) 0 stay)
      (h.propagate (by decide : (2 : K) ≠ 0) (by decide) 0 stay) stay v
  have n := nonzero (h.wide 1) (h.alive 0)
  have pair := (h.stable (by decide : (0 : K) ≠ 1) 0).trans
    ((scalar _).symm (nonzero (h.flagWide 0) n))
  exact h.moved (by decide : (0 : K) ≠ 1)
    ((pair.pull (h.wide 1)).symm (h.alive 0))

end Reader.Bright

namespace Reader

structure Fork (d : Reader) (i j k : K) : Prop extends d.Exact where
  wi : d.Wide i
  wj : d.Wide j
  sk : ¬d.Wide k
  ai : d.Acts i
  aj : d.Acts j
  ak : d.Acts k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Fork
variable {d : Reader}

theorem flip (h : d.Fork i j k) : d.Fork j i k :=
  ⟨h.toExact,h.wj,h.wi,h.sk,h.aj,h.ai,h.ak,h.ij.symm,h.jk,h.ik⟩

theorem free (h : d.Fork i j k) (s : K) : d.Free s :=
  h.toExact.freeAll h.ai h.aj h.ij s

theorem equal (h : d.Fork i j k) : Along (d.E i) (d.E j) :=
  h.toExact.same h.ak h.sk h.ik h.jk

theorem fix (h : d.Fork i j k) (l : K) : Along (d.E i) (d.H l (d.E i)) :=
  h.toExact.hold h.ak h.sk h.ik l

theorem block (h : d.Fork i j k) : ¬Along (d.E i) (d.A i (d.E i)) :=
  h.toExact.block h.ak h.sk h.ik h.wi

theorem liveLeft (h : d.Fork i j k) :
    d.D i d.U (d.A i (d.E i)) ≠ 0 :=
  ((h.fix j).map _).move (h.toExact.signalOwn (h.free i) h.ai h.ij.symm h.wj)

theorem killLeft (h : d.Fork i j k) :
    d.D j d.U (d.A i (d.E j)) = 0 :=
  (((h.flip.fix j).symm (h.flags j j)).map _).kill
    (h.toExact.signalOff h.ai h.ij.symm h.wj h.ij.symm)

theorem liveThird (h : d.Fork i j k) (s : K) : d.D s d.U (d.E k) ≠ 0 :=
  (thin h.sk (h.alive k) _).move (h.toExact.signal (h.free s) h.ak h.ik h.wi).2

theorem separated (h : d.Fork i j k) :
    ¬Along (d.A i (d.E j)) (d.A j (d.E i)) := by
  intro line
  exact h.flip.liveLeft ((line.trans (h.equal.map _)).kill h.killLeft)

theorem pairFresh (h : d.Fork i j k) :
    ¬Along (d.view (d.Mix j i)) (d.view (d.Mix i j)) := by
  intro dep
  have zero := h.toExact.viewZero h.ij.symm
  have test : d.view (d.Mix i j) (d.A i (d.E j)) = 0 := by
    obtain ⟨r,e⟩ := dep
    rw [e,LinearMap.smul_apply,zero,smul_zero]
  exact h.separated (kernel (h.toExact.viewLive h.aj i) (nonzero h.wi (h.alive j))
    test (h.toExact.viewZero h.ij))

theorem second (h : d.Fork i j k) :
    d.D j (d.Mid i) (d.A i (d.E j)) ≠ 0 := by
  intro e
  have rel := kernel ((h.twice i).on h.ai j) (nonzero h.wi (h.alive j))
    e ((h.twice i).off h.ij.symm)
  exact h.block ((h.equal.trans (rel.pull h.wi)).trans (h.flip.equal.map _))

theorem reduce (h : d.Fork i j k) {z : W}
    (no : d.D j z (d.A i (d.E j)) = 0) : Along (d.obs (d.b i)) (d.obs z) :=
  sameObsAny (seen ((h.one i).on h.ai i)) (a := d.Mix j i) (fun e => h.toExact.viewLive h.ai j (by rw [e]; rfl))
    h.pairFresh (h.toExact.invisible h.free h.ij.symm h.wj h.wi)
    (h.toExact.invisible h.free h.ij h.wi h.wj)
    ((h.one i).off h.ij.symm) h.second no

end Fork
end Reader

namespace Reader.Fork
variable {d : Reader}

theorem leader (h : d.Fork i j k) : Along (d.obs d.U) (d.obs (d.b i)) :=
  (h.reduce h.killLeft).symm (seen h.liveLeft)

theorem thirdKill (h : d.Fork i j k) :
    d.D k d.U (d.A i (d.E k)) = 0 :=
  lost (h.reduce h.killLeft) ((h.one i).off h.ik.symm)

theorem sameThird (h : d.Fork i j k) :
    Along (d.A i (d.E k)) (d.A j (d.E k)) :=
  kernel (h.liveThird k) (nonzero h.wi (h.alive k)) h.thirdKill h.flip.thirdKill

theorem heldThird (h : d.Fork i j k) : Along (d.E k) (d.H j (d.E k)) :=
  (kernel (h.liveThird k) (nonzero h.wi (h.alive k)) h.thirdKill
    (h.toExact.signalOff h.ai h.ij.symm h.wj h.ik.symm)).pull h.wi

theorem diffuse (h : d.Fork i j k) :
    d.D j d.U (d.A i (d.E k)) ≠ 0 := by
  intro e
  have dep := (kernel (h.liveThird j) (nonzero h.wi (h.alive j))
    h.killLeft e).pull h.wi
  exact h.twiceLive k (dep.kill (h.toExact.hidden h.ak h.sk h.jk))

theorem unseen (h : d.Fork i j k) : d.obs (d.Mix k i) = 0 := by
  have kill (s : K) : d.D s (d.Mix k i) (d.A i (d.E k)) = 0 :=
    (h.wrong k i h.ik.symm).zero h.toExact (h.free s) d.x
  have ek : d.D k (d.b i) (d.A i (d.E k)) = 0 := (h.one i).off h.ik.symm
  have alive : d.D k (d.Mid i) (d.A i (d.E k)) ≠ 0 := by
    intro e
    have dep := (kernel ((h.twice i).on h.ai k) (nonzero h.wi (h.alive k))
      e ((h.twice i).off h.ik.symm)).pull h.wi
    exact h.liveThird k ((dep.symm (nonzero h.wi (h.alive k))).kill h.thirdKill)
  have link := sameObsAny (seen ((h.one i).on h.ai i)) (a := d.Mix j i)
    (fun e => h.toExact.viewLive h.ai j (by rw [e]; rfl))
    h.pairFresh (h.toExact.invisible h.free h.ij.symm h.wj h.wi)
    (h.toExact.invisible h.free h.ij h.wi h.wj) ek alive (kill k)
  by_contra nz
  have rev := (h.leader.trans link).symm nz
  exact h.diffuse (lost rev (kill j))

theorem distinctTest (h : d.Fork i j k) : d.Mix j i ≠ d.Mix k i := by
  intro eq
  have z := h.toExact.viewZero h.ik.symm
  rw [← eq] at z
  have dep := (h.toExact.test h.ai h.wi h.ij.symm _).mp z
  exact h.twiceLive k (dep.kill (h.toExact.hidden h.ak h.sk h.jk))

end Reader.Fork
namespace Reader.Fork
variable {d : Reader}

theorem brightMid (h : d.Fork i j k) : d.obs (d.Mid i) ≠ 0 :=
  seen ((h.twice i).on h.ai i)

theorem rightWitness (h : d.Fork i j k) {p : V} (np : p ≠ 0) :
    ∃ z, d.D k z p ≠ 0 := by
  by_contra! e
  have dep := kernel (h.liveThird k) np (e d.U) h.thirdKill
  have next := kernel ((h.twice i).on h.ai k) np (e (d.Mid i))
    ((h.twice i).off h.ik.symm)
  have link := (dep.symm (nonzero h.wi (h.alive k))).trans next
  exact h.liveThird k (((link.pull h.wi).symm (nonzero h.wi (h.alive k))).kill h.thirdKill)

theorem oneKernel (h : d.Fork i j k) {z v : W} {p : V} (np : p ≠ 0)
    (nz : d.obs z ≠ 0) (a : d.D k z p = 0) (b : d.D k v p = 0) :
    Along (d.obs z) (d.obs v) := by
  obtain ⟨t,nt⟩ := h.rightWitness np
  exact sameObsAny nz (a := d.Mix j i)
    (fun e => h.toExact.viewLive h.ai j (by rw [e]; rfl))
    h.pairFresh (h.toExact.invisible h.free h.ij.symm h.wj h.wi)
    (h.toExact.invisible h.free h.ij h.wi h.wj) a nt b

theorem liftTail (s l i : K) :
    d.D s (d.B i (d.G l d.y)) =
      d.D s (d.Mix i l) + d.r l d.y • d.D s (d.B i d.U) := by
  rw [d.flag,map_add,map_smul,map_add,map_smul]
  rfl

theorem erased (h : d.Fork i j k) (s : K) :
    d.D s (d.B i (d.G j d.y)) = d.r j d.y • d.D s (d.B i d.U) := by
  have e : d.D s (d.Mix i j) = 0 :=
    congrArg (fun t : K → V →ₗ[ℚ] d.Zq => t s)
      (h.toExact.invisible h.free h.ij h.wi h.wj)
  rw [liftTail,e,zero_add]

theorem tailLive (h : d.Fork i j k) (s : K) :
    d.r j d.y ≠ 0 ∧ d.D s (d.B i d.U) (d.H j (d.A i (d.Y s))) ≠ 0 := by
  have t := (h.tail i j).on h.ai s
  rw [h.erased,LinearMap.smul_apply,LinearMap.comp_apply] at t
  exact ⟨fun e => t (by rw [e,zero_smul]),fun e => t (by rw [e,smul_zero])⟩

theorem tailOff (h : d.Fork i j k) (si : s ≠ i) :
    d.D s (d.B i d.U) (d.H j (d.A i (d.E s))) = 0 := by
  have t := (h.tail i j).off si
  rw [h.erased,LinearMap.smul_apply,LinearMap.comp_apply] at t
  exact Classical.byContradiction fun n => smul_ne_zero (h.tailLive s).1 n t


theorem lock (h : d.Fork i j k)
    (same : Along (d.H j (d.A i (d.E k))) (d.H i (d.A i (d.E k)))) :
    Along (d.A i (d.A i (d.E k))) (d.H i (d.A i (d.E k))) := by
  have t := (h.tail i i).off h.ik.symm
  rw [liftTail,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    same.kill (h.tailOff h.ik.symm),smul_zero,add_zero] at t
  exact kernel ((h.twice i).on h.ai k) (nonzero h.wi (nonzero h.wi (h.alive k)))
    ((h.twice i).off h.ik.symm) t

theorem different (h : d.Fork i j k) :
    ¬Along (d.E i) (d.A i (d.E k)) := by
  intro e
  have rev := e.symm (nonzero h.wi (h.alive k))
  have hold (l : K) := (rev.trans (h.fix l)).trans (e.map (d.H l))
  have eq := ((hold j).symm (nonzero (h.flagWide j) (nonzero h.wi (h.alive k)))).trans
    (hold i)
  have line := (h.lock eq).trans
    ((hold i).symm (nonzero (h.flagWide i) (nonzero h.wi (h.alive k))))
  exact h.block (e.trans ((line.symm (nonzero h.wi (h.alive k))).trans (rev.map _)))

theorem split (h : d.Fork i j k) :
    ¬Along (d.H j (d.A i (d.E k))) (d.H i (d.A i (d.E k))) := by
  intro eq
  have t := h.lock eq
  have rev := h.sameThird.symm (nonzero h.wj (h.alive k))
  have eq' := eq.symm (nonzero (h.flagWide i) (nonzero h.wi (h.alive k)))
  have s := h.flip.lock (((rev.map _).trans eq').trans (h.sameThird.map _))
  have nx : d.x ≠ 0 := live (h.alive i)
  have xp : ¬ Along d.x (d.E k) := fun line => h.different (line.map _)
  have pw : ¬ Along (d.E k) (d.A i (d.E k)) := fun line =>
    h.liveThird k ((line.symm (nonzero h.wi (h.alive k))).kill h.thirdKill)
  have xw : ¬ Along d.x (d.A i (d.E k)) := by
    intro dep
    exact h.free i (((dep.map (d.A i)).trans t).trans
      ((dep.symm (nonzero h.wi (h.alive k))).map (d.H i)))
  have edge := ((t.trans eq').trans (h.sameThird.map (d.H j))).trans
      (s.symm (nonzero (h.flagWide j) (nonzero h.wj (h.alive k))))
  have m := projective h.wi nx xp xw pw h.equal h.sameThird (edge.trans (rev.map _))
    (d.E j)
  exact h.separated (m.trans (h.flip.equal.map _))


theorem whenGone (h : d.Fork i j k) (lost : d.obs (d.Mix i k) = 0) :
    d.D k (d.B i d.U) (d.H k (d.A i (d.E k))) = 0 := by
  have e : d.D k (d.Mix i k) = 0 :=
    congrArg (fun t : K → V →ₗ[ℚ] d.Zq => t k) lost
  have yes := (h.tail i k).on h.ai k
  rw [liftTail,e,zero_add,LinearMap.smul_apply] at yes
  have nz : d.r k d.y ≠ 0 := fun t => yes (by rw [t,zero_smul])
  have no := (h.tail i k).off h.ik.symm
  rw [liftTail,e,zero_add,LinearMap.smul_apply,LinearMap.comp_apply] at no
  exact Classical.byContradiction fun n => smul_ne_zero nz n no

theorem signalRight (h : d.Fork i j k) :
    d.obs (d.Mix i k) ≠ 0 ∨ d.obs (d.Mix j k) ≠ 0 := by
  by_contra! e
  have nz := (h.tailLive k).2
  have m := nonzero h.wi (h.alive k)
  have link := h.oneKernel (nonzero (h.flagWide k) m) (seen nz) (h.whenGone e.1)
    (((h.sameThird.symm (nonzero h.wj (h.alive k))).map _).kill (h.flip.whenGone e.2))
  have vanish := lost (link.symm (seen (h.flip.tailLive k).2))
    (h.flip.tailOff h.jk.symm)
  exact h.split (kernel nz (nonzero (h.flagWide j) m)
    (h.tailOff h.ik.symm) (((h.sameThird.symm (nonzero h.wj (h.alive k))).map _).kill vanish))

theorem commonNull (h : d.Fork i j k) :
    ∃ c, d.obs c ≠ 0 ∧ ∀ s, d.D s c (d.E k) = 0 := by
  have all {l : K} (lk : l ≠ k) (wl : d.Wide l) (s : K) :
      d.D s (d.Mix l k) (d.E k) = 0 := by
    obtain ⟨p,hp⟩ := cover wl d.x
    have e := (h.wrong l k lk).zero h.toExact (h.free s) p
    rw [LinearMap.comp_apply,hp] at e
    exact e
  exact h.signalRight.elim (fun a => ⟨_,a,all h.ik h.wi⟩) (fun a => ⟨_,a,all h.jk h.wj⟩)

end Reader.Fork

section Transfer

variable {E : Type} [AddCommGroup E] [Module ℚ E]

theorem sameMap {f g : V →ₗ[ℚ] E} {p q : V} (np : p ≠ 0) (n : ¬ Along p q)
    (a : f p = g p) (b : f q = g q) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨r,s,rfl⟩ := plane np n z
  rw [map_add,map_smul,map_smul,a,b,map_add,map_smul,map_smul]

theorem universal {f : EndV} (all : ∀ z, Along z (f z)) (nz : ∃ z, f z ≠ 0) :
    Injective f := by
  obtain ⟨z,nz⟩ := nz
  by_contra fail
  have every (t : V) : Along z t := by
    by_cases n : f t = 0
    · have h : f (z+t) = f z := by rw [map_add,n,add_zero]
      have dep := all (z+t)
      rw [h] at dep
      obtain ⟨r,e⟩ := (all z).trans (dep.symm nz)
      exact ⟨r-1,by rw [sub_smul,one_smul,← e,add_sub_cancel_left]⟩
    exact ((all z).trans (thin fail nz t)).trans ((all t).symm n)
  have impossible : Along ( (![1,0] : V)) (![0,1] : V) :=
    ((every _).symm (by intro e; have t := congrFun e 0; exact one_ne_zero t)).trans (every _)
  obtain ⟨r,t⟩ := impossible
  have q := congrFun t 1
  change (1 : ℚ) = r • (0 : ℚ) at q
  exact one_ne_zero (q.trans (smul_zero _))

theorem diagonalMap {p e w : V} {H : EndV} {r t : ℚ}
    (np : p ≠ 0) (ne : ¬Along p e) (nw : ¬Along p w)
    (hp : H p = r • p) (he : H e = t • e) {f g : V →ₗ[ℚ] E}
    (fp : f p = 0) (gw : g w = 0) {a b : ℚ} (nz : a*t ≠ 0)
    (touch : (a • f + b • g) (H w) = 0) :
    f = (a*t)⁻¹ • (-b) • g.comp (H - r • (LinearMap.id : EndV)) := by
  have first : f.comp H = t • f := by
    apply sameMap np ne
    · rw [LinearMap.comp_apply,hp,map_smul,LinearMap.smul_apply,fp,smul_zero,smul_zero]
    · rw [LinearMap.comp_apply,he,map_smul,LinearMap.smul_apply]
  have eq : f (H w) = t • f w := congrArg (fun m : V →ₗ[ℚ] E => m w) first
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,eq,
    ← mul_smul] at touch
  apply sameMap np nw
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.id_apply,hp,sub_self,map_zero,smul_zero,smul_zero,fp]
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,gw,smul_zero,sub_zero,
      neg_smul,← eq_neg_of_add_eq_zero_left touch,inv_smul_smul₀ nz]

theorem axial {p e w v : V} (np : p ≠ 0)
    (ne : ¬ Along p e) (ew : ¬Along e w) (ev : ¬Along e v) (wv : ¬Along w v)
    {G J : EndV} (inj : Injective J) (eJ : Along e (J e))
    (pG : Along p (G p)) (eG : Along e (G e))
    (wG : Along w (G (J w))) (vG : Along v (G (J v))) (nz : ∃ z, G (J z) ≠ 0) :
    Along p (J p) := by
  have en : e ≠ 0 := by
    intro z
    exact ne ⟨0,by rw [zero_smul,z]⟩
  have loop (z : V) : Along z ((G.comp J) z) :=
    projective (f := LinearMap.id) (g := G.comp J) (fun _ _ h => h) en ew ev wv
      (eG.trans (eJ.map _)) wG vG z
  have all := universal loop nz
  have gi : Injective G := by
    intro a b eq
    obtain ⟨a,rfl⟩ := cover inj a
    obtain ⟨b,rfl⟩ := cover inj b
    exact congrArg J (all eq)
  exact ((pG.symm (nonzero gi np)).trans (loop p)).pull gi

end Transfer
namespace Reader.Fork
variable {d : Reader}

theorem spanObs (h : d.Fork i j k) {c : W} (nc : d.obs c ≠ 0)
    (ck : d.D k c (d.E k) = 0) (z : W) :
    ∃ a b : ℚ, ∀ s, d.D s z = a • d.D s c + b • d.D s d.U := by
  have fresh : ¬ Along (d.obs c) (d.obs d.U) := fun dep => h.liveThird k (lost dep ck)
  have old := h.toExact.invisible h.free h.ij.symm h.wj h.wi
  have other := h.toExact.invisible h.free h.ij h.wi h.wj
  have nz : d.view (d.Mix j i) ≠ 0 :=
    fun e => h.toExact.viewLive h.ai j (by rw [e]; rfl)
  obtain ⟨r,t,l,m,e⟩ := spanFour nz h.pairFresh old other nc fresh z
  have test := congrArg d.obs e
  simp only [map_add,map_smul,old,other,smul_zero,zero_add] at test
  exact ⟨l,m,fun s => congrFun test s⟩

theorem moving (h : d.Fork i j k) :
    ∃ l, (l = i ∨ l = j) ∧ ¬Along (d.A i (d.E k)) (d.H l (d.A i (d.E k))) := by
  by_cases a : Along (d.A i (d.E k)) (d.H i (d.A i (d.E k)))
  · refine ⟨j,Or.inr rfl,fun b => h.split ?_⟩
    exact (b.symm (nonzero (h.flagWide j) (nonzero h.wi (h.alive k)))).trans a
  exact ⟨i,Or.inl rfl,a⟩

theorem transfer (h : d.Fork i j k) {c : W} (nc : d.obs c ≠ 0)
    (van : ∀ s, d.D s c (d.E k) = 0) :
    ∃ R : EndV, Along (d.E j) (R (d.E j)) ∧ R (d.E k) = 0 ∧
      d.D k c = (d.D k d.U).comp R ∧ d.D j c = (d.D j d.U).comp R := by
  obtain ⟨l,hl,no⟩ := h.moving
  have hold : Along (d.E k) (d.H l (d.E k)) := by
    rcases hl with rfl | rfl
    · exact h.flip.heldThird
    · exact h.heldThird
  obtain ⟨r,hr⟩ := hold
  obtain ⟨t,ht⟩ := h.flip.fix l
  obtain ⟨a,b,test⟩ := h.spanObs nc (van k) (d.B i (d.G l d.y))
  have ta : a ≠ 0 := by
    intro e
    have goal := (h.tail i l).off h.ik.symm
    have hit := (h.tail i l).on h.ai k
    rw [test,e,zero_smul,zero_add,LinearMap.smul_apply] at goal hit
    have nb : b ≠ 0 := fun z => hit (by rw [z,zero_smul])
    exact no (kernel (h.liveThird k) (nonzero h.wi (h.alive k)) h.thirdKill
      (Classical.byContradiction fun n => smul_ne_zero nb n goal))
  have tb : t ≠ 0 := by
    intro e
    exact h.flags l j (ht.trans (by rw [e,zero_smul]))
  have pe : ¬Along (d.E k) (d.E j) := by
    intro dep
    exact h.twiceLive k ((dep.symm (h.alive j)).kill (h.toExact.hidden h.ak h.sk h.jk))
  have pw : ¬Along (d.E k) (d.A i (d.E k)) := fun dep =>
    h.liveThird k ((dep.symm (nonzero h.wi (h.alive k))).kill h.thirdKill)
  have pv : ¬Along (d.E k) (d.A i (d.E j)) := fun dep =>
    h.liveThird j ((dep.symm (nonzero h.wi (h.alive j))).kill h.killLeft)
  let R : EndV := (a*t)⁻¹ • (-b) • (d.H l - r • (LinearMap.id : EndV))
  refine ⟨R,⟨(a*t)⁻¹ * (-b) * (t-r),?_⟩,?_,?_,?_⟩
  · simp only [R,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,ht,
      mul_smul,sub_smul]
  · simp only [R,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,hr,
      sub_self,smul_zero]
  · have eq := diagonalMap (h.alive k) pe pw hr ht (van k) h.thirdKill (mul_ne_zero ta tb)
      (by rw [← test]; exact (h.tail i l).off h.ik.symm)
    rw [eq]
    ext p
    simp only [R,LinearMap.smul_apply,LinearMap.comp_apply,map_smul]
  · have eq := diagonalMap (h.alive k) pe pv hr ht (van j) h.killLeft (mul_ne_zero ta tb)
      (by rw [← test]; exact (h.tail i l).off h.ij.symm)
    rw [eq]
    ext p
    simp only [R,LinearMap.smul_apply,LinearMap.comp_apply,map_smul]


theorem diagonal (h : d.Fork i j k) : Along (d.E k) (d.H k (d.E k)) := by
  obtain ⟨c,nc,van⟩ := h.commonNull
  obtain ⟨R,re,rp,rk,rj⟩ := h.transfer nc van
  let z := d.B i (d.G k d.y)
  obtain ⟨a,b,test⟩ := h.spanObs nc (van k) z
  let G : EndV := a • R + b • (LinearMap.id : EndV)
  have read (s : K) (rs : d.D s c = (d.D s d.U).comp R) (t : V) :
      d.D s z t = d.D s d.U (G t) := by
    rw [test,rs]
    simp only [G,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_smul]
  have pe : ¬ Along (d.E k) (d.E j) := by
    intro dep
    exact h.twiceLive k ((dep.symm (h.alive j)).kill (h.toExact.hidden h.ak h.sk h.jk))
  have ew : ¬ Along (d.E j) (d.A i (d.E k)) := fun e => h.different (h.equal.trans e)
  have ev : ¬ Along (d.E j) (d.A i (d.E j)) :=
    fun e => h.block ((h.equal.trans e).trans (h.flip.equal.map _))
  have wv : ¬ Along (d.A i (d.E k)) (d.A i (d.E j)) := fun e => pe (e.pull h.wi)
  have pk : Along (d.E k) (G (d.E k)) :=
    ⟨b,by simp only [G,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      rp,smul_zero,zero_add]⟩
  have ej : Along (d.E j) (G (d.E j)) := by
    obtain ⟨m,e⟩ := re
    exact ⟨a*m+b,by simp only [G,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,e,add_smul,mul_smul]⟩
  apply axial (h.alive k) pe ew ev wv (h.flagWide k) (h.flip.fix k) pk ej
  · apply kernel (h.liveThird k) (nonzero h.wi (h.alive k)) h.thirdKill
    rw [← read k rk]
    exact (h.tail i k).off h.ik.symm
  · apply kernel (h.liveThird j) (nonzero h.wi (h.alive j)) h.killLeft
    rw [← read j rj]
    exact (h.tail i k).off h.ij.symm
  · refine ⟨d.A i (d.Y k),?_⟩
    apply live (f := d.D k d.U)
    rw [← read k rk]
    exact (h.tail i k).on h.ai k

end Reader.Fork


namespace Reader

def Early (d : Reader) (v : V →ₗ[ℚ] ℚ) (i : K) :=
  ∃ a : V, ∀ z, d.H i z = d.A i z + v z • a

def Late (d : Reader) (u : V) (i : K) :=
  ∃ f : V →ₗ[ℚ] ℚ, ∀ z, d.H i z = d.A i z + f z • u

structure Cut (d : Reader) (u : V) (v : V →ₗ[ℚ] ℚ) (t : V) : Prop where
  low : (∀ m, m ≠ 0 → d.Early v m) ∨ ∀ m, d.Late u m
  high : d.Early v 0 ∨ d.Late u 0
  dead : ∀ m, d.view (d.T (d.b m)) (d.A m t) = 0
  marked : ∀ m, d.Acts m → d.view (d.T (d.b m)) (d.A m (t + v d.x • u)) ≠ 0

namespace Fork
variable {d : Reader} {u t : V} {v : V →ₗ[ℚ] ℚ}

theorem notLate (h : d.Fork i j k) (cut : d.Cut u v t) : ¬d.Late u k := by
  rintro ⟨f,eq⟩
  have test : Along u (d.H k (d.E i)) :=
    ⟨f (d.E i),by rw [eq,h.toExact.hidden h.ak h.sk h.ik,zero_add]⟩
  have dead := ((h.fix k).trans (test.symm (h.flags k i))).kill
    (h.toExact.hidden h.ak h.sk h.ik)
  exact cut.marked k h.ak (by rw [map_add,map_smul,dead,smul_zero,add_zero,cut.dead])

theorem otherEarly (h : d.Fork i j k) (cut : d.Cut u v t) (m : K) (m0 : m ≠ 0) :
    d.Early v m :=
  (cut.low.resolve_right (fun f => h.notLate cut (f k))) m m0

theorem early (h : d.Fork i j k) (cut : d.Cut u v t) : d.Early v k := by
  by_cases e : k = 0
  · subst k
    exact cut.high.resolve_right (h.notLate cut)
  exact h.otherEarly cut k e

theorem untouched (h : d.Fork i j k) (cut : d.Cut u v t) : v (d.E k) = 0 := by
  obtain ⟨a,step⟩ := h.early cut
  have cmp : Along a (d.H k (d.E i)) :=
    ⟨v (d.E i),by rw [step,h.toExact.hidden h.ak h.sk h.ik,zero_add]⟩
  by_contra hit
  obtain ⟨r,er⟩ := h.diagonal
  obtain ⟨s,es⟩ := thin h.sk (h.alive k) (d.E k)
  change d.A k (d.E k) = s • d.E k at es
  have rel : v (d.E k) • a = (r - s) • d.E k := by
    rw [sub_smul,← er,← es,step,add_sub_cancel_left]
  have line : Along (d.E k) a :=
    ⟨(v (d.E k))⁻¹ * (r-s),by rw [mul_smul,← rel,inv_smul_smul₀ hit]⟩
  have mixed := ((line.trans cmp).trans ((h.fix k).symm (h.flags k i))).symm (h.alive i)
  exact h.twiceLive k (mixed.kill (h.toExact.hidden h.ak h.sk h.ik))

theorem failed (h : d.Fork i j k) (cut : d.Cut u v t) (nz : i ≠ 0) : False := by
  obtain ⟨a,step⟩ := h.otherEarly cut i nz
  have eq := h.flip.heldThird
  rw [step,h.untouched cut,zero_smul,add_zero] at eq
  exact h.liveThird k ((eq.symm (nonzero h.wi (h.alive k))).kill h.thirdKill)

theorem impossible (h : d.Fork i j k) (cut : d.Cut u v t) : False := by
  by_cases e : i = 0
  · exact h.flip.failed cut (by rw [← e]; exact h.ij.symm)
  exact h.failed cut e

end Fork
end Reader

namespace Reader.Exact

variable {d : Reader} {u t : V} {v : V →ₗ[ℚ] ℚ}

theorem anchor (h : d.Exact) : ∃ i, d.Acts i ∧ d.Wide i := by
  by_contra fail
  obtain ⟨k,ak⟩ := someActive (d.C d.U)
  have sk : ¬d.Wide k := fun wk => fail ⟨k,ak,wk⟩
  obtain ⟨i,j,ki,kj,ij⟩ := three k
  by_cases wi : d.Wide i
  · by_cases wj : d.Wide j
    · exact h.thinAlone ak wi wj ki.symm kj.symm ij
        (fun ai => fail ⟨i,ai,wi⟩) (fun aj => fail ⟨j,aj,wj⟩)
    exact h.thinTwo ak sk wi wj ki.symm kj.symm ij
  by_cases wj : d.Wide j
  · exact h.thinTwo ak sk wj wi kj.symm ki.symm ij.symm
  exact h.pair wi wj ij (h.same ak sk ki.symm kj.symm)

theorem allActive (h : d.Exact) (ai : d.Acts i) (wi : d.Wide i)
    (wj : d.Wide j) : d.Acts j := by
  by_cases ij : i = j
  · rwa [← ij]
  obtain ⟨k,ik,jk⟩ := last i j
  exact Classical.byContradiction fun off => h.faded ai wi wj off ij ik jk

theorem allWide (h : d.Exact) (cut : d.Cut u v t) (ai : d.Acts i) (wi : d.Wide i)
    (k : K) : d.Wide k := by
  by_cases ik : i = k
  · rwa [← ik]
  obtain ⟨j,ij,kj⟩ := last i k
  by_contra sk
  by_cases wj : d.Wide j
  · have aj := h.allActive ai wi wj
    by_cases ak : d.Acts k
    · have fork : d.Fork i j k := ⟨h,wi,wj,sk,ai,aj,ak,ij,ik,kj.symm⟩
      exact fork.impossible cut
    exact h.inactiveThin ai wi aj wj sk ak ik ij kj
  by_cases ak : d.Acts k
  · exact h.thinTwo ak sk wi wj ik kj.symm ij
  by_cases aj : d.Acts j
  · exact h.thinTwo aj wj wi sk ij kj ik
  exact h.singleWide wi wj sk ij ik kj.symm ai aj ak

theorem finish (h : d.Exact) (basic : d.Simple) (cut : d.Cut u v t) : False := by
  obtain ⟨i,ai,wi⟩ := h.anchor
  have wide := h.allWide cut ai wi
  have bright : d.Bright := ⟨h,basic,fun s => h.allActive ai wi (wide s),wide⟩
  exact bright.impossible

end Reader.Exact


/- Coordinate form.  First package the finite list of tests used above,
   with the extra blank needed only in the words of length two. -/

def FC (i : K) : L := (some i,false)
def GC (i : K) : L := (some i,true)
def DC : L := (none,false)
def UC : L := (none,true)

def legal (w : List L) :=
  (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3 ∧
    (w.length ≤ 2 ∨ ∀ e ∈ w, e.1 ≠ none)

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

def left (d : Reader) (P Q : EndV) : L → EndV
  | (none,false) => P
  | (none,true) => Q
  | (some i,false) => d.A i
  | (some i,true) => d.H i

def right (d : Reader) (R : EndW) : L → EndW
  | (none,false) => d.T
  | (none,true) => R
  | (some i,false) => d.B i
  | (some i,true) => d.G i

variable {d : Reader} {P Q : EndV} {R : EndW}

theorem exactPairs (h : Check (d.left P Q) (d.right R) d.x d.y d.C) (i : K) :
    d.Clean i (d.A i) (d.b i) := by
  refine ⟨fun s => ?_,?_,fun s si => ?_⟩
  · exact h.yes [GC s,FC i] (by simp [legal,GC,FC]) i (by simp [good,GC,FC])
  · exact h.yes [FC i,FC i] (by simp [legal,FC]) i (by simp [good,FC])
  · apply h.no [FC s,FC i] (by simp [legal,FC])
    intro k t
    simp [good,FC] at t
    exact si (t.1.trans t.2.symm)

theorem exactHead (h : Check (d.left P Q) (d.right R) d.x d.y d.C) (i l : K) :
    d.Clean i ((d.A i).comp (d.H l)) (d.G l (d.b i)) := by
  refine ⟨fun s => ?_,?_,fun s si => ?_⟩
  · exact h.yes [GC s,GC l,FC i] (by simp [legal,GC,FC]) i (by simp [good,GC,FC])
  · exact h.yes [FC i,GC l,FC i] (by simp [legal,GC,FC]) i (by simp [good,GC,FC])
  · apply h.no [FC s,GC l,FC i] (by simp [legal,GC,FC])
    intro k t
    simp [good,FC,GC] at t
    exact si (t.1.trans t.2.symm)

theorem exactTail (h : Check (d.left P Q) (d.right R) d.x d.y d.C) (i l : K) :
    d.Clean i ((d.H l).comp (d.A i)) (d.B i (d.G l d.y)) := by
  refine ⟨fun s => ?_,?_,fun s si => ?_⟩
  · exact h.yes [GC s,FC i,GC l] (by simp [legal,GC,FC]) i (by simp [good,GC,FC])
  · exact h.yes [FC i,FC i,GC l] (by simp [legal,GC,FC]) i (by simp [good,GC,FC])
  · apply h.no [FC s,FC i,GC l] (by simp [legal,GC,FC])
    intro k t
    simp [good,FC,GC] at t
    exact si (t.1.trans t.2.symm)

theorem exactRepeat (h : Check (d.left P Q) (d.right R) d.x d.y d.C) (i : K) :
    d.Clean i ((d.A i).comp (d.A i)) (d.B i (d.b i)) := by
  refine ⟨fun s => ?_,?_,fun s si => ?_⟩
  · exact h.yes [GC s,FC i,FC i] (by simp [legal,GC,FC]) i (by simp [good,GC,FC])
  · exact h.yes [FC i,FC i,FC i] (by simp [legal,FC]) i (by simp [good,FC])
  · apply h.no [FC s,FC i,FC i] (by simp [legal,FC])
    intro k t
    simp [good,FC] at t
    exact si (t.1.trans t.2.symm)

theorem exactMiss (h : Check (d.left P Q) (d.right R) d.x d.y d.C) (li : l ≠ i) :
    d.Mixed ((d.A i).comp (d.A l)) (d.B l (d.b i)) := by
  refine ⟨fun s => ?_,fun s => ?_⟩
  · apply h.no [FC s,FC l,FC i] (by simp [legal,FC])
    intro k t
    have a : l = k := by simpa [FC] using t (FC l) (by simp)
    have b : i = k := by simpa [FC] using t (FC i) (by simp)
    exact li (a.trans b.symm)
  · apply h.no [GC s,FC l,FC i] (by simp [legal,GC,FC])
    intro k t
    simp [good,GC,FC] at t
    exact li (t.1.trans t.2.symm)

theorem checks (h : Check (d.left P Q) (d.right R) d.x d.y d.C) : d.Exact where
  single i := h.yes [FC i] (by simp [legal,FC]) i (by simp [good,FC])
  first s l := h.yes [FC s,GC l] (by simp [legal,FC,GC]) s (by simp [good,FC,GC])
  one := exactPairs h
  head := exactHead h
  tail := exactTail h
  twice := exactRepeat h
  wrong _ _ ne := exactMiss h ne

theorem ofTests (h : Check (d.left P Q) (d.right R) d.x d.y d.C)
    {u : V} {v : V →ₗ[ℚ] ℚ} {w : W →ₗ[ℚ] ℚ}
    (pq : ∀ z, Q z = P z + v z • u) (tr : ∀ z, R z = d.T z + w z • d.U)
    (low : (∀ m, m ≠ 0 → d.Early v m) ∨ ∀ m, d.Late u m)
    (high : d.Early v 0 ∨ d.Late u 0)
    (basic : d.Simple) : False := by
  apply (checks h).finish basic (u := u) (v := v) (t := P d.x)
  refine ⟨low,high,fun m => ?_,fun m act => ?_⟩
  · apply d.silence
    exact h.no [DC,FC m] (by simp [legal,DC,FC]) (by simp [good,DC,FC])
  · have yes : Pure (d.C (R (d.b m)) (d.A m (Q d.x))) m :=
      h.yes [UC,FC m] (by simp [legal,UC,FC]) m (by simp [good,UC,FC])
    have hit := (d.response yes).mpr act
    have e : d.view d.U (d.A m (Q d.x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [tr,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,e,
      smul_zero,add_zero,pq] at hit
    exact hit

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
      (w.length ≤ 2 ∨ ∀ e ∈ w, e.1 ≠ none) →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) :
    Check (fun e => action (A e)) (fun e => action (B e)) (liftZ x) (liftZ y) (output C) := by
  intro w hw k
  rw [mapRun,mapRun]
  have pass := ok w hw.1 hw.2.1 hw.2.2 k
  have eq : output C (liftZ (rawRun B y w.reverse)) (liftZ (rawRun A x w)) k =
      ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j : ℤ) : ℚ) := by
    simp only [output,form,LinearMap.coe_mk,AddHom.coe_mk,liftZ,Int.cast_sum,Int.cast_mul]
  rw [eq,Int.cast_ne_zero]
  exact pass

theorem fitLeft {A : L → Mat 2} {r p : K → ℕ} (a : fit 2 A r p)
    (one : ∀ i, r i ≤ 1) (early : (p 1 = 0 ∧ p 2 = 0) ∨ ∀ i, r i ≤ p i) :
    ∃ (u : V) (v : V →ₗ[ℚ] ℚ),
      (∀ z, action (A UC) z = action (A DC) z + v z • u) ∧
      ((∀ i, i ≠ 0 → ∃ a : V, ∀ z, action (A (GC i)) z = action (A (FC i)) z + v z • a) ∨
       (∀ i, ∃ f : V →ₗ[ℚ] ℚ, ∀ z, action (A (GC i)) z = action (A (FC i)) z + f z • u)) ∧
      ((∃ a : V, ∀ z, action (A (GC 0)) z = action (A (FC 0)) z + v z • a) ∨
       (∃ f : V →ₗ[ℚ] ℚ, ∀ z, action (A (GC 0)) z = action (A (FC 0)) z + f z • u)) := by
  obtain ⟨u,v,sw,ch⟩ := a
  have low (i : K) (hi : p i = 0) :
      ∃ a : V, ∀ z, action (A (GC i)) z = action (A (FC i)) z + dot v z • a := by
    obtain ⟨a,b,t,col⟩ := ch i
    refine ⟨liftZ (fun m => u m + ∑ k : Fin 2, if k.val < r i then t k * a k m else 0),?_⟩
    apply update
    intro m n
    simpa [FC,GC,hi] using (col m n).2
  have high (i : K) (hi : r i ≤ p i) :
      ∃ f : V →ₗ[ℚ] ℚ, ∀ z, action (A (GC i)) z = action (A (FC i)) z + f z • liftZ u := by
    obtain ⟨a,b,t,col⟩ := ch i
    refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < p i then t k * b k j else 0),?_⟩
    apply update
    intro m n
    have neg (k : Fin 2) : ¬(p i ≤ k.val ∧ k.val < r i) := by omega
    simpa [FC,GC,neg] using (col m n).2
  refine ⟨liftZ u,dot v,update sw,?_,?_⟩
  · rcases early with e | e
    · left
      intro i hi
      apply low
      fin_cases i
      · exact (hi rfl).elim
      · exact e.1
      · exact e.2
    exact Or.inr (fun i => high i (e i))
  by_cases e : p 0 = 0
  · exact Or.inl (low 0 e)
  exact Or.inr (high 0 (by have := one 0; omega))

theorem fitRight {B : L → Mat 4} {s t : K → ℕ} (b : fit 4 B s t)
    (two : ∀ i, i ≠ 2 → s i ≤ 1) (late : ∀ i, s i ≤ t i) :
    ∃ (u : W) (v : W →ₗ[ℚ] ℚ) (r : K → W →ₗ[ℚ] ℚ) (c : K → W) (q : K → W →ₗ[ℚ] ℚ),
      (∀ z, action (B UC) z = action (B DC) z + v z • u) ∧
      (∀ i z, action (B (GC i)) z = action (B (FC i)) z + r i z • u) ∧
      (∀ i, i ≠ 2 → ∀ z, action (B (FC i)) z = action (B DC) z + q i z • c i) := by
  obtain ⟨u,v,sw,ch⟩ := b
  have flag (i : K) :
      ∃ a : W →ₗ[ℚ] ℚ, ∀ z, action (B (GC i)) z = action (B (FC i)) z + a z • liftZ u := by
    obtain ⟨a,b,h,col⟩ := ch i
    refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < t i then h k * b k j else 0),?_⟩
    apply update
    intro m n
    have neg (k : Fin 2) : ¬(t i ≤ k.val ∧ k.val < s i) := by
      have := late i
      omega
    simpa [FC,GC,neg] using (col m n).2
  have changeAt (i : K) :
      ∃ a : W × (W →ₗ[ℚ] ℚ), i ≠ 2 → ∀ z,
        action (B (FC i)) z = action (B DC) z + a.2 z • a.1 := by
    by_cases e : i = 2
    · exact ⟨(0,0),fun ne => (ne e).elim⟩
    obtain ⟨a,b,h,col⟩ := ch i
    by_cases z : s i = 0
    · refine ⟨(liftZ 0,dot (b 0)),fun _ => ?_⟩
      apply update
      intro m n
      simpa [FC,DC,z] using (col m n).1
    have o : s i = 1 := by
      have := two i e
      omega
    refine ⟨(liftZ (a 0),dot (b 0)),fun _ => ?_⟩
    apply update
    intro m n
    simpa [FC,DC,o,Fin.sum_univ_two] using (col m n).1
  obtain ⟨r,rh⟩ := Classical.axiomOfChoice flag
  obtain ⟨m,mh⟩ := Classical.axiomOfChoice changeAt
  exact ⟨liftZ u,dot v,r,fun i => (m i).1,fun i => (m i).2,update sw,rh,mh⟩


theorem coordinateCase {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit 4 B s t)
    (one : ∀ i, r i ≤ 1) (early : (p 1 = 0 ∧ p 2 = 0) ∨ ∀ i, r i ≤ p i)
    (two : ∀ i, i ≠ 2 → s i ≤ 1) (late : ∀ i, s i ≤ t i)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      (w.length ≤ 2 ∨ ∀ e ∈ w, e.1 ≠ none) →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,v,pq,low,high⟩ := fitLeft a one early
  obtain ⟨l,m,f,c,q,tr,flags,basic⟩ := fitRight b two late
  let d : Reader :=
    ⟨fun i => action (A (FC i)),fun i => action (A (GC i)),fun i => action (B (FC i)),
      action (B DC),l,f,c,q,liftZ x,liftZ y,output C⟩
  have ea : d.left (action (A DC)) (action (A UC)) = (fun e => action (A e)) := by
    funext e
    rcases e with ⟨_|i,_|_⟩ <;> rfl
  have eb : d.right (action (B UC)) = (fun e => action (B e)) := by
    funext e
    rcases e with ⟨_|i,_|_⟩
    · rfl
    · rfl
    · rfl
    · apply LinearMap.ext
      intro z
      exact (flags i z).symm
  have h : Check (d.left (action (A DC)) (action (A UC))) (d.right (action (B UC)))
      d.x d.y d.C := by
    rw [ea,eb]
    exact transferTests (x := x) (y := y) (C := C) ok
  exact Reader.ofTests h pq tr low high basic


theorem coordinate {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit 4 B s t)
    (one : ∀ i, r i ≤ 1) (early : p 1 = 0 ∧ p 2 = 0)
    (two : ∀ i, i ≠ 2 → s i ≤ 1) (late : ∀ i, s i ≤ t i)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      (w.length ≤ 2 ∨ ∀ e ∈ w, e.1 ≠ none) →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False :=
  coordinateCase (x := x) (y := y) (C := C) a b one (Or.inl early) two late ok


theorem coordinateLate {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit 4 B s t)
    (one : ∀ i, r i ≤ 1) (early : ∀ i, r i ≤ p i)
    (two : ∀ i, i ≠ 2 → s i ≤ 1) (late : ∀ i, s i ≤ t i)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      (w.length ≤ 2 ∨ ∀ e ∈ w, e.1 ≠ none) →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False :=
  coordinateCase (x := x) (y := y) (C := C) a b one (Or.inr early) two late ok

end CommonTriple


/- A span test on finitely many vectors always admits one integer
   score. Choose a dual vector on the quotient avoiding all prescribed
   nonzero classes at once, then clear the denominators of its pullback. -/
namespace ReadSpan

abbrev L := Option (Fin 3) × Bool
abbrev I := Fin 2 × Fin 4
abbrev E := I → ℚ

private def words (n : ℕ) : Finset (List L) :=
  match n with
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion (fun e => (words n).image (List.cons e)))

private lemma mem_words (n : ℕ) (w : List L) (hw : w.length ≤ n) : w ∈ words n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := by simpa using hw
    simp [this, words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons e t =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.mem_image_of_mem _
        (ih t (by simpa using hw))⟩

private theorem ratForm (z : List L → E) (U : Submodule ℚ E) :
    ∃ f : E →ₗ[ℚ] ℚ, ∀ w : List L, w.length ≤ 3 → (f (z w) ≠ 0 ↔ z w ∉ U) := by
  classical
  let T := (words 3).filter fun w => z w ∉ U
  let v : T → E ⧸ U := fun w => U.mkQ (z w.val)
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    have hn := (Finset.mem_filter.mp i.property).2
    simpa [v, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hn
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv
  refine ⟨g.comp U.mkQ, fun w hw => ⟨?_, ?_⟩⟩
  · intro nonzero mem
    have zmem : U.mkQ (z w) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr mem
    exact nonzero (by rw [LinearMap.comp_apply, zmem, map_zero])
  · intro hn
    exact hg ⟨w, Finset.mem_filter.mpr ⟨mem_words 3 w hw, hn⟩⟩

private theorem clearQ (a : I → ℚ) :
    ∃ (d : ℚ) (b : I → ℤ), d ≠ 0 ∧ ∀ i, (b i : ℚ) = d * a i := by
  let D := ∏ i : I, (a i).den
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (a i).den_nz)
  have ex (i : I) : ∃ n : ℕ, D = (a i).den * n :=
    Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)
  choose q hq using ex
  refine ⟨D, fun i => (a i).num * (q i : ℤ), Nat.cast_ne_zero.mpr hd, ?_⟩
  intro i
  rw [Int.cast_mul, Int.cast_natCast, hq i, Nat.cast_mul]
  rw [mul_right_comm, Rat.den_mul_eq_num]

private def basisAt (i : I) : E := fun j => if i = j then 1 else 0

private lemma expand (f : E →ₗ[ℚ] ℚ) (v : E) :
    f v = ∑ i, f (basisAt i) * v i := by
  have ex : (∑ i, v i • basisAt i) = v := by
    funext j
    simp [Finset.sum_apply, basisAt, smul_eq_mul]
  calc
    f v = f (∑ i, v i • basisAt i) := congrArg f ex.symm
    _ = _ := by simp_rw [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem realise (x : List L → Fin 2 → ℤ) (y : List L → Fin 4 → ℤ)
    (U : Submodule ℚ E) :
    ∃ C : Fin 2 → Fin 4 → ℤ, ∀ w : List L, w.length ≤ 3 →
      ((∑ i, ∑ j, C i j * x w i * y w j) ≠ 0 ↔
      (fun a : I => ((x w a.1 * y w a.2 : ℤ) : ℚ)) ∉ U) := by
  let z : List L → E := fun w a => ((x w a.1 * y w a.2 : ℤ) : ℚ)
  obtain ⟨f, hf⟩ := ratForm z U
  obtain ⟨d,b,hd,hb⟩ := clearQ (fun i => f (basisAt i))
  refine ⟨fun i j => b (i,j), ?_⟩
  intro w hw
  have eq : (((∑ i, ∑ j, b (i,j) * x w i * y w j) : ℤ) : ℚ) = d * f (z w) := by
    rw [expand, Fintype.sum_prod_type, Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Int.cast_mul, hb, z]
    ring
  rw [← Int.cast_ne_zero (α := ℚ), eq, mul_ne_zero_iff, and_iff_right hd]
  exact hf w hw

end ReadSpan

set_option maxHeartbeats 3200000 in
theorem OG.Sd68e241ad8689c459baa73b7583ab71f : let I := Fin 3
let V := fun n : ℕ => Fin n → ℤ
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
∀ (A : L → M 2) (B : L → M 4) (x : V 2) (y : V 4),
  A (none, true) ≠ A (none, false) → B (none, true) ≠ B (none, false) →
  fit 2 A ![1,1,0] ![0,0,0] →
  fit 4 B ![1,1,2] ![1,1,2] →
let v := fun (w : List L) (i : Fin 2 × Fin 4) => ((run 2 A x w i.1 * run 4 B y w.reverse i.2 : ℤ) : ℚ)
let test := fun w : List L => (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
let ok := fun (w : List L) (c : I) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c
let D := fun c : I => (Finset.univ.erase c).image (fun i => [(some i,false)])
let H := fun S : Finset (List L) => Submodule.span ℚ (Set.range fun w : S => v w.val)
let core := fun S : Finset (List L) =>
  (∀ w ∈ S, test w ∧ ∀ c, ¬ ok w c) ∧ LinearIndependent ℚ (fun w : S => v w.val) ∧
  ∀ w, test w → (v w ∈ H S ↔ ∀ c, ¬ ok w c);
¬ ∃ S, core S ∧ S.card ≤ 4 ∧ ∀ c : I, ∃ T : Finset (List L), S.card + T.card ≤ 5 ∧
  (∀ w ∈ T, test w ∧ ¬ ok w c) ∧ ∀ w, test w → (v w ∉ H (S ∪ D c ∪ T) ↔ ok w c) := by
  intro I V M L fit run A B x y _ _ ha hb v test ok D H core
  rintro ⟨S, _, _, sep⟩
  let X := fun w => run 2 A x w
  let Y := fun w : List L => run 4 B y w.reverse
  choose T hT using sep
  have step (c : I) := ReadSpan.realise X Y (H (S ∪ D c ∪ T c))
  choose C hC using step
  apply CommonTriple.coordinate (A := A) (B := B) (x := x) (y := y) (C := C) ha hb
  · decide +kernel
  · exact ⟨rfl,rfl⟩
  · decide +kernel
  · decide +kernel
  · intro w few len _ c
    exact (hC c w len).trans ((hT c).2.2 w ⟨few,len⟩)
