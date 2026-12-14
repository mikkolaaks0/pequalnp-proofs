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

namespace Rose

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
  x : V
  y : W
  C : Output


namespace Reader
variable (d : Reader)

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

namespace Reader.Exact

variable {d : Reader}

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

theorem freeEvery (h : d.Exact) (s : K) : d.Free s := by
  obtain ⟨i,ai,wi⟩ := h.anchor
  by_cases si : s = i
  · subst s
    obtain ⟨j,k,ij,ik,jk⟩ := three i
    by_cases aj : d.Acts j
    · exact h.free aj ij
    by_cases ak : d.Acts k
    · exact h.free ak ik
    have small {t z : K} (it : i ≠ t) (tz : t ≠ z) (off : ¬d.Acts t)
        (bad : ¬d.Acts z) : ¬d.Wide t := by
      intro wide
      have ft := h.free ai it.symm
      have nz := (h.signal ft ai it.symm wide).2
      have e := h.noChange ft off wide wi nz
      exact bad ((h.atCorner ft it wide wi e).2 z tz)
    exact False.elim (h.singleWide wi (small ij jk aj ak) (small ik jk.symm ak aj)
      ij ik jk ai aj ak)
  exact h.free ai si

end Reader.Exact

/- Only words without blanks are needed. -/
def FC (i : K) : L := (some i,false)
def GC (i : K) : L := (some i,true)
def DC : L := (none,false)
def UC : L := (none,true)

def legal (w : List L) :=
  (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3 ∧ ∀ e ∈ w, e.1 ≠ none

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
  have pass := ok w hw.1 hw.2.1 k
  have eq : output C (liftZ (rawRun B y w.reverse)) (liftZ (rawRun A x w)) k =
      ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j : ℤ) : ℚ) := by
    simp only [output,form,LinearMap.coe_mk,AddHom.coe_mk,liftZ,Int.cast_sum,Int.cast_mul]
  rw [eq,Int.cast_ne_zero]
  exact pass

theorem fitRight {B : L → Mat 4} {s t : K → ℕ} (b : fit 4 B s t)
    (late : ∀ i, s i ≤ t i) :
    ∃ (u : W) (r : K → W →ₗ[ℚ] ℚ),
      ∀ i z, action (B (GC i)) z = action (B (FC i)) z + r i z • u := by
  obtain ⟨u,v,_,ch⟩ := b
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
  obtain ⟨r,rh⟩ := Classical.axiomOfChoice flag
  exact ⟨liftZ u,r,rh⟩

theorem coordinate {A : L → Mat 2} {B : L → Mat 4} {x : Z 2} {y : Z 4}
    {C : K → Fin 2 → Z 4} {s t : K → ℕ}
    (b : fit 4 B s t) (late : ∀ i, s i ≤ t i)
    (dep : let k := rawRun A x [FC 0]
           let d := rawRun A x [GC 0]
           k 0 * d 1 = k 1 * d 0)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨l,f,flags⟩ := fitRight b late
  let d : Reader :=
    ⟨fun i => action (A (FC i)),fun i => action (A (GC i)),fun i => action (B (FC i)),
      action (B DC),l,f,liftZ x,liftZ y,output C⟩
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
  have chk := Reader.checks h
  have a : d.E 0 = liftZ (rawRun A x [FC 0]) := mapRun A x [FC 0]
  have c : d.Y 0 = liftZ (rawRun A x [GC 0]) := mapRun A x [GC 0]
  have n := nonline (chk.alive 0) (chk.freeEvery 0)
  rw [a,c] at n
  apply n
  apply sub_eq_zero.mpr
  simpa only [liftZ,Int.cast_mul] using congrArg (fun p : ℤ => (p : ℚ)) dep

end Rose

set_option maxHeartbeats 3200000 in
theorem OG.S2224d2a41117b89c6cca622bf75da990 : let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,1] ![1,1,0] ∧
  fit 4 B ![1,1,1] ![1,1,1] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M L fit run
  rintro ⟨A,B,x,y,C,_,_,dep,_,hb,ok⟩
  exact Rose.coordinate (A := A) (x := x) (y := y) (C := C) hb (by decide) dep ok
