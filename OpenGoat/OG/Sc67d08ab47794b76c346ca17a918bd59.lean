import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

/- The two readers process the same word in the same order.
   Each kept colour is one rank-one change from the blank in
   each reader. The argument allows arbitrary flag cuts and
   arbitrary width for the second reader. -/
namespace Triad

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

theorem line_of_zero {x y : V} (h : Along x y) (hx : x = 0) : y = 0 := by
  funext i
  exact h (LinearMap.proj i) (by rw [hx,map_zero])

def runB (B : L → EndW n) (y : W n) (w : List L) :=
  w.foldl (fun z e => B e z) y

def Forward (A : L → EndV) (B : L → EndW n) (x : V) (y : W n) (C : Out n) :=
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 →
  ∀ k : K, C k (runB B y w) (go A x w) ≠ 0 ↔ good w k

namespace Reset

open Function

variable {M : Type} [AddCommGroup M] [IsNoetherian ℤ M]

/- An injective endomorphism reaches a nonzero multiple of each point.
   Otherwise the missing direction gives an embedding of M × ℤ into M. -/
private theorem multiple {T : Module.End ℤ M} (hT : Injective T) (y : M) :
    ∃ (d : ℤ) (z : M), d ≠ 0 ∧ T z = d • y := by
  by_contra fail
  let f : M × ℤ →ₗ[ℤ] M :=
    T.comp (LinearMap.fst ℤ M ℤ) - (LinearMap.snd ℤ M ℤ).smulRight y
  have inj : Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨z,d⟩ h
    change T z - d • y = 0 at h
    have e := sub_eq_zero.mp h
    have eq : d = 0 := by
      by_contra ne
      exact fail ⟨d,z,ne,e⟩
    subst d
    have ez : z = 0 := hT (by rw [e,zero_smul,map_zero])
    rw [ez]
    rfl
  have : Subsingleton ℤ := IsNoetherian.subsingleton_of_prod_injective f inj
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

private structure Inverse (T S : Module.End ℤ M) (d : ℤ) : Prop where
  nz : d ≠ 0
  left : ∀ z, S (T z) = d • z
  right : ∀ z, T (S z) = d • z

private theorem inverse {T : Module.End ℤ M} (h : Injective T) :
    ∃ (S : Module.End ℤ M) (d : ℤ), Inverse T S d := by
  let L : Module.End ℤ (Module.End ℤ M) :=
    LinearMap.llcomp (σ₁₂ := RingHom.id ℤ) (σ₁₃ := RingHom.id ℤ)
      (σ₂₃ := RingHom.id ℤ) ℤ M M M T
  have inj : Injective L := by
    intro a b e
    ext x
    exact h (congrArg (fun g : Module.End ℤ M => g x) e)
  obtain ⟨d,S,nd,eq⟩ := multiple inj (1 : Module.End ℤ M)
  have right (z : M) : T (S z) = d • z :=
    congrArg (fun g : Module.End ℤ M => g z) eq
  exact ⟨S,d,nd,fun z => h (by rw [right,map_smul]),right⟩

private theorem reverseStep {T : Module.End ℤ M} {R S : Submodule ℤ M}
    (hi : Set.InjOn T R) (sub : S ≤ R) (stay : ∀ z ∈ S, T z ∈ S)
    {z : M} (hz : z ∈ R) (hs : T z ∈ S) : ∃ d : ℤ, d ≠ 0 ∧ d • z ∈ S := by
  have ht : Injective (T.restrict stay) := by
    intro a b h
    exact Subtype.ext (hi (sub a.property) (sub b.property)
      (congrArg (fun u : S => u.val) h))
  obtain ⟨d,w,nd,eq⟩ := multiple ht ⟨T z,hs⟩
  have rel : T w = d • T z := congrArg (fun u : S => u.val) eq
  have e : (w : M) = d • z :=
    hi (sub w.property) (R.smul_mem d hz) (by rw [rel,map_smul])
  exact ⟨d,nd,e ▸ w.property⟩

private theorem powersOn {T : Module.End ℤ M} (R : Submodule ℤ M)
    (hi : Set.InjOn T R) (stay : ∀ z ∈ R, T z ∈ R)
    (f : M →ₗ[ℤ] ℤ) (z : M) (hz : z ∈ R)
    (van : ∀ i : ℕ, f ((T ^ (i + 1)) z) = 0) : f z = 0 := by
  let S : Submodule ℤ M := {
    toAddSubmonoid := ⟨⟨{u | u ∈ R ∧ ∀ i : ℕ, f ((T ^ i) u) = 0},by
      rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
      exact ⟨R.add_mem hu hv,fun i => by rw [map_add,map_add,eu,ev,add_zero]⟩⟩,
      ⟨R.zero_mem,by simp⟩⟩
    smul_mem' := by
      rintro d u ⟨hu,eu⟩
      exact ⟨R.smul_mem d hu,fun i => by rw [map_smul,map_smul,eu,smul_zero]⟩ }
  have move : ∀ u ∈ S, T u ∈ S := by
    intro u hu
    exact ⟨stay u hu.1,fun i => by simpa only [pow_succ,mul_apply_eq_comp] using hu.2 (i+1)⟩
  have atz : T z ∈ S :=
    ⟨stay z hz,fun i => by simpa only [pow_succ,mul_apply_eq_comp] using van i⟩
  obtain ⟨d,nd,eq⟩ := reverseStep hi (S := S) (fun _ h => h.1) move hz atz
  have e := eq.2 0
  rw [pow_zero,one_apply_eq_self,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left nd

end Reset
namespace Reset

open Function

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

private abbrev PairTest (M N : Type) [AddCommGroup M]
    [AddCommGroup N] := N →ₗ[ℤ] M →ₗ[ℤ] ℤ

private def pull (a : Module.End ℤ M) (b : Module.End ℤ N) :
    Module.End ℤ (PairTest M N) where
  toFun c := ((c.comp b).flip.comp a).flip
  map_add' := by intro c d; ext z t; rfl
  map_smul' := by intro r c; ext z t; rfl

private theorem pull_apply (a : Module.End ℤ M) (b : Module.End ℤ N)
    (c : PairTest M N) (z : N) (t : M) : pull a b c z t = c (b z) (a t) := rfl

private theorem pull_inj [IsNoetherian ℤ M] [IsNoetherian ℤ N]
    {a : Module.End ℤ M} {b : Module.End ℤ N}
    (ha : Injective a) (hb : Injective b) : Injective (pull a b) := by
  intro c d e
  ext z t
  obtain ⟨r,p,nr,rp⟩ := multiple ha t
  obtain ⟨s,q,ns,sq⟩ := multiple hb z
  have eq : c (b q) (a p) = d (b q) (a p) :=
    congrArg (fun h : PairTest M N => h q p) e
  rw [rp,sq,map_smul c,map_smul d,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,map_smul] at eq
  simp only [smul_eq_mul] at eq
  exact mul_left_cancel₀ nr (mul_left_cancel₀ ns eq)

private def walk (A : L → Module.End ℤ M) (x : M) (w : List L) :=
  w.foldl (fun z e => A e z) x

private theorem walk_snoc (A : L → Module.End ℤ M) (x : M) (w : List L) (e : L) :
    walk A x (w ++ [e]) = A e (walk A x w) := by
  simp only [walk,List.foldl_append,List.foldl_cons,List.foldl_nil]

private def Clean (w : List L) : Prop := (w.filter fun e => e.1.isNone) = []

/- The submodule of bilinear tests vanishing on a given family of
   blank-free words. Appending a flag gives an endomorphism. -/
private def invisible (A : L → Module.End ℤ M) (B : L → Module.End ℤ N) (x : M) (y : N)
    (P : List L → Prop) : Submodule ℤ (PairTest M N) where
  toAddSubmonoid := ⟨⟨{c | ∀ w, Clean w → P w → c (walk B y w) (walk A x w) = 0},by
    intro c d hc hd w hw hp
    rw [LinearMap.add_apply,LinearMap.add_apply,hc w hw hp,hd w hw hp,add_zero]⟩,
    by intro w _ _; rfl⟩
  smul_mem' := by
    intro r c hc w hw hp
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hc w hw hp,smul_zero]

private abbrev allWords (A : L → Module.End ℤ M) (B : L → Module.End ℤ N) (x : M) (y : N) :=
  invisible A B x y (fun _ => True)

private abbrev badWords (A : L → Module.End ℤ M) (B : L → Module.End ℤ N) (x : M) (y : N)
    (i : K) := invisible A B x y (fun w => F i ∈ w)

variable {A : L → Module.End ℤ M} {B : L → Module.End ℤ N}
    {x : M} {y : N} {i : K} {c : PairTest M N}

private theorem toBad (h : c ∈ allWords A B x y) : c ∈ badWords A B x y i :=
  fun w hw _ => h w hw trivial

private theorem kept (h : c ∈ badWords A B x y i) :
    pull (A (F i)) (B (F i)) c ∈ allWords A B x y := by
  intro w hw _
  have ok : Clean (w ++ [F i]) := by
    unfold Clean at *
    rw [List.filter_append,hw]
    rfl
  have z := h (w ++ [F i]) ok (by simp)
  rwa [walk_snoc,walk_snoc] at z

private theorem prior [IsNoetherian ℤ M] [IsNoetherian ℤ N]
    {a : Module.End ℤ M} {b : Module.End ℤ N}
    {P : List L → Prop} (ha : Injective a) (hb : Injective b)
    (stay : ∀ t ∈ invisible A B x y P, pull a b t ∈ invisible A B x y P)
    (h : pull a b c ∈ invisible A B x y P) : c ∈ invisible A B x y P := by
  have inj : Set.InjOn (pull a b) (⊤ : Submodule ℤ (PairTest M N)) :=
    fun _ _ _ _ e => pull_inj ha hb e
  obtain ⟨d,nd,e⟩ := reverseStep inj le_top stay (Submodule.mem_top) h
  intro w hw hp
  have z := e w hw hp
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left nd

private theorem both_impossible [IsNoetherian ℤ M] [IsNoetherian ℤ N]
    (ha : Injective (A (F i))) (hb : Injective (B (F i)))
    (h : c ∈ badWords A B x y i) (live : c y x ≠ 0) : False := by
  have s (d) (hd : d ∈ allWords A B x y) :
      pull (A (F i)) (B (F i)) d ∈ allWords A B x y := kept (toBad hd)
  exact live (prior ha hb s (kept h) [] rfl trivial)

private theorem undo [IsNoetherian ℤ M] [IsNoetherian ℤ N]
    {a : Module.End ℤ M} {b : Module.End ℤ N}
    {r s : ℤ} {P : List L → Prop}
    (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (ea : Inverse (A (G i)) a r) (eb : Inverse (B (G i)) b s)
    (step : ∀ w, P w → P (w ++ [G i]))
    (h : c ∈ invisible A B x y P) : pull a b c ∈ invisible A B x y P := by
  apply prior ha hb
  · intro d hd w hw hp
    have ok : Clean (w ++ [G i]) := by
      unfold Clean at *
      rw [List.filter_append,hw]
      rfl
    have z := hd (w ++ [G i]) ok (step w hp)
    rwa [walk_snoc,walk_snoc] at z
  · intro w hw hp
    simp only [pull_apply,ea.left,eb.left,map_smul,LinearMap.smul_apply,
      h w hw hp,smul_zero]

/- If the second part of a paired step is a scaled projection E
   and the first part is injective, arbitrary positive powers of
   that step detect exactly what (identity, E) detects. -/
private theorem projected [IsNoetherian ℤ M]
    {a : Module.End ℤ M} {b : Module.End ℤ N} {d : ℤ}
    (ha : Injective a) (nd : d ≠ 0) (sq : ∀ z, b (b z) = d • b z)
    (step : ∀ t ∈ badWords A B x y i, pull a b t ∈ allWords A B x y)
    (h : c ∈ badWords A B x y i) : c (b y) x = 0 := by
  have aux (m : ℕ) : ∀ f ∈ badWords A B x y i, f (b y) ((a ^ (m+1)) x) = 0 := by
    induction m with
    | zero =>
      intro f hf
      rw [zero_add,pow_one]
      exact step f hf [] rfl trivial
    | succ m ih =>
      intro f hf
      have z := ih (pull a b f) (toBad (step f hf))
      rw [pull_apply,sq,map_smul,LinearMap.smul_apply,smul_eq_mul] at z
      rw [pow_succ',mul_apply_eq_comp]
      exact (mul_eq_zero.mp z).resolve_left nd
  exact powersOn ⊤ (fun _ _ _ _ e => ha e) (fun _ _ => Submodule.mem_top)
    (c (b y)) x Submodule.mem_top (fun m => aux m c h)


private def Edit (a b : Module.End ℤ N) : Prop :=
  ∃ (d : ℤ) (p : N) (v : N →ₗ[ℤ] ℤ), d ≠ 0 ∧
    ∀ z, d • b z = d • a z + v z • p

private def Signal (A : L → Module.End ℤ M) (B : L → Module.End ℤ N)
    (i : K) (p : N) (v : N →ₗ[ℤ] ℤ) : Prop :=
  ∀ (u : M) (z : N) (f : PairTest M N), f ∈ badWords A B u z i →
    (f z u ≠ 0 ↔ v z ≠ 0 ∧ f p u ≠ 0)

private theorem inverse_inj [Module.IsTorsionFree ℤ M] {a b : Module.End ℤ M} {d : ℤ}
    (h : Inverse a b d) : Injective b := by
  intro z t eq
  apply smul_right_injective M h.nz
  change d • z = d • t
  rw [← h.right,← h.right,eq]

/- A rank-one correction of a singular matrix, expressed relative to
   the corresponding invertible flag, supplies a one-line reset. -/
private theorem correction [IsNoetherian ℤ M] [Module.IsTorsionFree ℤ N]
    {a : Module.End ℤ M} {b : Module.End ℤ N}
    {d e : ℤ} {p : N} {v : N →ₗ[ℤ] ℤ}
    (ha : Injective a) (nd : d ≠ 0) (ne : e ≠ 0)
    (eq : ∀ z, (d*e) • z = d • b z + v z • p) (vp : v p = d*e)
    (step : ∀ u z, ∀ t ∈ badWords A B u z i, pull a b t ∈ allWords A B u z) :
    Signal A B i p v ∧ b p = 0 ∧ ∀ z, v (b z) = 0 := by
  have kill (z : N) : v (b z) = 0 := by
    have r := congrArg v (eq z)
    simp only [map_smul,map_add,smul_eq_mul,vp] at r
    have h : d * v (b z) = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left nd
  have sq (z : N) : b (b z) = e • b z := by
    apply smul_right_injective N nd
    have r := eq (b z)
    rw [kill,zero_smul,add_zero,mul_smul] at r
    exact r.symm
  have zero : b p = 0 := by
    have r := eq p
    rw [vp] at r
    apply (smul_eq_zero_iff_right nd).mp
    exact add_right_cancel (r.symm.trans (zero_add _).symm)
  refine ⟨?_,zero,kill⟩
  intro u z f hf
  have van := projected ha ne sq (step u z) hf
  have r := congrArg (fun q => f q u) (eq z)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,van,mul_zero,zero_add] at r
  constructor
  · intro non
    exact mul_ne_zero_iff.mp (by rw [← r]; exact mul_ne_zero (mul_ne_zero nd ne) non)
  · rintro ⟨nv,nf⟩ h
    exact mul_ne_zero nv nf (by rw [← r,h,mul_zero])

private theorem reset [IsNoetherian ℤ M] [IsNoetherian ℤ N]
    [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ N]
    (keep : Injective (A (F i))) (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (edit : Edit (B (F i)) (B (G i)))
    (off : c ∈ badWords A B x y i) (live : c y x ≠ 0) :
    ∃ (p : N) (v : N →ₗ[ℤ] ℤ) (q : N) (l : N →ₗ[ℤ] ℤ),
      Signal A B i p v ∧ Signal A B i q l ∧ B (F i) p = 0 ∧
      (∀ z, B (F i) z = 0 → ∃ d k : ℤ, d ≠ 0 ∧ d • z = k • p) ∧
      ∀ z, l (B (F i) z) = 0 := by
  obtain ⟨a,r,ea⟩ := inverse ha
  obtain ⟨b,e,eb⟩ := inverse hb
  obtain ⟨d,q,v,nd,move⟩ := edit
  let p := b q
  let l := v.comp b
  have first (z : N) : (d*e) • z = d • b (B (F i) z) + v z • p := by
    have h := congrArg b (move z)
    rwa [map_smul,eb.left,map_add,map_smul,map_smul,← mul_smul] at h
  have last (z : N) : (d*e) • z = d • B (F i) (b z) + l z • q := by
    have h := move (b z)
    rwa [eb.right,← mul_smul] at h
  have core (z : N) (h : B (F i) z = 0) : (d*e) • z = v z • p := by
    have f := first z
    rwa [h,map_zero,smul_zero,zero_add] at f
  obtain ⟨z,nz,hz⟩ : ∃ z, z ≠ 0 ∧ B (F i) z = 0 := by
    by_contra none
    apply both_impossible keep _ off live
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z h
    by_contra nh
    exact none ⟨z,nh,h⟩
  have vp : v p = d*e := by
    have rel := core z hz
    have vn : v z ≠ 0 := by
      intro h
      exact smul_ne_zero (mul_ne_zero nd eb.nz) nz (by rw [rel,h,zero_smul])
    have test := congrArg v rel
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (d*e)] at test
    exact (mul_left_cancel₀ vn test).symm
  have pre (u t) (f) (hf : f ∈ badWords A B u t i) :
      pull (a.comp (A (F i))) (b.comp (B (F i))) f ∈ allWords A B u t :=
    kept (i := i) (c := pull a b f) (undo (P := fun w => F i ∈ w) ha hb ea eb
      (fun _ hw => List.mem_append.mpr (Or.inl hw)) hf)
  have post (u t) (f) (hf : f ∈ badWords A B u t i) :
      pull ((A (F i)).comp a) ((B (F i)).comp b) f ∈ allWords A B u t :=
    undo (P := fun _ => True) (c := pull (A (F i)) (B (F i)) f) ha hb ea eb
      (fun _ _ => trivial) (kept hf)
  obtain ⟨sig₁,zero,kill⟩ := correction
    (a := a.comp (A (F i))) (b := b.comp (B (F i))) (p := p) (v := v)
    ((inverse_inj ea).comp keep) nd eb.nz first vp pre
  obtain ⟨sig₂,_,_⟩ := correction
    (a := (A (F i)).comp a) (b := (B (F i)).comp b) (p := q) (v := l)
    (keep.comp (inverse_inj ea)) nd eb.nz last
    (show l q = d*e from vp) post
  refine ⟨p,v,q,l,sig₁,sig₂,?_,?_,kill⟩
  · exact inverse_inj eb (show b (B (F i) p) = b 0 by rw [map_zero]; exact zero)
  · exact fun t ht => ⟨d*e,v t,mul_ne_zero nd eb.nz,core t ht⟩


private def word (A : L → Module.End ℤ M) : List L → Module.End ℤ M
  | [] => LinearMap.id
  | e :: w => (word A w).comp (A e)

private theorem word_apply (A : L → Module.End ℤ M) (w : List L) (x : M) :
    word A w x = walk A x w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact ih (A e x)

private def Legal (w : List L) := (w.filter fun e => e.1.isNone).length ≤ 1

private def Reads (A : L → Module.End ℤ M) (B : L → Module.End ℤ N)
    (x : M) (y : N) (C : K → PairTest M N) : Prop :=
  ∀ w, Legal w → ∀ k, C k (walk B y w) (walk A x w) ≠ 0 ↔ good w k

/- After reading a word, a reset is needed only for targets distinct from
   the kept letter that constructs it. These tests are preserved for
   every legal continuation, so the reset can be used repeatedly. -/
private def After (A : L → Module.End ℤ M) (B : L → Module.End ℤ N)
    (C : K → PairTest M N) (i : K) (q : List L) (x : M) (y : N) : Prop :=
  ∀ w, Legal (q ++ w) → ∀ k, k ≠ i →
    (C k (walk B y w) (walk A x w) ≠ 0 ↔ good (q ++ w) k)

variable {C : K → PairTest M N} {q : List L} {k : K} {p : N} {v : N →ₗ[ℤ] ℤ}

private theorem start (h : Reads A B x y C) (i : K) : After A B C i [] x y :=
  fun w hw k _ => h w hw k

private theorem advance (h : After A B C i q x y) (e : L) :
    After A B C i (q ++ [e]) (A e x) (B e y) := by
  intro w hw k hk
  rw [List.append_assoc,List.singleton_append] at hw ⊢
  exact h (e :: w) hw k hk

private theorem peek (h : After A B C i q x y) (l : Legal q) (hk : k ≠ i) :
    C k y x ≠ 0 ↔ good q k := by
  simpa only [List.append_nil,walk,List.foldl_nil] using
    h [] (by simpa only [List.append_nil] using l) k hk

private theorem off_target (h : After A B C i q x y)
    (w : List L) (hw : Legal (q ++ w)) (hk : k ≠ i) :
    pull (word A w) (word B w) (C k) ∈ badWords A B x y i := by
  intro t ht hi
  rw [pull_apply,word_apply,word_apply]
  have ok : Legal (q ++ (t ++ w)) := by
    unfold Legal at *
    unfold Clean at ht
    rw [List.filter_append,List.filter_append,ht,List.nil_append]
    rwa [List.filter_append] at hw
  by_contra live
  have yes := (h (t ++ w) ok k hk).mp (by
    simpa only [walk,List.foldl_append] using live)
  have impossible := yes (F i) (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hi))))
  exact hk (Option.some.inj (impossible.resolve_left (by simp))).symm

private theorem pass (h : After A B C i q x y) (sig : Signal A B i p v)
    (w : List L) (hw : Legal (q ++ w)) (hk : k ≠ i) :
    v y ≠ 0 ∧ C k (walk B p w) (walk A x w) ≠ 0 ↔ good (q ++ w) k := by
  have z := sig x y _ (off_target h w hw hk)
  simp only [pull_apply,word_apply] at z
  exact z.symm.trans (h w hw k hk)

private theorem changeState (h : After A B C i q x y) (sig : Signal A B i p v)
    (nz : v y ≠ 0) : After A B C i q x p := by
  intro w hw k hk
  exact (and_iff_right nz).symm.trans (pass h sig w hw hk)

private theorem restore (h : After A B C i q x y) (sig : Signal A B i p v)
    (hw : Legal q) (hk : k ≠ i) (g : good q k) :
    v y ≠ 0 ∧ After A B C i q x p := by
  have nz := ((pass h sig [] (by simpa only [List.append_nil] using hw) hk).mpr
    (by simpa only [List.append_nil] using g)).1
  exact ⟨nz,changeState h sig nz⟩

private theorem firstReset [IsNoetherian ℤ M] [IsNoetherian ℤ N]
    [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ N] (h : Reads A B x y C)
    (keep : Injective (A (F i))) (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (edit : Edit (B (F i)) (B (G i))) (hk : k ≠ i) :
    ∃ (p : N) (v : N →ₗ[ℤ] ℤ) (r : N) (l : N →ₗ[ℤ] ℤ),
      Signal A B i p v ∧ Signal A B i r l ∧ B (F i) p = 0 ∧
      (∀ z, B (F i) z = 0 → ∃ d k : ℤ, d ≠ 0 ∧ d • z = k • p) ∧
      (∀ z, l (B (F i) z) = 0) ∧ After A B C i [] x p := by
  have h0 := start h i
  have legal : Legal ([] ++ []) := by simp [Legal]
  obtain ⟨p,v,r,l,s,t,z,ker,kill⟩ := reset keep ha hb edit (off_target h0 [] legal hk)
    ((peek h0 (by simp [Legal]) hk).mpr (by simp [good]))
  exact ⟨p,v,r,l,s,t,z,ker,kill,(restore h0 s (by simp [Legal]) hk (by simp [good])).2⟩

/- Compress simultaneously for every flag, using a word whose
   kernel is maximal among products of nonblank flags. -/
private def Flags (w : List L) := ∀ e ∈ w, ∃ i, e = G i

private theorem flags_clean {w : List L} (h : Flags w) : Clean w := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨i,rfl⟩ := h e he
  simp

private def shrink (H : EndW n) (B : L → EndW n) (e : L) :
    Module.End ℤ (LinearMap.range H) :=
  H.rangeRestrict.comp ((B e).comp (LinearMap.range H).subtype)

private theorem word_append (B : L → EndW n) (w t : List L) (y : W n) :
    word B (w ++ t) y = word B t (word B w y) := by
  simp only [word_apply,walk,List.foldl_append]

private theorem choose_flags (B : L → EndW n) :
    ∃ w, Flags w ∧ ∀ i, Injective (shrink (word B w) B (G i)) := by
  let family : Set (Submodule ℤ (W n)) :=
    {s | ∃ w, Flags w ∧ s = LinearMap.ker (word B w)}
  have existsOne : family.Nonempty := ⟨_,[],by simp [Flags],rfl⟩
  obtain ⟨_,⟨w,fw,rfl⟩,maximal⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ (W n)) family existsOne
  refine ⟨w,fw,?_⟩
  intro i
  have longer : Flags (w ++ [G i] ++ w) := by
    intro e mem
    rcases List.mem_append.mp mem with left | right
    · rcases List.mem_append.mp left with a | b
      · exact fw e a
      · exact ⟨i,List.mem_singleton.mp b⟩
    · exact fw e right
  have rel (z : W n) :
      word B (w ++ [G i] ++ w) z = word B w (B (G i) (word B w z)) := by
    rw [word_append,word_append]
    rfl
  have sub : LinearMap.ker (word B w) ≤ LinearMap.ker (word B (w ++ [G i] ++ w)) := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [rel,hz,map_zero,map_zero]
  have eq := eq_of_le_of_not_lt sub (maximal _ ⟨_,longer,rfl⟩)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨a,ha⟩ := z.property
  have vanish : word B w (B (G i) (z : W n)) = 0 :=
    congrArg (fun u : LinearMap.range (word B w) => u.val) hz
  apply Subtype.ext
  change (z : W n) = 0
  rw [← ha,← LinearMap.mem_ker,eq,LinearMap.mem_ker,rel,ha]
  exact vanish

private theorem wide_inj {a : EndV} (h : ¬Small a) : Injective a := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  by_contra nz
  exact h (small_of_ker nz hz)

private theorem flag_product {A : L → EndV} {w : List L} (h : Flags w)
    (wide : ∀ i, Injective (A (G i))) : Injective (word A w) := by
  induction w with
  | nil => exact fun _ _ e => e
  | cons e w ih =>
    obtain ⟨i,rfl⟩ := h e (by simp)
    exact (ih (fun l hl => h l (List.mem_cons_of_mem _ hl))).comp (wide i)

private theorem filter_lift {w : List L} (h : Flags w) (t : List L) :
    (t.flatMap (fun e => e :: w)).filter (fun e => e.1.isNone) =
      t.filter (fun e => e.1.isNone) := by
  have clear := flags_clean h
  unfold Clean at clear
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons,List.filter_cons,clear]
    split <;> rfl

private theorem good_lift {w : List L} (h : Flags w) (t : List L) (k : K) :
    good (w ++ (t.flatMap fun e => e :: w)) k ↔ good t k := by
  have flag : good w k := by
    intro e he
    obtain ⟨i,rfl⟩ := h e he
    exact Or.inl rfl
  constructor
  · intro test e he
    exact test e (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e,he,by simp⟩)))
  · intro test e he
    rcases List.mem_append.mp he with left | right
    · exact flag e left
    obtain ⟨l,hl,el⟩ := List.mem_flatMap.mp right
    rcases List.mem_cons.mp el with rfl | old
    · exact test _ hl
    · exact flag e old

private theorem lifted {w : List L} (f : N → M)
    (step : ∀ e z, f (B e z) = word A w (A e (f z)))
    (y : N) (t : List L) :
    f (walk B y t) = walk A (f y) (t.flatMap fun e => e :: w) := by
  induction t generalizing y with
  | nil => rfl
  | cons e t ih =>
    change f (walk B (B e y) t) = _
    rw [ih,step,word_apply,List.flatMap_cons]
    simp only [walk,List.foldl_append,List.foldl_cons]

private theorem reduced {A : L → EndV} {B : L → EndW n} {x : V} {y : W n}
    {C : Out n} {w : List L} (h : Forward A B x y C) (fw : Flags w) :
    Reads (fun l => (word A w).comp (A l)) (shrink (word B w) B)
      (word A w x) ((word B w).rangeRestrict y)
      (fun k => (C k).comp (LinearMap.range (word B w)).subtype) := by
  intro t legal k
  have clear := flags_clean fw
  unfold Clean at clear
  have ok : Legal (w ++ (t.flatMap fun e => e :: w)) := by
    unfold Legal
    rw [List.filter_append,clear,List.nil_append,filter_lift fw]
    exact legal
  have hx : walk (fun l => (word A w).comp (A l)) (word A w x) t =
      go A x (w ++ (t.flatMap fun e => e :: w)) := by
    have e := lifted (A := A) (B := fun l => (word A w).comp (A l))
      (w := w) id (fun _ _ => rfl) (word A w x) t
    simpa only [id_eq,word_apply,walk,go,List.foldl_append] using e
  have hy : (LinearMap.range (word B w)).subtype
      (walk (shrink (word B w) B) ((word B w).rangeRestrict y) t) =
      runB B y (w ++ (t.flatMap fun e => e :: w)) := by
    have e := lifted (A := B) (B := shrink (word B w) B)
      (w := w) (LinearMap.range (word B w)).subtype (fun _ _ => rfl)
        ((word B w).rangeRestrict y) t
    change _ = walk B (word B w y) (t.flatMap fun e => e :: w) at e
    simpa only [word_apply,walk,runB,List.foldl_append] using e
  rw [LinearMap.comp_apply,hx,hy,h _ ok k,good_lift fw]


private theorem lift_rank {B : L → EndW n} (H : EndW n) {e f : L}
    {u : W n} {v : W n →ₗ[ℤ] ℤ} (h : ∀ z, B f z = B e z + v z • u) :
    ∃ (a : LinearMap.range H) (b : LinearMap.range H →ₗ[ℤ] ℤ),
      ∀ z, shrink H B f z = shrink H B e z + b z • a := by
  refine ⟨H.rangeRestrict u,v.comp (LinearMap.range H).subtype,?_⟩
  intro z
  apply Subtype.ext
  change H (B f z) = H (B e z) + v z • H u
  rw [h,map_add,map_smul]


end Reset

/- All changes below have rank at most one. They may be zero. -/
def Change {N : Type} [AddCommGroup N] (T R : Module.End ℤ N) : Prop :=
  ∃ (a : N) (b : N →ₗ[ℤ] ℤ), ∀ z, R z = T z + b z • a

structure Side {N : Type} [AddCommGroup N] (B : L → Module.End ℤ N) : Prop where
  mark : Change (B D) (B U)
  colour : ∀ i, Change (B D) (B (F i))
  flag : ∀ i, Change (B (F i)) (B (G i))

structure Splits (A : L → EndV) (u : V) (v : Test) : Prop where
  mark : ∀ z, A U z = A D z + v z • u
  colour : ∀ i, Change (A D) (A (F i))
  flag : ∀ i,
    (∃ l : Test, ∀ z, A (G i) z = A (F i) z + l z • u) ∨
    (∃ a : V, ∀ z, A (G i) z = A (F i) z + v z • a)

private theorem Change.lift {P M : EndV} (h : Change P M) (H : EndV) :
    Change (H.comp P) (H.comp M) := by
  obtain ⟨l,r,step⟩ := h
  exact ⟨H l,r,fun z => by simp only [LinearMap.comp_apply,step,map_add,map_smul]⟩

private theorem Along.trans {x y z : V} (h : Along x y) (t : Along y z) : Along x z :=
  fun f hf => t f (h f hf)

private theorem Along.move {x y : V} (h : Along x y) {P : EndV} (hy : P y ≠ 0) :
    P x ≠ 0 := fun e => hy (line_of_zero (h.map P) e)

private theorem Along.live {x y : V} (h : Along x y) {f : Test} (hy : f y ≠ 0) :
    f x ≠ 0 := fun e => hy (h f e)

private theorem kernel {P : EndV} {x y z : V} (px : P x ≠ 0) (ny : y ≠ 0)
    (py : P y = 0) (pz : P z = 0) : Along y z := by
  obtain ⟨f,nf⟩ := separate px
  exact sameKer (p := x) (f := f.comp P) nf ny
    (by rw [LinearMap.comp_apply,py,map_zero]) (by rw [LinearMap.comp_apply,pz,map_zero])

private theorem rank {a : V} {b : Test} {T : EndV} (h : ∀ z, T z = b z • a) :
    Small T := by
  intro x nx y f hf
  have nb : b x ≠ 0 := by
    intro e
    exact nx (by rw [h,e,zero_smul])
  rw [h,map_smul,smul_eq_mul] at hf
  rw [h,map_smul,(mul_eq_zero.mp hf).resolve_left nb,smul_zero]

/- If the blank kills a vector on which a neighbouring singular
   colour is live, both images lie on the same line. -/
private theorem share {P M : EndV} {x : V} (adj : Change P M) (s : Small M)
    (px : P x = 0) (mx : M x ≠ 0) (z : V) : Along (M x) (P z) := by
  obtain ⟨a,b,t⟩ := adj
  have reduce : M x = b x • a := by rw [t,px,zero_add]
  have nb : b x ≠ 0 := by
    intro e
    exact mx (reduce.trans (by rw [e,zero_smul]))
  intro f hf
  have vanish := s x mx z f hf
  rw [reduce,map_smul,smul_eq_mul] at hf
  rw [t,map_add,map_smul,(mul_eq_zero.mp hf).resolve_left nb,smul_zero,add_zero] at vanish
  exact vanish
namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

private theorem shrinkSide {B : L → EndW n} (b : Side B) (H : EndW n) :
    Side (shrink H B) := by
  have move (e f : L) (h : Change (B e) (B f)) :
      Change (shrink H B e) (shrink H B f) := by
    obtain ⟨_,_,step⟩ := h
    exact lift_rank (B := B) H step
  exact ⟨move D U b.mark,fun i => move D (F i) (b.colour i),
    fun i => move (F i) (G i) (b.flag i)⟩

private theorem makeEdit {P Q : Module.End ℤ N} (e : Change P Q) : Edit P Q := by
  obtain ⟨p,r,step⟩ := e
  exact ⟨1,p,r,one_ne_zero,fun z => by rw [one_smul,one_smul,step]⟩

private theorem notInjective {P : EndV} (h : ¬Injective P) : Small P := by
  by_contra wide
  exact h (wide_inj wide)

private theorem nonzero {T : EndV} {x : V} (inj : Injective T) (nx : x ≠ 0) :
    T x ≠ 0 := fun h => nx (inj (h.trans (map_zero T).symm))

private theorem pullLine {T : EndV} {x y : V} (inj : Injective T)
    (h : Along (T x) (T y)) : Along x y := by
  obtain ⟨S,d,t⟩ := inverse inj
  intro f e
  have r : f (S (T x)) = 0 := by rw [t.left,map_smul,e,smul_zero]
  have s := h (f.comp S) r
  rw [LinearMap.comp_apply,t.left,map_smul,smul_eq_mul] at s
  exact (mul_eq_zero.mp s).resolve_left t.nz

private theorem alive (h : Reads A B x y C) (i : K) : A (F i) x ≠ 0 :=
  liveV ((h [F i] (by simp [Legal,F]) i).mpr (by simp [good,F]))

private theorem again (h : Reads A B x y C) (i : K) :
    A (F i) (A (F i) x) ≠ 0 :=
  liveV ((h [F i,F i] (by simp [Legal,F]) i).mpr (by simp [good,F]))

private theorem checkMark (h : Reads A B x y C) (i : K) :
    A (F i) (A U (A (F i) x)) ≠ 0 :=
  liveV ((h [F i,U,F i] (by simp [Legal,F,U]) i).mpr (by simp [good,F,U]))

private structure Axes (A : L → EndV) (x : V) (f g : Test) (j k : K) : Prop where
  red : f (A (F j) x) ≠ 0
  blue : g (A (F k) x) ≠ 0
  redOff : f (A (F k) x) = 0
  blueOff : g (A (F j) x) = 0
  rb : A (F j) (A (F k) x) = 0
  br : A (F k) (A (F j) x) = 0

private theorem Axes.zero {f g : Test} (d : Axes A x f g j k) {z : V}
    (zf : f z = 0) (zg : g z = 0) : z = 0 := by
  by_contra nz
  have dep := sameKer d.red (liveV d.blue) d.redOff zf
  exact d.blue ((dep.symm nz) g zg)

private theorem Axes.cover {f g : Test} (d : Axes A x f g j k) {z : V} {r : Test}
    (fj : A (F j) z ≠ 0) (fk : A (F k) z ≠ 0)
    (rj : r (A (F j) z) = 0) (rk : r (A (F k) z) = 0) (t : V) : r t = 0 :=
  plane d.red d.redOff (liveV d.blue)
    (small_of_ker (liveV d.blue) d.rb z fj x r rj)
    (small_of_ker (liveV d.red) d.br z fk x r rk) t

private theorem Axes.blank {f g : Test} (d : Axes A x f g j k) {z : V}
    (col : ∀ l, Change (A D) (A (F l))) (keep : Injective (A (F i)))
    (fj : A (F j) z ≠ 0) (fk : A (F k) z ≠ 0) : A D z ≠ 0 := by
  intro zero
  have r := small_of_ker (liveV d.blue) d.rb
  have s := small_of_ker (liveV d.red) d.br
  have dead (t : V) : A D t = 0 := d.zero
    ((s x (liveV d.blue) z).trans (share (col k) s zero fk t) f d.redOff)
    ((r x (liveV d.red) z).trans (share (col j) r zero fj t) g d.blueOff)
  obtain ⟨a,b,t⟩ := col i
  have slim : Small (A (F i)) := rank (a := a) (b := b) (fun u => by rw [t,dead,zero_add])
  have line := pullLine keep (slim _ (nonzero keep (liveV d.blue)) (A (F j) x))
  exact d.red (line f d.redOff)

private theorem dark {q : List L} {p : N} {v : N →ₗ[ℤ] ℤ} {z : V} {s : N}
    (h : After A B C i q z s) (sig : Signal A B i p v)
    (basis : Axes A x (C j p) (C k p) j k)
    (hj : j ≠ i) (hk : k ≠ i)
    (ok : Legal q) (bad : ∀ m, m ≠ i → ¬good q m) (live : v s ≠ 0) :
    z = 0 := by
  have changed := changeState h sig live
  have vanish (m : K) (hm : m ≠ i) : C m p z = 0 :=
    Classical.byContradiction fun e => bad m hm ((peek changed ok hm).mp e)
  exact basis.zero (vanish j hj) (vanish k hk)

private theorem axes {p : N} {v : N →ₗ[ℤ] ℤ}
    (init : After A B C i [] x p) (sig : Signal A B i p v)
    (hj : j ≠ i) (hk : k ≠ i) (ne : j ≠ k) : Axes A x (C j p) (C k p) j k := by
  have legal (t : K) : Legal [F t] := by simp [Legal,F]
  have ok (t : K) : good [F t] t := by simp [good,F]
  obtain ⟨vj,hj'⟩ := restore (advance init (F j)) sig (legal j) hj (ok j)
  obtain ⟨vk,hk'⟩ := restore (advance init (F k)) sig (legal k) hk (ok k)
  have red := (peek hj' (legal j) hj).mpr (ok j)
  have blue := (peek hk' (legal k) hk).mpr (ok k)
  have roff : C j p (A (F k) x) = 0 := by
    by_contra e
    have z := (peek hk' (legal k) hj).mp e
    exact ne.symm (by simpa [good,F] using z)
  have boff : C k p (A (F j) x) = 0 := by
    by_contra e
    have z := (peek hj' (legal j) hk).mp e
    exact ne (by simpa [good,F] using z)
  have cross {q : List L} {z : V} (hz : After A B C i q z p)
      (bad : ∀ m, ¬good q m) (ok : Legal q) : z = 0 := by
    by_contra nz
    have miss (m : K) (hm : m ≠ i) : C m p z = 0 :=
      Classical.byContradiction fun e => bad m ((peek hz ok hm).mp e)
    have dep := sameKer red (liveV blue) roff (miss j hj)
    exact blue (dep.symm nz (C k p) (miss k hk))
  refine ⟨red,blue,roff,boff,?_,?_⟩
  · apply cross (changeState (advance hk' (F j)) sig vj)
    · intro m h
      have pair : k = m ∧ j = m := by simpa [good,F] using h
      exact ne (pair.2.trans pair.1.symm)
    · simp [Legal,F]
  · apply cross (changeState (advance hj' (F k)) sig vk)
    · intro m h
      have pair : j = m ∧ k = m := by simpa [good,F] using h
      exact ne (pair.1.trans pair.2.symm)
    · simp [Legal,F]

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

/- An invertible transition cannot send three consecutive points
   into a union of two lines missing the starting point. -/
private theorem escape {J P Q : EndV} (inj : Injective J) (p : P x ≠ 0) (q : Q x ≠ 0) :
    ∃ t, (t = J x ∨ t = J (J x) ∨ t = J (J (J x))) ∧ P t ≠ 0 ∧ Q t ≠ 0 := by
  by_contra fail
  have nx : x ≠ 0 := by
    intro e
    exact p (by rw [e,map_zero])
  have step (t : V) (ht : t = J x ∨ t = J (J x) ∨ t = J (J (J x))) :
      P t = 0 ∨ Q t = 0 := by
    by_cases h : P t = 0
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun e => fail ⟨t,ht,h,e⟩)
  have miss (t : V) (ht : t = J x ∨ t = J (J x) ∨ t = J (J (J x))) :
      ¬ Along t x := by
    intro e
    exact (step t ht).elim (e.move p) (e.move q)
  have first {R : EndV} (r : R x ≠ 0) (a : R (J x) = 0)
      (b : R (J (J x)) = 0) : False :=
    miss _ (Or.inl rfl) (pullLine inj (kernel r (nonzero inj (nonzero inj nx)) b a))
  have second {R : EndV} (r : R x ≠ 0) (a : R (J (J x)) = 0)
      (b : R (J (J (J x))) = 0) : False :=
    miss _ (Or.inl rfl) (pullLine inj (pullLine inj
      (kernel r (nonzero inj (nonzero inj (nonzero inj nx))) b a)))
  have third {R : EndV} (r : R x ≠ 0) (a : R (J x) = 0)
      (b : R (J (J (J x))) = 0) : False :=
    miss _ (Or.inr (Or.inl rfl)) (pullLine inj
      (kernel r (nonzero inj (nonzero inj (nonzero inj nx))) b a))
  have last := step _ (Or.inr (Or.inr rfl))
  rcases step _ (Or.inl rfl) with a | a
  · rcases step _ (Or.inr (Or.inl rfl)) with b | b
    · exact first p a b
    · exact last.elim (third p a) (second q b)
  · rcases step _ (Or.inr (Or.inl rfl)) with b | b
    · exact last.elim (second p b) (third q a)
    · exact first q a b

private theorem later {w : List L} (h : Reads A B x y C) (i : K) :
    After A B C i w (walk A x w) (walk B y w) := by
  intro t ht k _
  simpa only [walk,List.foldl_append] using h (w ++ t) ht k

private theorem identify {p : N} {v : N →ₗ[ℤ] ℤ} {w : List L} {e : L}
    (sig : Signal A B i p v) (basis : Axes A x (C j p) (C k p) j k)
    (hj : j ≠ i) (hk : k ≠ i) (clean : Clean w) (inc : F i ∈ w)
    (h : Reads A B x y C) (change : Change (B D) (B e))
    (atY : v (B D y) = 0) (atZ : v (B D (walk B y w)) = 0)
    (legal : Legal [e]) {l : K} (hl : l ≠ i) (ok : good [e] l)
    (nz : A e (walk A x w) ≠ 0) : B e (walk B y w) = B D (walk B y w) := by
  have hit : v (B e y) ≠ 0 := (restore (advance (start h i) e) sig legal hl ok).1
  have miss : v (B e (walk B y w)) = 0 := by
    by_contra live
    apply nz
    apply dark (advance (later (w := w) h i) e) sig basis hj hk _ _ live
    · unfold Clean at clean
      simpa only [Legal,List.filter_append,clean,List.nil_append] using legal
    · intro m hm g
      have eq := g (F i) (List.mem_append.mpr (Or.inl inc))
      exact hm (Option.some.inj (eq.resolve_left (by simp))).symm
  obtain ⟨a,b,t⟩ := change
  rw [t,map_add,atY,zero_add,map_smul,smul_eq_mul] at hit
  rw [t,map_add,atZ,zero_add,map_smul,smul_eq_mul] at miss
  rw [t,(mul_eq_zero.mp miss).resolve_right (right_ne_zero_of_mul hit),zero_smul,add_zero]

variable [IsNoetherian ℤ N] [Module.IsTorsionFree ℤ N]

/- Resetting the second reader with a putative invertible colour
   leaves two independent axes on the first. After a short nonempty
   word of that colour, every step live on the first reader must
   agree with the blank on the second reader. -/
private theorem needSmall (h : Reads A B x y C)
    (a : ∀ l, Change (A D) (A (F l))) (b : Side B)
    (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (hj : j ≠ i) (hk : k ≠ i) (ne : j ≠ k) (keep : Injective (A (F i))) :
    False := by
  obtain ⟨p,v,_,_,sig,_,_,_,_,init⟩ :=
    firstReset h keep ha hb (makeEdit (b.flag i)) hj
  have basis := axes init sig hj hk ne
  have atY : v (B D y) = 0 := by
    by_contra live
    have e := dark (advance (start h i) D) sig basis hj hk (by simp [Legal,D])
      (by intro m _; simp [good,D]) live
    exact basis.blank a keep (alive h j) (alive h k) e
  obtain ⟨w,clean,inc,goodW,fj,fk⟩ : ∃ w, Clean w ∧ F i ∈ w ∧ good w i ∧
      A (F j) (walk A x w) ≠ 0 ∧ A (F k) (walk A x w) ≠ 0 := by
    obtain ⟨t,ht,tj,tk⟩ := escape keep (alive h j) (alive h k)
    rcases ht with rfl | rfl | rfl
    · exact ⟨[F i],by simp [Clean,F],by simp,by simp [good,F],tj,tk⟩
    · exact ⟨[F i,F i],by simp [Clean,F],by simp,by simp [good,F],tj,tk⟩
    · exact ⟨[F i,F i,F i],by simp [Clean,F],by simp,by simp [good,F],tj,tk⟩
  have legal (e : L) : Legal (w ++ [e]) := by
    unfold Clean at clean
    unfold Legal
    rw [List.filter_append,clean,List.nil_append]
    exact (List.length_filter_le _ _).trans (by simp)
  have atZ : v (B D (walk B y w)) = 0 := by
    by_contra live
    have e := dark (advance (later (w := w) h i) D) sig basis hj hk (legal D)
      (by intro m _ g; simpa [D] using g D (by simp)) live
    exact basis.blank a keep fj fk e
  let f := C i (B D (walk B y w))
  have hit : f (A U (walk A x w)) ≠ 0 := by
    have z := (h (w ++ [U]) (legal U) i).mpr (by
      intro e he
      rcases List.mem_append.mp he with hw | hu
      · exact goodW e hw
      · exact Or.inl (by rw [List.mem_singleton.mp hu]))
    rw [walk_snoc,walk_snoc] at z
    rw [identify sig basis hj hk clean inc h b.mark atY atZ (by simp [Legal,U]) hj
      (by simp [good,U]) (liveV z)] at z
    exact z
  have part (m : K) (hm : m ≠ i) (nz : A (F m) (walk A x w) ≠ 0) :
      f (A (F m) (walk A x w)) = 0 := by
    by_contra e
    have eq := identify sig basis hj hk clean inc h (b.colour m) atY atZ (by simp [Legal,F])
      hm (by simp [good,F]) nz
    have bad := h (w ++ [F m]) (legal (F m)) i
    rw [walk_snoc,walk_snoc,eq] at bad
    exact hm (Option.some.inj (((bad.mp e) (F m) (by simp)).resolve_left (by simp)))
  exact hit (basis.cover fj fk (part j hj fj) (part k hk fk) _)

end Reset

/- Three active blank tests give a geometric obstruction in the
   plane. Every wrong entry must vanish on one of P or Q. Neither
   can vanish twice off the diagonal in one row or column. Thus
   the two matrices cyclically permute the same three lines. -/
namespace Cycle
variable {P Q : EndV} {z : K → V} {f : K → Test} {i j k : K}

structure Switch (P Q : EndV) (z : K → V) (f : K → Test) : Prop where
  one : ∀ i, f i (P (z i)) ≠ 0
  two : ∀ i, f i (Q (z i)) ≠ 0
  miss : ∀ i j, i ≠ j → f j (P (z i)) = 0 ∨ f j (Q (z i)) = 0

private theorem Switch.flip (s : Switch P Q z f) : Switch Q P z f :=
  ⟨s.two,s.one,fun i j ne => (s.miss i j ne).symm⟩

private theorem Switch.nz (s : Switch P Q z f) (i : K) : z i ≠ 0 :=
  liveV (f := (f i).comp P) (s.one i)

private theorem Switch.column (s : Switch P Q z f) (jk : j ≠ k)
    (a : f j (P (z i)) = 0) : f k (P (z i)) ≠ 0 := by
  intro b
  rcases s.miss k j jk.symm with h | h
  · exact s.one k (sameKer (s.one j) (liveV (s.one i)) a h (f k) b)
  · exact s.two k (sameKer (s.one j) (liveV (s.one i)) a h (f k) b)

private theorem Switch.row (s : Switch P Q z f) (ij : i ≠ j)
    (a : f k (P (z i)) = 0) : f k (P (z j)) ≠ 0 := by
  intro b
  have dep := sameKer (p := z k) (f := (f k).comp P) (x := z i) (y := z j)
    (s.one k) (s.nz i) a b
  rcases s.miss i j ij with h | h
  · exact s.one j ((dep.map P) (f j) h)
  · exact s.two j ((dep.map Q) (f j) h)

private theorem Switch.next (s : Switch P Q z f) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (start : f j (P (z i)) = 0) :
    f k (P (z j)) = 0 ∧ f k (Q (z i)) = 0 := by
  have eq := (s.miss i k ki.symm).resolve_left (s.column jk start)
  exact ⟨(s.miss j k jk).resolve_right (s.flip.row ij eq),eq⟩

/- Scaling the change of coordinates avoids division. For an
   integer rank-one edit of d times the identity, the coefficient
   of the edit in its cube is strictly positive when d is nonzero. -/
private theorem Switch.loop (s : Switch P Q z f) (a : Change P Q)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (start : f j (P (z i)) = 0) : False := by
  have inj : Function.Injective P := by
    apply Reset.wide_inj
    intro small
    exact s.one j (small _ (liveV (s.one i)) (z j) (f j) start)
  obtain ⟨u,v,step⟩ := a
  obtain ⟨d,w,nd,pw⟩ := Reset.multiple inj u
  let R : EndV := d • LinearMap.id + v.smulRight w
  have form (t : V) : R t = d • t + v t • w := rfl
  have eq (t : V) : P (R t) = d • Q t := by
    rw [form,map_add,map_smul,map_smul,pw,step,smul_add,smul_comm (v t) d]
  have move {l m n : K} (h : f n (P (z m)) = 0) (e : f n (Q (z l)) = 0) :
      Along (z m) (R (z l)) := by
    apply sameKer (p := z n) (f := (f n).comp P) (s.one n) (s.nz m) h
    rw [LinearMap.comp_apply,eq,map_smul,e,smul_zero]
  obtain ⟨p1,q1⟩ := s.next ij jk ki start
  obtain ⟨p2,q2⟩ := s.next jk ki ij p1
  obtain ⟨_,q3⟩ := s.next ki ij jk p2
  have full : Along (z i) (R (R (R (z i)))) :=
    (move start q3).trans (((move p2 q2).trans ((move p1 q1).map R)).map R)
  let g := (f j).comp P
  have zero : g (z i) = 0 := start
  have non : g (R (z i)) ≠ 0 := by
    change f j (P (R (z i))) ≠ 0
    rw [eq,map_smul,smul_eq_mul]
    exact mul_ne_zero nd (s.flip.column jk.symm q1)
  have cube : g (R (R (R (z i)))) =
      (3*d^2 + 3*d*v w + (v w)^2) * g (R (z i)) := by
    simp only [form,map_add,map_smul,smul_eq_mul,zero]
    ring
  have factor : 3*d^2 + 3*d*v w + (v w)^2 ≠ 0 := by
    intro e
    have pos := sq_pos_of_ne_zero nd
    have nn := sq_nonneg (3*d + 2*v w)
    linarith
  exact mul_ne_zero factor non (cube.symm.trans (full g zero))

theorem impossible (s : Switch P Q z f) (a : Change P Q) : False := by
  rcases s.miss 0 1 (by decide) with h | h
  · exact s.loop (k := 2) a (by decide) (by decide) (by decide) h
  have other := (s.miss 0 2 (by decide)).resolve_right
    (s.flip.column (by decide : (1 : K) ≠ 2) h)
  exact s.loop (k := 1) a (by decide) (by decide) (by decide) other

end Cycle

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

/- An optional extra flag on either side of the middle of a word. -/
private def op (T : L → Module.End ℤ N) : Option K → Module.End ℤ N
  | none => LinearMap.id
  | some i => T (G i)

private def tag : Option K → List L
  | none => []
  | some i => [G i]

private theorem walkTag (T : L → Module.End ℤ N) (t : N) (u : Option K) :
    walk T t (tag u) = op T u t := by cases u <;> rfl

private theorem walkJoin (T : L → Module.End ℤ N) (t : N) (u w : List L) :
    walk T t (u ++ w) = walk T (walk T t u) w := by simp only [walk,List.foldl_append]

private theorem tagClear (a : Option K) : (tag a).filter (fun e => e.1.isNone) = [] := by
  cases a <;> simp [tag,G]

private theorem tagGood (a : Option K) (j : K) : good (tag a) j := by
  cases a <;> simp [tag,good,G]

private theorem goodJoin (w t : List L) (j : K) :
    good (w ++ t) j ↔ good w j ∧ good t j := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append.mpr (Or.inl he)),
      fun e he => h e (List.mem_append.mpr (Or.inr he))⟩
  · rintro ⟨a,b⟩ e he
    exact (List.mem_append.mp he).elim (a e) (b e)

private def test (A : L → EndV) (B : L → Module.End ℤ N) (x : V)
    (C : K → N →ₗ[ℤ] Test) (j : K) (r : Option K) : N →ₗ[ℤ] ℤ :=
  ((C j).flip (A (F j) x)).comp ((B (F j)).comp (op B r))

private structure Data (A : L → EndV) (B : L → Module.End ℤ N)
    (x : V) (y : N) (C : K → N →ₗ[ℤ] Test) : Prop where
  read : Reads A B x y C
  slim : ∀ i, Small (A (F i))

private theorem Data.path (d : Data A B x y C) (i j : K) (l r : Option K)
    (w : List L) (hw : Legal w) :
    A (F j) (op A r (walk A (op A l (A (F i) x)) w)) ≠ 0 ∧
      test A B x C j r (walk B (op B l (B (F i) y)) w) ≠ 0 ↔
      i = j ∧ good w j := by
  have legal : Legal ([F i] ++ tag l ++ w ++ tag r ++ [F j]) := by
    simpa only [Legal,List.filter_append,tagClear,List.nil_append,List.append_nil,
      show [F i].filter (fun e => e.1.isNone) = [] from rfl,
      show [F j].filter (fun e => e.1.isNone) = [] from rfl] using hw
  have h := d.read _ legal j
  simp only [walkJoin,walkTag,goodJoin,tagGood,and_true,
    show good [F i] j ↔ i = j by simp [good,F],
    show good [F j] j by simp [good,F]] at h
  let z := op A r (walk A (op A l (A (F i) x)) w)
  let s := op B r (walk B (op B l (B (F i) y)) w)
  change C j (B (F j) s) (A (F j) z) ≠ 0 ↔ _ at h
  change A (F j) z ≠ 0 ∧ C j (B (F j) s) (A (F j) x) ≠ 0 ↔ _
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨nz,hit⟩ e
    exact hit (d.slim j _ nz x _ e)
  · intro hit
    exact ⟨liveV hit,fun e => hit (d.slim j x (alive d.read j) z _ e)⟩

private theorem Data.blank (d : Data A B x y C) (i j : K) (l r : Option K)
    (live : A (F j) (op A r (A D (op A l (A (F i) x)))) ≠ 0) :
    test A B x C j r (B D (op B l (B (F i) y))) = 0 := by
  by_contra e
  have bad := ((d.path i j l r [D] (by simp [Legal,D])).mp ⟨live,e⟩).2
  simp [good,D] at bad

private theorem Data.mark (d : Data A B x y C) (i j : K) (l r : Option K) :
    A (F j) (op A r (A U (op A l (A (F i) x)))) ≠ 0 ∧
      test A B x C j r (B U (op B l (B (F i) y))) ≠ 0 ↔ i = j :=
  (d.path i j l r [U] (by simp [Legal,U])).trans (by simp [good,U])

/- Each diagonal entry of a rank-one change is detected, so a
   vanishing off-diagonal entry on both sides is impossible. -/
private theorem clash {E R : Module.End ℤ N} {f g : N →ₗ[ℤ] ℤ} {p q : N}
    (adj : Change E R) (a : f (E p) = 0) (b : f (R p) ≠ 0)
    (c : g (E p) = 0) (d : g (R p) = 0)
    (e : g (E q) = 0) (h : g (R q) ≠ 0) : False := by
  obtain ⟨u,v,t⟩ := adj
  rw [t,map_add,a,zero_add,map_smul,smul_eq_mul] at b
  rw [t,map_add,c,zero_add,map_smul,smul_eq_mul] at d
  rw [t,map_add,e,zero_add,map_smul,smul_eq_mul] at h
  exact mul_ne_zero (left_ne_zero_of_mul b) (right_ne_zero_of_mul h) d

private def Active (A : L → EndV) (x : V) (i : K) :=
  ∃ l r, A (F i) (op A r (A D (op A l (A (F i) x)))) ≠ 0

private theorem Data.noCycle (d : Data A B x y C)
    (a : Change (A D) (A U)) (b : Change (B D) (B U))
    (active : ∀ i, Active A x i) : False := by
  unfold Active at active
  choose l r act using active
  have hit (i : K) := (d.mark i i (l i) (r i)).mpr rfl
  have probe (i : K) := separate (act i)
  choose g hg using probe
  let z (i : K) := op A (l i) (A (F i) x)
  let f (i : K) := (g i).comp ((A (F i)).comp (op A (r i)))
  apply Cycle.impossible (z := z) (f := f) _ a
  refine ⟨hg,?_,?_⟩
  · intro i
    exact (d.slim i _ (hit i).1 _).live (hg i)
  · intro i j ne
    by_cases one : f j (A D (z i)) = 0
    · exact Or.inl one
    right
    by_contra two
    have nd : A (F j) (op A (r j) (A D (z i))) ≠ 0 :=
      liveV (f := g j) one
    have nu : A (F j) (op A (r j) (A U (z i))) ≠ 0 :=
      liveV (f := g j) two
    have miss : test A B x C j (r j) (B U (op B (l i) (B (F i) y))) = 0 := by
      by_contra e
      exact ne ((d.mark i j (l i) (r j)).mp ⟨nu,e⟩)
    exact clash b (d.blank i i (l i) (r i) (act i)) (hit i).2
      (d.blank i j (l i) (r j) nd) miss (d.blank j j (l j) (r j) (act j)) (hit j).2

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

private theorem Data.noPair (d : Data A B x y C)
    (i j : K) (l r : Option K) (a b : L) (hw : Legal [a,b])
    (bad : ¬ (i = j ∧ good [a,b] j))
    (nz : A (F j) (op A r (A b (A a (op A l (A (F i) x))))) ≠ 0) :
    test A B x C j r (B b (B a (op B l (B (F i) y)))) = 0 := by
  by_contra e
  exact bad ((d.path i j l r [a,b] hw).mp ⟨nz,e⟩)

private theorem Data.yesPair (d : Data A B x y C)
    (i : K) (l r : Option K) (a b : L) (hw : Legal [a,b]) (ok : good [a,b] i) :
    test A B x C i r (B b (B a (op B l (B (F i) y)))) ≠ 0 :=
  ((d.path i i l r [a,b] hw).mpr ⟨rfl,ok⟩).2

/- Insert the marked blank after a colour. Replacing the colour by
   its marked version is a rank-one change on the second reader.
   Two competing inputs cannot both be distinguished that way. -/
private theorem Data.columns (d : Data A B x y C) (b : Side B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (l r : Option K)
    (one : A (F i) (op A l (A (F j) x)) ≠ 0)
    (two : A (F i) (op A r (A (F k) x)) ≠ 0)
    (first : A (F j) (A U (A (F i) x)) ≠ 0)
    (last : A (F k) (A U (A (F i) x)) ≠ 0)
    (mixed : A (F k) (A U (A (G i) (op A l (A (F j) x)))) ≠ 0) : False := by
  have one' := (d.slim i _ one x).map (A U)
  have two' := (d.slim i _ two x).map (A U)
  have clear : Legal [F i,U] := by simp [Legal,F,U]
  have marked : Legal [G i,U] := by simp [Legal,G,U]
  apply clash (f := (test A B x C j none).comp (B U))
    (g := (test A B x C k none).comp (B U))
    (p := op B l (B (F j) y)) (q := op B r (B (F k) y)) (b.flag i)
  · exact d.noPair j j l none _ _ clear (by simp [good,F,U,ij]) (one'.move first)
  · exact d.yesPair j l none _ _ marked (by simp [good,G,U])
  · exact d.noPair j k l none _ _ clear (fun h => jk h.1) (one'.move last)
  · exact d.noPair j k l none _ _ marked (fun h => jk h.1) mixed
  · exact d.noPair k k r none _ _ clear (by simp [good,F,U,ik]) (two'.move last)
  · exact d.yesPair k r none _ _ marked (by simp [good,G,U])

/- Placing the marked blank before the colour gives the dual test. -/
private theorem Data.rows (d : Data A B x y C) (b : Side B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (r : Option K)
    (one : A (F j) (A (F i) x) ≠ 0)
    (two : A (F k) (op A r (A (F i) x)) ≠ 0)
    (first : A (F i) (A U (A (F j) x)) ≠ 0)
    (last : A (F i) (A U (A (F k) x)) ≠ 0)
    (mixed : A (F j) (A (G i) (A U (A (F k) x))) ≠ 0) : False := by
  have one' := d.slim i _ first x
  have two' := d.slim i _ last x
  have clear : Legal [U,F i] := by simp [Legal,F,U]
  have marked : Legal [U,G i] := by simp [Legal,G,U]
  apply clash (f := test A B x C k r) (g := test A B x C j none)
    (p := B U (B (F k) y)) (q := B U (B (F j) y)) (b.flag i)
  · exact d.noPair k k none r _ _ clear (by simp [good,F,U,ik]) ((two'.map _).move two)
  · exact d.yesPair k none r _ _ marked (by simp [good,G,U])
  · exact d.noPair k j none none _ _ clear (fun h => jk h.1.symm) (two'.move one)
  · exact d.noPair k j none none _ _ marked (fun h => jk h.1.symm) mixed
  · exact d.noPair j j none none _ _ clear (by simp [good,F,U,ij]) (one'.move one)
  · exact d.yesPair j none none _ _ marked (by simp [good,G,U])

/- A final common line for every letter cannot support three colours. -/
private theorem Data.oneLine (d : Data A B x y C) (b : Side B)
    (line : ∀ (i : K) (e : L) (z : V), Along (A (F i) x) (A e z)) : False := by
  have zero : (0 : K) ≠ 1 := by decide
  have two : (0 : K) ≠ 2 := by decide
  have one : (1 : K) ≠ 2 := by decide
  have mid : A (G 0) (A (F 1) x) ≠ 0 :=
    liveV ((d.read [F 1,G 0] (by simp [Legal,F,G]) 1).mpr (by simp [good,F,G]))
  have move := (line 2 (G 0) (A (F 1) x)).symm mid
  exact d.columns b zero two one none none
    ((line 1 (F 0) x).move (again d.read 0))
    ((line 2 (F 0) x).move (again d.read 0))
    (((line 0 (F 1) x).map _).move (checkMark d.read 1))
    (((line 0 (F 2) x).map _).move (checkMark d.read 2))
    ((move.map _).move (checkMark d.read 2))

private theorem noThin {B : L → EndW n} {y : W n} {C : Out n}
    (b : Side B) (ok : Forward A B x y C) (i : K) : Injective (A (G i)) := by
  by_contra fail
  have small := notInjective fail
  have fw : Flags [G i] := fun _ h => ⟨i,List.mem_singleton.mp h⟩
  have h := reduced ok fw
  let T := word A [G i]
  let S := word B [G i]
  have d : Data (fun e => T.comp (A e)) (shrink S B) (T x)
      (S.rangeRestrict y) (fun k => (C k).comp (LinearMap.range S).subtype) := by
    refine ⟨h,?_⟩
    intro k z nz v
    exact small (A (F k) z) nz (A (F k) v)
  apply d.oneLine (shrinkSide b S)
  intro k e z
  exact small (A (F k) (T x)) (alive h k) (A e z)

private theorem third (i : K) : ∃ j k : K, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

private theorem needAll {B : L → EndW n} {y : W n} {C : Out n}
    (a : ∀ l, Change (A D) (A (F l))) (b : Side B) (ok : Forward A B x y C) :
    Data A B x y C := by
  have all := noThin b ok
  obtain ⟨w,fw,hb⟩ := choose_flags B
  have ha := flag_product fw all
  have h := reduced ok fw
  refine ⟨ok,?_⟩
  intro i
  apply notInjective
  intro keep
  obtain ⟨j,k,hj,hk,ne⟩ := third i
  exact needSmall h (fun l => (a l).lift (word A w)) (shrinkSide b (word B w))
    (ha.comp (all i)) (hb i) hj hk ne (ha.comp keep)

end Reset

private theorem Change.rev {T R : EndV} (h : Change T R) : Change R T := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨-a,b,fun z => by rw [t,smul_neg,add_neg_cancel_right]⟩
namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}
variable {u t : V} {v : Test}

private structure Core (A : L → EndV) (B : L → Module.End ℤ N)
    (x : V) (y : N) (C : K → N →ₗ[ℤ] Test) (u : V) (v : Test) : Prop
    extends Data A B x y C where
  left : Splits A u v
  right : Side B
  flags : ∀ i, Injective (A (G i))

private theorem Core.bits (d : Core A B x y C u v)
    (off : A (F i) (A D (A (F i) x)) = 0) :
    v (A (F i) x) ≠ 0 ∧ A (F i) u ≠ 0 := by
  have yes := checkMark d.read i
  rw [d.left.mark,map_add,off,zero_add,map_smul] at yes
  exact ⟨fun e => yes (by rw [e,zero_smul]),fun e => yes (by rw [e,smul_zero])⟩

/- If the blank is invisible on the repeated colour, its flag
   cannot preserve both the image and the kernel of that colour. -/
private theorem Core.noStable (d : Core A B x y C u v)
    (off : A (F i) (A D (A (F i) x)) = 0)
    (own : Along (A (F i) x) (A (G i) (A (F i) x)))
    (nt : t ≠ 0) (mt : A (F i) t = 0) (stay : A (F i) (A (G i) t) = 0) : False := by
  obtain ⟨nv,nu⟩ := d.bits off
  have nz := nonzero (d.flags i) nt
  rcases d.left.flag i with ⟨l,h⟩ | ⟨a,h⟩
  · have atT : A (G i) t = l t • u := by rw [h,mt,zero_add]
    have nl : l t ≠ 0 := fun e => nz (atT.trans (by rw [e,zero_smul]))
    rw [atT,map_smul] at stay
    exact smul_ne_zero nl nu stay
  · have line : Along (A (F i) x) (A (G i) t) := by
      intro f hf
      have kill := own f hf
      rw [h,map_add,d.slim i x (alive d.read i) _ f hf,zero_add,map_smul,
        smul_eq_mul] at kill
      rw [h,mt,zero_add,map_smul,(mul_eq_zero.mp kill).resolve_left nv,smul_zero]
    exact (line.symm nz).move (again d.read i) stay

private theorem Core.corner (d : Core A B x y C u v) (bad : ¬Active A x i) :
    A D (A (F i) x) = 0 ∨ ∀ z, A (F i) (A D z) = 0 := by
  have quiet (l r : Option K) :
      A (F i) (op A r (A D (op A l (A (F i) x)))) = 0 :=
    Classical.byContradiction fun e => bad ⟨l,r,e⟩
  by_cases e : A D (A (F i) x) = 0
  · exact Or.inl e
  right
  intro z
  by_contra nz
  have own : Along (A (F i) x) (A (G i) (A (F i) x)) :=
    kernel (P := (A (F i)).comp (A D)) (x := z) nz (alive d.read i)
      (quiet none none) (quiet (some i) none)
  exact d.noStable (i := i) (quiet none none) own e (quiet none none) (quiet none (some i))

private structure NilLine (A : L → EndV) (t : V) : Prop where
  nz : t ≠ 0
  dead : A D t = 0
  line : ∀ z, Along t (A D z)
  hold : ∀ h, Along t (A (G h) t)

private theorem Core.getLine (d : Core A B x y C u v)
    (bad : ¬Active A x i) (z : V) (nz : A D z ≠ 0) : ∃ t, NilLine A t := by
  have quiet (l r : Option K) :
      A (F i) (op A r (A D (op A l (A (F i) x)))) = 0 :=
    Classical.byContradiction fun e => bad ⟨l,r,e⟩
  have nx := alive d.read i
  have ne := again d.read i
  by_cases e : A D (A (F i) x) = 0
  · have line (s : V) : Along (A (F i) x) (A D s) :=
      (d.slim i x nx _).trans (share (d.left.colour i) (d.slim i) e ne s)
    refine ⟨A (F i) x,nx,e,line,?_⟩
    intro h
    apply kernel nz nx e
    by_contra live
    exact ((line _).symm live).move ne (quiet (some h) none)
  have no := (d.corner bad).resolve_left e
  let t := A D (A (F i) x)
  have line (s : V) : Along t (A D s) := kernel nx e (no _) (no _)
  have small : Small (A D) := by
    intro p np q
    exact ((line p).symm np).trans (line q)
  have dead : A D t = 0 := by
    by_contra live
    have dep := share (d.left.colour i).rev small (no _) live x
    exact dep.move ne (no t)
  refine ⟨t,e,dead,line,?_⟩
  intro h
  exact kernel nx e (no _) (quiet none (some h))

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}
variable {u t : V} {v : Test}

/- If the unmarked blank vanishes, a marked blank sends every
   live input to one line. For each colour, one of the other two
   inputs must stay in its kernel even after an optional flag. -/
private theorem Core.block (d : Core A B x y C u v)
    (zero : ∀ z, A D z = 0) (i : K) :
    ∃ j, ∀ h : Option K, A (F i) (op A h (A (F j) x)) = 0 := by
  obtain ⟨j,k,hj,hk,ne⟩ := third i
  have small : Small (A U) := rank (a := u) (b := v) (fun z => by
    rw [d.left.mark,zero,zero_add])
  have goodAt (m : K) : A U (A (F m) x) ≠ 0 := by
    intro h
    exact checkMark d.read m (by rw [h,map_zero])
  have mixed (l : Option K) : A U (A (G i) (op A l (A (F j) x))) ≠ 0 := by
    cases l with
    | none => exact liveV ((d.read [F j,G i,U] (by simp [Legal,F,G,U]) j).mpr
        (by simp [good,F,G,U]))
    | some a => exact liveV ((d.read [F j,G a,G i,U] (by simp [Legal,F,G,U]) j).mpr
        (by simp [good,F,G,U]))
  by_cases e : ∀ h : Option K, A (F i) (op A h (A (F j) x)) = 0
  · exact ⟨j,e⟩
  obtain ⟨l,nl⟩ := not_forall.mp e
  refine ⟨k,?_⟩
  intro r
  by_contra nr
  exact d.toData.columns d.right hj.symm hk.symm ne l r nl nr
    ((small _ (goodAt i) _).move (checkMark d.read j))
    ((small _ (goodAt i) _).move (checkMark d.read k))
    ((small _ (mixed l) _).move (checkMark d.read k))

private theorem Core.noZero (d : Core A B x y C u v) (zero : ∀ z, A D z = 0) :
    False := by
  obtain ⟨j,hj⟩ := d.block zero 0
  obtain ⟨k,hk⟩ := d.block zero j
  have own : Along (A (F j) x) (A (G j) (A (F j) x)) :=
    kernel (alive d.read 0) (alive d.read j) (hj none) (hj (some j))
  exact d.noStable (i := j) (by rw [zero,map_zero]) own
    (alive d.read k) (hk none) (hk (some j))

private theorem NilLine.transport (m : NilLine A t)
    (h : Along t (A (F i) x)) (l : K) : Along t (A (G l) (A (F i) x)) :=
  (m.hold l).trans (h.map _)

private structure Group (A : L → EndV) (B : L → Module.End ℤ N)
    (x : V) (y : N) (C : K → N →ₗ[ℤ] Test) (u : V) (v : Test) (t : V) : Prop
    extends Core A B x y C u v where
  line : NilLine A t
  choice : ∀ i, Along t (A (F i) x) ∨ A (F i) t = 0

private theorem Group.off (g : Group A B x y C u v t) (i : K) :
    A (F i) (A D (A (F i) x)) = 0 := by
  rcases g.choice i with same | ker
  · rw [line_of_zero (same.map (A D)) g.line.dead,map_zero]
  · exact line_of_zero ((g.line.line _).map _) ker

private theorem Group.reach (g : Group A B x y C u v t)
    (e : Along t (A (F i) x) ∨ A (F j) t = 0) :
    A (F j) (A U (A (F i) x)) ≠ 0 := by
  have zero : A (F j) (A D (A (F i) x)) = 0 := by
    rcases e with same | ker
    · rw [line_of_zero (same.map (A D)) g.line.dead,map_zero]
    · exact line_of_zero ((g.line.line _).map _) ker
  rw [g.left.mark,map_add,zero,zero_add,map_smul]
  exact smul_ne_zero (g.toCore.bits (g.off i)).1 (g.toCore.bits (g.off j)).2

/- If two colours share the blank's image, the column comparison
   forces the third colour to lie stably in the first one's kernel. -/
private theorem Group.sources (g : Group A B x y C u v t)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : Along t (A (F i) x)) (hj : Along t (A (F j) x)) : False := by
  have move := g.line.transport hj i
  have nz := nonzero (g.flags i) (alive g.read j)
  have last : A (F k) (A U (A (F i) x)) ≠ 0 := g.reach (Or.inl hi)
  have dead (r : Option K) : A (F i) (op A r (A (F k) x)) = 0 := by
    by_contra e
    exact g.toData.columns g.right ij ik jk none r
      (((hj.symm (alive g.read j)).trans hi).move (again g.read i)) e
      (g.reach (Or.inl hi)) last
      ((((move.symm nz).trans hi).map _).move last)
  have own := (hi.symm (alive g.read i)).trans (g.line.transport hi i)
  exact g.toCore.noStable (g.off i) own (alive g.read k) (dead none) (dead (some i))

/- If two colours share the blank's kernel, the row comparison
   similarly forces a second preserved line. -/
private theorem Group.sinks (g : Group A B x y C u v t)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : A (F i) t = 0) (hj : A (F j) t = 0) : False := by
  have move {z : V} (nz : A (F i) z ≠ 0) : A (F j) z ≠ 0 := by
    intro e
    exact nz (line_of_zero ((kernel (alive g.read j) g.line.nz hj e).map _) hi)
  have last : A (F i) (A U (A (F k) x)) ≠ 0 := g.reach (Or.inr hi)
  have mixed : A (F j) (A (G i) (A U (A (F k) x))) ≠ 0 := by
    intro e
    have line := kernel (alive g.read j) g.line.nz hj e
    have dep := ((g.line.hold i).symm (nonzero (g.flags i) g.line.nz)).trans line
    exact last (line_of_zero ((pullLine (g.flags i) dep).map _) hi)
  have dead (r : Option K) : A (F k) (op A r (A (F i) x)) = 0 := by
    by_contra e
    exact g.toData.rows g.right ij ik jk r (move (again g.read i)) e
      (g.reach (Or.inr hi)) last mixed
  have own : Along (A (F i) x) (A (G i) (A (F i) x)) :=
    kernel (alive g.read k) (alive g.read i) (dead none) (dead (some i))
  exact g.toCore.noStable (g.off i) own g.line.nz hi (line_of_zero ((g.line.hold i).map _) hi)

private theorem Group.impossible (g : Group A B x y C u v t) : False := by
  have a : (0 : K) ≠ 1 := by decide
  have b : (0 : K) ≠ 2 := by decide
  have c : (1 : K) ≠ 2 := by decide
  rcases g.choice 0 with r | r
  · rcases g.choice 1 with s | s
    · exact g.sources a b c r s
    · exact (g.choice 2).elim (g.sources b a c.symm r) (g.sinks c a.symm b.symm s)
  · rcases g.choice 1 with s | s
    · exact (g.choice 2).elim (g.sources c a.symm b.symm s) (g.sinks b a c.symm r)
    · exact g.sinks a b c r s

private theorem Core.impossible (d : Core A B x y C u v) : False := by
  by_cases all : ∀ i, Active A x i
  · exact d.toData.noCycle ⟨u,v,d.left.mark⟩ d.right.mark all
  obtain ⟨i,bad⟩ := not_forall.mp all
  by_cases zero : ∀ z, A D z = 0
  · exact d.noZero zero
  obtain ⟨z,nz⟩ := not_forall.mp zero
  obtain ⟨t,m⟩ := d.getLine bad z nz
  apply Group.impossible (t := t) (A := A) (B := B) (x := x) (y := y) (C := C)
    (u := u) (v := v)
  refine ⟨d,m,?_⟩
  intro j
  by_cases e : A (F j) t = 0
  · exact Or.inr e
  have dep := share (d.left.colour j) (d.slim j) m.dead e z
  exact Or.inl (((m.line z).trans (dep.symm nz)).trans (d.slim j t e x))

end Reset

theorem general {A : L → EndV} {B : L → EndW n} {x u : V} {v : Test} {y : W n}
    {C : Out n} (a : Splits A u v) (b : Side B) (ok : Forward A B x y C) : False :=
  Reset.Core.impossible ⟨Reset.needAll a.colour b ok,a,b,Reset.noThin b ok⟩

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

def fit := fun (n : ℕ) (A : L → Mat n) (r p : Fin 3 → ℕ) =>
  ∃ u v : W n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → W n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

def rawRun (A : L → Mat n) (x : W n) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem fitColour {A : L → Mat n} {r p : K → ℕ} (a : fit n A r p)
    (i : K) (hi : r i = 1) : Change (action (A D)) (action (A (F i))) := by
  obtain ⟨_,_,_,ch⟩ := a
  obtain ⟨l,m,h,w⟩ := ch i
  refine ⟨l 0,dot (m 0),?_⟩
  apply update
  intro j k
  simpa [F,D,hi,Fin.sum_univ_two] using (w j k).1

theorem fitLeft {A : L → Mat 2} {r p : K → ℕ} (a : fit 2 A r p)
    (one : ∀ i, r i = 1) : ∃ (u : V) (v : Test), Splits (fun e => action (A e)) u v := by
  have simple := fun i => fitColour a i (one i)
  obtain ⟨u,v,sw,ch⟩ := a
  refine ⟨u,dot v,update sw,simple,?_⟩
  intro c
  obtain ⟨a,b,t,col⟩ := ch c
  by_cases e : p c = 0
  · right
    refine ⟨fun i => u i + t 0 * a 0 i,?_⟩
    apply update
    intro i j
    simpa [F,G,one c,e,Fin.sum_univ_two] using (col i j).2
  · left
    refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < p c then t k * b k j else 0),?_⟩
    apply update
    intro i j
    have neg (k : Fin 2) : ¬(p c ≤ k.val ∧ k.val < r c) := by
      rw [one c]
      omega
    simpa [F,G,neg] using (col i j).2

theorem fitRight {B : L → Mat n} {s t : K → ℕ} (b : fit n B s t)
    (two : ∀ i, s i = 1) : Side (fun e => action (B e)) := by
  have simple := fun i => fitColour b i (two i)
  obtain ⟨u,v,sw,ch⟩ := b
  refine ⟨⟨u,dot v,update sw⟩,simple,?_⟩
  intro c
  obtain ⟨a,b,h,w⟩ := ch c
  let l : W n := fun i => u i +
    ∑ k : Fin 2, if t c ≤ k.val ∧ k.val < s c then h k * a k i else 0
  let m : W n := fun j => v j + ∑ k : Fin 2, if k.val < t c then h k * b k j else 0
  exact ⟨l,dot m,update (u := l) (b := m) (fun i j => (w i j).2)⟩

theorem coordinate {A : L → Mat 2} {B : L → Mat n} {x : V} {y : W n}
    {C : K → Fin 2 → W n} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit n B s t)
    (one : ∀ i, r i = 1) (two : ∀ i, s i = 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,v,left⟩ := fitLeft a one
  exact general (x := x) (y := y) (C := output C) left (fitRight b two) ok

end Triad

theorem OG.Sc67d08ab47794b76c346ca17a918bd59 : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 130 + 63) % 220) 0
let d := fun c : Fin 3 => (z / 10^c.val) % 10
let tab := fun (l : List ℕ) (c : Fin 3) => l.getD (d c) 0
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
  fit 2 A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit 4 B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  apply Triad.coordinate (x := x) (y := y) (C := C) hA hB
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · exact ok
