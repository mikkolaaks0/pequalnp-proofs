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

/- In a synchronized pair, colour 2 is indistinguishable from the blank
   on the first reader. We use only rank bounds on the second reader.
   No assumption relating the two sets of cuts is needed. -/
namespace Green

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

structure Left (A : L → EndV) : Prop where
  same : A D = A (F 2)
  colour : ∀ i, i ≠ (2 : K) → Change (A D) (A (F i))

structure Right {N : Type} [AddCommGroup N] (B : L → Module.End ℤ N) : Prop where
  mark : Change (B D) (B U)
  colour : ∀ i, i ≠ (2 : K) → Change (B D) (B (F i))
  flag : ∀ i, Change (B (F i)) (B (G i))

private theorem Change.rev {T R : EndV} (h : Change T R) : Change R T := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨-a,b,fun z => by rw [t,smul_neg,add_neg_cancel_right]⟩

private theorem Left.lift {A : L → EndV} (a : Left A) (H : EndV) :
    Left (fun e => H.comp (A e)) := by
  refine ⟨by rw [a.same],?_⟩
  intro i hi
  obtain ⟨l,r,step⟩ := a.colour i hi
  exact ⟨H l,r,fun z => by simp only [LinearMap.comp_apply,step,map_add,map_smul]⟩

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test}

private theorem shrinkRight {B : L → EndW n} (b : Right B) (H : EndW n) :
    Right (shrink H B) := by
  have move (e f : L) (h : Change (B e) (B f)) :
      Change (shrink H B e) (shrink H B f) := by
    obtain ⟨_,_,step⟩ := h
    exact lift_rank (B := B) H step
  exact ⟨move D U b.mark,fun i hi => move D (F i) (b.colour i hi),
    fun i => move (F i) (G i) (b.flag i)⟩

/- Suppose the marked step R lies between two occurrences of the same
   colour. If P and M are neighbouring rank-one matrices, exchanging
   the final colour still leaves a nonzero state on the first reader. -/
private theorem cross {P M R : EndV} (adj : Change P M) (small : Small M)
    (p : P (R (P x)) ≠ 0) (m : M (R (M x)) ≠ 0) : P (R (M x)) ≠ 0 := by
  intro zero
  have nx : M x ≠ 0 := by
    intro e
    exact m (by rw [e,map_zero,map_zero])
  obtain ⟨a,b,step⟩ := adj
  let z := R (M x)
  have reduce : M z = b z • a := by rw [step,show P z = 0 from zero,zero_add]
  have nb : b z ≠ 0 := by
    intro h
    exact m (reduce.trans (by rw [h,zero_smul]))
  have line : Along (M x) (P x) := by
    intro f h
    have eq := small x nx z f h
    rw [reduce,map_smul,smul_eq_mul] at eq
    rw [step x,map_add,map_smul,(mul_eq_zero.mp eq).resolve_left nb,smul_zero,add_zero] at h
    exact h
  exact p (line_of_zero ((line.map R).map P) zero)

private theorem alive (h : Reads A B x y C) (i : K) : A (F i) x ≠ 0 :=
  liveV ((h [F i] (by simp [Legal,F]) i).mpr (by simp [good,F]))

private theorem again (h : Reads A B x y C) (i : K) :
    A (F i) (A (F i) x) ≠ 0 :=
  liveV ((h [F i,F i] (by simp [Legal,F]) i).mpr (by simp [good,F]))

private theorem checkMark (h : Reads A B x y C) (i : K) :
    A (F i) (A U (A (F i) x)) ≠ 0 :=
  liveV ((h [F i,U,F i] (by simp [Legal,F,U]) i).mpr (by simp [good,F,U]))

private theorem compareBlank (h : Reads A B x y C) {u : N} {v : N →ₗ[ℤ] ℤ}
    (step : ∀ z, B U z = B D z + v z • u) (i j : K) (small : Small (A (F j)))
    (d : A (F j) (A D (A (F i) x)) ≠ 0)
    (q : A (F j) (A U (A (F i) x)) ≠ 0) :
    v (B (F i) y) * C j (B (F j) u) (A (F j) x) ≠ 0 ↔ i = j := by
  have dead : C j (B (F j) (B D (B (F i) y))) (A (F j) x) = 0 := by
    apply small _ d x
    by_contra e
    have no := (h [F i,D,F j] (by simp [Legal,F,D]) j).mp e
    simp [good,F,D] at no
  have use :
      C j (B (F j) (B U (B (F i) y))) (A (F j) x) ≠ 0 ↔ i = j := by
    have marked :
        C j (B (F j) (B U (B (F i) y))) (A (F j) (A U (A (F i) x))) ≠ 0 ↔
          i = j := (h [F i,U,F j] (by simp [Legal,F,U]) j).trans (by simp [good,F,U])
    refine Iff.trans ?_ marked
    exact ⟨fun ne e => ne (small _ q x _ e),fun ne e => ne (small x (alive h j) _ _ e)⟩
  rw [step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,dead,zero_add] at use
  exact use

/- A blank between the first and last kept letters has to be detected
   by a single scalar product. Both diagonal tests must be live while
   one off-diagonal test must vanish. -/
private theorem bothSmall (h : Reads A B x y C) (a : Left A) (b : Right B)
    (p : Small (A (F 2))) (m : Small (A (F 0))) : False := by
  have edit : Change (A (F 2)) (A (F 0)) := by
    rw [← a.same]
    exact a.colour 0 (by decide)
  have pm : A (F 2) (A (F 0) x) ≠ 0 :=
    cross (R := LinearMap.id) edit m (again h 2) (again h 0)
  have mp : A (F 0) (A (F 2) x) ≠ 0 :=
    cross (R := LinearMap.id) edit.rev p (again h 0) (again h 2)
  have pu : A (F 2) (A U (A (F 0) x)) ≠ 0 :=
    cross edit m (checkMark h 2) (checkMark h 0)
  have move {R : EndV} {z : V} (nz : A (F 2) z ≠ 0) (nr : R (A (F 2) x) ≠ 0) :
      R (A D z) ≠ 0 := by
    rw [a.same]
    exact fun e => nr (line_of_zero ((p z nz x).map R) e)
  obtain ⟨u,v,step⟩ := b.mark
  have green := (compareBlank h step 2 2 p (move (again h 2) (again h 2))
    (checkMark h 2)).mpr rfl
  have red := (compareBlank h step 0 0 m (move pm mp) (checkMark h 0)).mpr rfl
  have wrong := (compareBlank h step 0 2 p (move pm (again h 2)) pu).mp
    (mul_ne_zero (left_ne_zero_of_mul red) (right_ne_zero_of_mul green))
  exact (by decide : (0 : K) ≠ 2) wrong

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test}

private theorem makeEdit {P Q : Module.End ℤ N} (e : Change P Q) : Edit P Q := by
  obtain ⟨p,r,step⟩ := e
  exact ⟨1,p,r,one_ne_zero,fun z => by rw [one_smul,one_smul,step]⟩

private theorem notInjective {P : EndV} (h : ¬Injective P) : Small P := by
  by_contra wide
  exact h (wide_inj wide)

variable [IsNoetherian ℤ N] [Module.IsTorsionFree ℤ N]

/- If red is injective, the right state can be reset after every
   step used in testing blue or green. A single rank-one difference
   on the first reader cannot distinguish those two colours alone. -/
private theorem redSmall (h : Reads A B x y C) (a : Left A) (b : Right B)
    (ha : Injective (A (G 0))) (hb : Injective (B (G 0))) :
    Small (A (F 0)) := by
  apply notInjective
  intro keep
  have two : (2 : K) ≠ 0 := by decide
  have one : (1 : K) ≠ 0 := by decide
  obtain ⟨p,v,_,_,sig,_,_,_,_,init⟩ :=
    firstReset h keep ha hb (makeEdit (b.flag 0)) two
  have legal (t : K) : Legal [F t] := by simp [Legal,F]
  have ok (t : K) : good [F t] t := by simp [good,F]
  obtain ⟨v2,h2⟩ := restore (advance init (F 2)) sig (legal 2) two (ok 2)
  obtain ⟨v1,h1⟩ := restore (advance init (F 1)) sig (legal 1) one (ok 1)
  have h22 := changeState (advance h2 (F 2)) sig v2
  have h21 := changeState (advance h2 (F 1)) sig v1
  let f := C 1 p
  let g := C 2 p
  have nz : f (A (F 1) x) ≠ 0 := (peek h1 (legal 1) one).mpr (ok 1)
  have hz : f (A (F 2) x) = 0 := by
    by_contra e
    have z := (peek h2 (legal 2) one).mp e
    simp [good,F] at z
  have hz2 : f (A (F 2) (A (F 2) x)) = 0 := by
    by_contra e
    have z := (peek h22 (by simp [Legal,F]) one).mp e
    simp [good,F] at z
  have hz1 : f (A (F 1) (A (F 2) x)) = 0 := by
    by_contra e
    have z := (peek h21 (by simp [Legal,F]) one).mp e
    simp [good,F] at z
  have g2 : g (A (F 2) (A (F 2) x)) ≠ 0 :=
    (peek h22 (by simp [Legal,F]) two).mpr (by simp [good,F])
  have g1 : g (A (F 1) (A (F 2) x)) = 0 := by
    by_contra e
    have z := (peek h21 (by simp [Legal,F]) two).mp e
    simp [good,F] at z
  obtain ⟨u,l,step⟩ := a.colour 1 (by decide)
  rw [a.same] at step
  rw [step,map_add,map_smul,smul_eq_mul,hz,zero_add] at nz
  rw [step,map_add,map_smul,smul_eq_mul,hz2,zero_add] at hz1
  have kill := (mul_eq_zero.mp hz1).resolve_right (mul_ne_zero_iff.mp nz).2
  rw [step,kill,zero_smul,add_zero] at g1
  exact g2 g1

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test}

private structure Axes (A : L → EndV) (x : V) (f g : Test) : Prop where
  red : f (A (F 0) x) ≠ 0
  blue : g (A (F 1) x) ≠ 0
  redOff : f (A (F 1) x) = 0
  blueOff : g (A (F 0) x) = 0

private theorem Axes.zero {f g : Test} (d : Axes A x f g) {z : V}
    (zf : f z = 0) (zg : g z = 0) : z = 0 := by
  by_contra nz
  have dep := sameKer d.red (liveV d.blue) d.redOff zf
  exact d.blue ((dep.symm nz) g zg)

private theorem dark {q : List L} {p : N} {v : N →ₗ[ℤ] ℤ} {z : V} {s : N}
    (h : After A B C 2 q z s) (sig : Signal A B 2 p v)
    (basis : Axes A x (C 0 p) (C 1 p))
    (ok : Legal q) (bad : ∀ i, i ≠ (2 : K) → ¬good q i) (live : v s ≠ 0) :
    z = 0 := by
  have changed := changeState h sig live
  have vanish (i : K) (hi : i ≠ 2) : C i p z = 0 :=
    Classical.byContradiction fun e => bad i hi ((peek changed ok hi).mp e)
  exact basis.zero (vanish 0 (by decide)) (vanish 1 (by decide))

private theorem axes {p : N} {v : N →ₗ[ℤ] ℤ}
    (init : After A B C 2 [] x p) (sig : Signal A B 2 p v) :
    Axes A x (C 0 p) (C 1 p) ∧ A (F 0) (A (F 1) x) = 0 ∧ A (F 1) (A (F 0) x) = 0 := by
  have zero : (0 : K) ≠ 2 := by decide
  have one : (1 : K) ≠ 2 := by decide
  have legal (t : K) : Legal [F t] := by simp [Legal,F]
  have ok (t : K) : good [F t] t := by simp [good,F]
  obtain ⟨v0,h0⟩ := restore (advance init (F 0)) sig (legal 0) zero (ok 0)
  obtain ⟨v1,h1⟩ := restore (advance init (F 1)) sig (legal 1) one (ok 1)
  have basis : Axes A x (C 0 p) (C 1 p) := by
    refine ⟨(peek h0 (legal 0) zero).mpr (ok 0),
      (peek h1 (legal 1) one).mpr (ok 1),?_,?_⟩
    · by_contra e
      have z := (peek h1 (legal 1) zero).mp e
      simp [good,F] at z
    · by_contra e
      have z := (peek h0 (legal 0) one).mp e
      simp [good,F] at z
  refine ⟨basis,?_,?_⟩
  · exact dark (advance h1 (F 0)) sig basis (by simp [Legal,F])
      (by intro i _; fin_cases i <;> simp [good,F]) v0
  · exact dark (advance h0 (F 1)) sig basis (by simp [Legal,F])
      (by intro i _; fin_cases i <;> simp [good,F]) v1

/- A test that kills both projected components of P x and the
   vector P (P x) must kill both coordinate axes. -/
private theorem stuck {P M R : EndV} {f : Test} (inj : Injective P)
    (nt : P x ≠ 0) (nm : M x ≠ 0) (nr : R x ≠ 0)
    (mr : M (R x) = 0) (rm : R (M x) = 0) (rr : R (R x) ≠ 0)
    (fm : f (M (P x)) = 0) (fr : f (R (P x)) = 0) (fp : f (P (P x)) = 0) :
    f (M x) = 0 := by
  by_contra live
  have mt : M (P x) = 0 := by
    by_contra e
    exact live (small_of_ker nr mr _ e x f fm)
  have line : Along (R x) (P x) := sameKer (f := f.comp M) (p := x) live nr
    (by rw [LinearMap.comp_apply,mr,map_zero]) (by rw [LinearMap.comp_apply,mt,map_zero])
  have rt : R (P x) ≠ 0 :=
    fun e => rr (line_of_zero ((line.symm nt).map R) e)
  have ft : f (P x) = 0 := line f (small_of_ker nm rm _ rt x f fr)
  have fx : f x = 0 := by
    by_contra nx
    obtain ⟨d,z,nd,eq⟩ := multiple inj (M x)
    have vanish : f (P z) = 0 := plane (g := f.comp P) nx ft nt ft fp z
    rw [eq,map_smul,smul_eq_mul] at vanish
    exact live ((mul_eq_zero.mp vanish).resolve_left nd)
  exact nm (line_of_zero ((sameKer live nt ft fx).map M) mt)

private theorem identify {p : N} {v : N →ₗ[ℤ] ℤ} {z : N} {e : L}
    (sig : Signal A B 2 p v) (basis : Axes A x (C 0 p) (C 1 p))
    (init : After A B C 2 [] x y)
    (change : Change (B D) (B e))
    (atY : v (B D y) = 0) (atZ : v (B D z) = 0)
    (later : After A B C 2 [F 2] (A (F 2) x) z)
    (legal : Legal [e]) {i : K} (hi : i ≠ 2) (ok : good [e] i)
    (nz : A e (A (F 2) x) ≠ 0) : B e z = B D z := by
  have hit : v (B e y) ≠ 0 := (restore (advance init e) sig legal hi ok).1
  have miss : v (B e z) = 0 := by
    by_contra live
    apply nz
    apply dark (advance later e) sig basis _ _ live
    · simpa [Legal,F] using legal
    · intro k hk g
      have eq := g (F 2) (by simp)
      exact hk (Option.some.inj (eq.resolve_left (by simp))).symm
  obtain ⟨a,b,t⟩ := change
  rw [t,map_add,atY,zero_add,map_smul,smul_eq_mul] at hit
  rw [t,map_add,atZ,zero_add,map_smul,smul_eq_mul] at miss
  rw [t,(mul_eq_zero.mp miss).resolve_right (right_ne_zero_of_mul hit),zero_smul,add_zero]

variable [IsNoetherian ℤ N] [Module.IsTorsionFree ℤ N]

/- Resetting the right state using green leaves two independent axes
   on the first reader. After a green letter, every live step of
   interest must agree with the blank on the right. -/
private theorem greenSmall (h : Reads A B x y C) (a : Left A) (b : Right B)
    (ha : Injective (A (G 2))) (hb : Injective (B (G 2))) :
    Small (A (F 2)) := by
  apply notInjective
  intro keep
  have zero : (0 : K) ≠ 2 := by decide
  have one : (1 : K) ≠ 2 := by decide
  obtain ⟨p,v,_,_,sig,_,_,_,_,init⟩ :=
    firstReset h keep ha hb (makeEdit (b.flag 2)) zero
  obtain ⟨basis,rb,br⟩ := axes init sig
  have base := start h 2
  have later := advance base (F 2)
  have atY : v (B D y) = 0 := by
    by_contra live
    have e := dark (advance base D) sig basis (by simp [Legal,D])
      (by intro i _; simp [good,D]) live
    rw [a.same] at e
    exact alive h 2 e
  have atZ : v (B D (B (F 2) y)) = 0 := by
    by_contra live
    have e := dark (advance later D) sig basis (by simp [Legal,D,F])
      (by intro i _; simp [good,D,F]) live
    rw [a.same] at e
    exact again h 2 e
  let f := C 2 (B D (B (F 2) y))
  have hit : f (A U (A (F 2) x)) ≠ 0 := by
    have z : C 2 (B U (B (F 2) y)) (A U (A (F 2) x)) ≠ 0 :=
      (h [F 2,U] (by simp [Legal,F,U]) 2).mpr (by simp [good,F,U])
    rw [identify sig basis base b.mark atY atZ later (by simp [Legal,U]) zero
      (by simp [good,U]) (liveV z)] at z
    exact z
  have dead : f (A (F 2) (A (F 2) x)) = 0 := by
    by_contra e
    have d : C 2 (B D (B (F 2) y)) (A D (A (F 2) x)) ≠ 0 := by rw [a.same]; exact e
    have no := (h [F 2,D] (by simp [Legal,D,F]) 2).mp d
    simp [good,D,F] at no
  have part (i : K) (hi : i ≠ 2) : f (A (F i) (A (F 2) x)) = 0 := by
    by_contra e
    have eq := identify sig basis base (b.colour i hi) atY atZ later (by simp [Legal,F])
      hi (by simp [good,F]) (liveV e)
    have d : C 2 (B (F i) (B (F 2) y)) (A (F i) (A (F 2) x)) ≠ 0 := by
      rw [eq]
      exact e
    have no := (h [F 2,F i] (by simp [Legal,F]) 2).mp d
    simp [good,F,hi] at no
  have red := stuck keep (alive h 2) (alive h 0) (alive h 1) rb br (again h 1)
    (part 0 zero) (part 1 one) dead
  have blue := stuck keep (alive h 2) (alive h 1) (alive h 0) br rb (again h 0)
    (part 1 one) (part 0 zero) dead
  exact hit (plane basis.red basis.redOff (alive h 1) red blue _)

end Reset

/- If any coloured flag on the first reader is singular, inserting
   that flag after each step makes the two relevant letters singular
   at once. Otherwise the right reader is compressed until every
   coloured flag acts injectively. -/
theorem general {A : L → EndV} {B : L → EndW n} {x : V} {y : W n} {C : Out n}
    (a : Left A) (b : Right B) (ok : Forward A B x y C) : False := by
  by_cases all : ∀ i, Function.Injective (A (G i))
  · obtain ⟨w,fw,hb⟩ := Reset.choose_flags B
    have ha := Reset.flag_product fw all
    have h := Reset.reduced ok fw
    have left := a.lift (Reset.word A w)
    have right := Reset.shrinkRight b (Reset.word B w)
    exact Reset.bothSmall h left right
      (Reset.greenSmall h left right (ha.comp (all 2)) (hb 2))
      (Reset.redSmall h left right (ha.comp (all 0)) (hb 0))
  obtain ⟨i,hi⟩ := not_forall.mp all
  have fw : Reset.Flags [G i] := by
    intro e he
    exact ⟨i,List.mem_singleton.mp he⟩
  have h := Reset.reduced ok fw
  have small (e : L) : Small ((Reset.word A [G i]).comp (A e)) := by
    intro z nz t
    exact Reset.notInjective hi (A e z) nz (A e t)
  exact Reset.bothSmall h (a.lift (Reset.word A [G i]))
    (Reset.shrinkRight b (Reset.word B [G i])) (small (F 2)) (small (F 0))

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
    (zr : r 2 = 0) (one : ∀ i, i ≠ (2 : K) → r i = 1) :
    Left (fun e => action (A e)) := by
  refine ⟨?_,fun i hi => fitColour a i (one i hi)⟩
  obtain ⟨_,_,_,ch⟩ := a
  obtain ⟨_,_,_,w⟩ := ch 2
  apply congrArg action
  funext i j
  simpa [F,D,zr] using (w i j).1.symm

theorem fitRight {B : L → Mat n} {s t : K → ℕ} (b : fit n B s t)
    (two : ∀ i, i ≠ (2 : K) → s i = 1) : Right (fun e => action (B e)) := by
  have simple := fun i hi => fitColour b i (two i hi)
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
    (zr : r 2 = 0)
    (one : ∀ i, i ≠ (2 : K) → r i = 1) (two : ∀ i, i ≠ (2 : K) → s i = 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False :=
  general (x := x) (y := y) (C := output C) (fitLeft a zr one) (fitRight b two) ok

end Green

theorem OG.Sac51c5d94cabd24e13faa3605497b8d3 : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 164 + 63) % 220) 0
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
  apply Green.coordinate (x := x) (y := y) (C := C) hA hB
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · exact ok
