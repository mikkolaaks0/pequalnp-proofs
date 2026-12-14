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

/- The two readers scan in the same direction. If one has width
   two and the other treats red as the blank, the stipulated
   rank-one changes cannot separate all three colours, regardless
   of the second width. All arguments work over the integers.
   The proof first reduces singular transitions to lines, then
   compares the effects of inserting a blank or a flagged red. -/
namespace ForwardPair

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

structure ShapeB (B : L → EndW n) (u : W n) (v : W n →ₗ[ℤ] ℤ) : Prop where
  blank : B D = B (F 0)
  flag : B U = B (G 0)
  step : ∀ s, B (G 0) s = B (F 0) s + v s • u
  colour : ∀ i, i ≠ (0 : K) → ∃ (a : W n) (b : W n →ₗ[ℤ] ℤ),
    ∀ s, B (F i) s = B (F 0) s + b s • a
  swap : ∀ i, i ≠ (0 : K) →
    (∃ d : W n →ₗ[ℤ] ℤ, ∀ s, B (G i) s = B (F i) s + d s • u) ∨
    (∃ a : W n, ∀ s, B (G i) s = B (F i) s + v s • a)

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

theorem image_ne {x : V} {a : EndV} (na : ¬Small a) (nx : x ≠ 0) : a x ≠ 0 :=
  fun h => na (small_of_ker nx h)

theorem dirRank {x y : V} {a b : ℤ} (e : a • x = y) (na : a ≠ 0)
    (s : V) (hs : s = b • x) : Along y s := by
  intro f hf
  rw [← e,map_smul,smul_eq_mul] at hf
  rw [hs,map_smul,(mul_eq_zero.mp hf).resolve_left na,smul_zero]

theorem rankOne {T : EndV} {a : V} {b : Test} (h : ∀ z, T z = b z • a) :
    Small T := by
  intro x nx y
  have nb : b x ≠ 0 := by
    intro e
    exact nx (by rw [h,e,zero_smul])
  exact dirRank (h x).symm nb _ (h y)

theorem line_of_zero {x y : V} (h : Along x y) (hx : x = 0) : y = 0 := by
  funext i
  exact h (LinearMap.proj i) (by rw [hx,map_zero])

def runB (B : L → EndW n) (y : W n) (w : List L) :=
  w.foldl (fun z e => B e z) y

def Forward (A : L → EndV) (B : L → EndW n) (x : V) (y : W n) (C : Out n) :=
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 →
  ∀ k : K, C k (runB B y w) (go A x w) ≠ 0 ↔ good w k

structure ShapeA (A : L → EndV) : Prop where
  blank : Small (A U - A D)
  colour : ∀ i, i ≠ (0 : K) → Small (A (F i) - A D)
  swap : ∀ i, Small (A (G i) - A (F i))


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

/- After a fixed number of steps a scalar test that vanishes on the
   entire future already vanishes at the current state. -/
theorem forward_powers (T : EndW n) :
    ∃ m : ℕ, ∀ (f : W n →ₗ[ℤ] ℤ) (y : W n),
      (∀ j : ℕ, f ((T ^ (m + j + 1)) y) = 0) → f ((T ^ m) y) = 0 := by
  obtain ⟨m,hm : ∀ k, m ≤ k → LinearMap.ker (T ^ m) = LinearMap.ker (T ^ k)⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian ℤ (W n))
      (LinearMap.iterateKer T)
  let R := LinearMap.range (T ^ m)
  have hi : Set.InjOn T R := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ eq
    have mem : a-b ∈ LinearMap.ker (T ^ (m+1)) := by
      rw [LinearMap.mem_ker,pow_succ',mul_apply_eq_comp,map_sub,map_sub,eq,sub_self]
    rw [← hm _ (Nat.le_succ m),LinearMap.mem_ker,map_sub] at mem
    exact sub_eq_zero.mp mem
  have stay : ∀ u ∈ R, T u ∈ R := by
    rintro _ ⟨a,rfl⟩
    refine ⟨T a,?_⟩
    change ((T ^ m) * T) a = (T * (T ^ m)) a
    rw [← pow_succ,← pow_succ']
  refine ⟨m,?_⟩
  intro f y vanish
  apply Reset.powersOn R hi stay f _ ⟨y,rfl⟩
  intro j
  have eq := vanish j
  rw [show m + j + 1 = (j+1)+m by omega,pow_add,mul_apply_eq_comp] at eq
  exact eq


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

private theorem singular_color [IsNoetherian ℤ N] [Module.IsTorsionFree ℤ N]
    {A : L → EndV} {C : K → N →ₗ[ℤ] Test}
    {x : V} (h : Reads A B x y C)
    (i j : K) (ni : i ≠ 0) (nj : j ≠ 0) (ne : j ≠ i)
    (nonzero : A D ≠ 0) (same : B D = B (F 0))
    (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (edit : Edit (B (F i)) (B (G i))) : ¬Injective (A (F i)) := by
  intro keep
  obtain ⟨p,v,_,_,sig,_,_,_,_,init⟩ := firstReset h keep ha hb edit ni.symm
  have legal (t : K) : Legal [F t] := by simp [Legal,F]
  have ok (t : K) : good [F t] t := by simp [good,F]
  obtain ⟨v0,h0⟩ := restore (advance init (F 0)) sig (legal 0) ni.symm (ok 0)
  obtain ⟨_,hj⟩ := restore (advance init (F j)) sig (legal j) ne (ok j)
  have nz0 : C 0 p (A (F 0) x) ≠ 0 := (peek h0 (legal 0) ni.symm).mpr (ok 0)
  have nzj : C j p (A (F j) x) ≠ 0 := (peek hj (legal j) ne).mpr (ok j)
  have off : C 0 p (A (F j) x) = 0 := by
    by_contra z
    have e := (peek hj (legal j) ni.symm).mp z
    exact nj (by simpa [good,F] using e)
  have dead (t : K) (ht : After A B C i [F t] (A (F t) x) p)
      (k : K) (hk : k ≠ i) : C k p (A D (A (F t) x)) = 0 := by
    have hD := changeState (advance ht D) sig (by rw [same]; exact v0)
    by_contra z
    have no := (peek hD (by simp [Legal,F,D]) hk).mp z
    simpa [D] using no D (by simp)
  have vanish (k : K) (hk : k ≠ i) (z : V) : C k p (A D z) = 0 :=
    plane (g := (C k p).comp (A D)) nz0 off (liveV nzj)
      (dead 0 h0 k hk) (dead j hj k hk) z
  apply nonzero
  apply LinearMap.ext
  intro z
  change A D z = 0
  by_contra nz
  have dep := sameKer nz0 (liveV nzj) off (vanish 0 ni.symm z)
  exact nzj (dep.symm nz (C j p) (vanish j ne z))


/- If the second reader's transition for colour 1 were injective,
   resetting the first reader would leave the second reader alone
   to distinguish 0 and 2. A rank-one edit rules this out. -/
private theorem singular_second [IsNoetherian ℤ N] [Module.IsTorsionFree ℤ N]
    {A : L → EndV} {C : K → N →ₗ[ℤ] Test}
    {x : V} (h : Reads A B x y C)
    (ha : Injective (A (G 1))) (hb : Injective (B (G 1)))
    (edit : Edit (A (F 1)) (A (G 1)))
    (relation : ∃ (a : N) (b : N →ₗ[ℤ] ℤ),
      ∀ z, B (F 2) z = B (F 0) z + b z • a) :
    ¬ Injective (B (F 1)) := by
  intro keep
  have swap : Reads B A y x (fun k => (C k).flip) := fun w hw k => h w hw k
  obtain ⟨p,v,_,_,sig,_,_,_,_,init⟩ :=
    firstReset swap keep hb ha edit (show (0 : K) ≠ 1 by decide)
  have legal (t : K) : Legal [F t] := by simp [Legal,F]
  have ok (t : K) : good [F t] t := by simp [good,F]
  obtain ⟨v0,h0⟩ := restore (advance init (F 0)) sig (legal 0)
    (show (0 : K) ≠ 1 by decide) (ok 0)
  obtain ⟨v2,h2⟩ := restore (advance init (F 2)) sig (legal 2)
    (show (2 : K) ≠ 1 by decide) (ok 2)
  have h00 := changeState (advance h0 (F 0)) sig v0
  have h02 := changeState (advance h0 (F 2)) sig v2
  let f := (C 2).flip p
  let g := (C 0).flip p
  have nz : f (B (F 2) y) ≠ 0 :=
    (peek h2 (legal 2) (show (2 : K) ≠ 1 by decide)).mpr (ok 2)
  have hz : f (B (F 0) y) = 0 := by
    by_contra e
    have z := (peek h0 (legal 0) (show (2 : K) ≠ 1 by decide)).mp e
    simp [good,F] at z
  have hz0 : f (B (F 0) (B (F 0) y)) = 0 := by
    by_contra e
    have z := (peek h00 (by simp [Legal,F]) (show (2 : K) ≠ 1 by decide)).mp e
    simp [good,F] at z
  have hz2 : f (B (F 2) (B (F 0) y)) = 0 := by
    by_contra e
    have z := (peek h02 (by simp [Legal,F]) (show (2 : K) ≠ 1 by decide)).mp e
    simp [good,F] at z
  have g0 : g (B (F 0) (B (F 0) y)) ≠ 0 :=
    (peek h00 (by simp [Legal,F]) (show (0 : K) ≠ 1 by decide)).mpr (by simp [good,F])
  have g2 : g (B (F 2) (B (F 0) y)) = 0 := by
    by_contra e
    have z := (peek h02 (by simp [Legal,F]) (show (0 : K) ≠ 1 by decide)).mp e
    simp [good,F] at z
  obtain ⟨a,b,step⟩ := relation
  rw [step,map_add,map_smul,smul_eq_mul,hz,zero_add] at nz
  rw [step,map_add,map_smul,smul_eq_mul,hz0,zero_add] at hz2
  have kill := (mul_eq_zero.mp hz2).resolve_right (mul_ne_zero_iff.mp nz).2
  rw [step,kill,zero_smul,add_zero] at g2
  exact g0 g2

private theorem singular_zero [IsNoetherian ℤ N] [Module.IsTorsionFree ℤ N]
    {A : L → EndV} {C : K → N →ₗ[ℤ] Test}
    {x : V} (h : Reads A B x y C)
    (ha : Injective (A (G 0))) (hb : Injective (B (G 0)))
    (edit : Edit (B (F 0)) (B (G 0)))
    (relation : ∃ (a : N) (b : N →ₗ[ℤ] ℤ),
      ∀ z, B (F 1) z = B (F 0) z + b z • a)
    (other : ¬Injective (B (F 1))) : ¬Injective (A (F 0)) := by
  intro keep
  obtain ⟨p,_,_,l,_,out,_,ker,kill,init⟩ :=
    firstReset h keep ha hb edit (show (1 : K) ≠ 0 by decide)
  obtain ⟨nz,_⟩ := restore (advance init (F 1)) out (by simp [Legal,F])
    (show (1 : K) ≠ 0 by decide) (by simp [good,F])
  obtain ⟨a,b,step⟩ := relation
  rw [step,map_add,kill,map_smul,smul_eq_mul,zero_add] at nz
  obtain ⟨np,na⟩ := mul_ne_zero_iff.mp nz
  apply other
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have eq := congrArg l hz
  rw [step,map_add,kill,map_smul,smul_eq_mul,zero_add,map_zero] at eq
  have zero := (mul_eq_zero.mp eq).resolve_right na
  rw [step,zero,zero_smul,add_zero] at hz
  obtain ⟨d,k,nd,dep⟩ := ker z hz
  have test := congrArg b dep
  rw [map_smul,map_smul,zero,smul_zero,smul_eq_mul] at test
  have nk := (mul_eq_zero.mp test.symm).resolve_right np
  rw [nk,zero_smul] at dep
  exact (smul_eq_zero_iff_right nd).mp dep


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

private theorem edit_right {B : L → EndW n} {u : W n} {v : W n →ₗ[ℤ] ℤ}
    (s : ShapeB B u v) (H : EndW n) (i : K) :
    Edit (shrink H B (F i)) (shrink H B (G i)) := by
  obtain ⟨a,b,t⟩ : ∃ (a : W n) (b : W n →ₗ[ℤ] ℤ),
      ∀ z, B (G i) z = B (F i) z + b z • a := by
    by_cases zero : i = 0
    · subst i
      exact ⟨u,v,s.step⟩
    rcases s.swap i zero with ⟨d,h⟩ | ⟨p,h⟩
    · exact ⟨u,d,h⟩
    · exact ⟨p,v,h⟩
  obtain ⟨p,r,step⟩ := lift_rank (B := B) H t
  exact ⟨1,p,r,one_ne_zero,fun z => by rw [one_smul,one_smul,step]⟩

private theorem edit_left {a b : EndV} (h : Small (b-a)) (H : EndV) :
    Edit (H.comp a) (H.comp b) := by
  by_cases same : b = a
  · subst b
    exact ⟨1,0,0,one_ne_zero,by simp⟩
  let d := b-a
  obtain ⟨x,nx⟩ : ∃ x, d x ≠ 0 := by
    by_contra! e
    exact same (sub_eq_zero.mp (LinearMap.ext e))
  obtain ⟨f,nf⟩ := separate nx
  have dep (y : V) : f (d x) • d y = f (d y) • d x := by
    funext j
    let g : Test := LinearMap.proj j
    have kill : (f (d x) • g - g (d x) • f) (d x) = 0 := by simp [mul_comm]
    have z := h x nx y _ kill
    change (f (d x) • g - g (d x) • f) (d y) = 0 at z
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,sub_eq_zero,mul_comm (g (d x))] at z
    exact z
  refine ⟨f (d x),H (d x),f.comp d,nf,?_⟩
  intro y
  have split : b y = a y + d y := by simp [d]
  change f (d x) • H (b y) = f (d x) • H (a y) + f (d y) • H (d x)
  rw [split,map_add,smul_add,← map_smul H (f (d x)) (d y),dep,map_smul]

private theorem reset_all {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n}
    (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (wide : ∀ l : Option K, ¬Small (A (l,true))) :
    ∀ i : K, ¬Injective (A (F i)) := by
  obtain ⟨w,fw,hb⟩ := choose_flags B
  let H := word A w
  let J := word B w
  let A' := fun e => H.comp (A e)
  let B' := shrink J B
  have inj : Injective H := flag_product fw (fun i => wide_inj (wide (some i)))
  have ha (i : K) : Injective (A' (G i)) := inj.comp (wide_inj (wide (some i)))
  have h := reduced ok fw
  have nonzero : A' D ≠ 0 := by
    intro e
    have zero : A D = 0 := by
      apply LinearMap.ext
      intro z
      apply inj
      change A' D z = H 0
      rw [e,map_zero]
      rfl
    have bad := a.blank
    rw [zero,sub_zero] at bad
    exact wide none bad
  have same : B' D = B' (F 0) := by unfold B' shrink; rw [s.blank]
  have relation (i : K) (hi : i ≠ 0) :
      ∃ (a : LinearMap.range J) (b : LinearMap.range J →ₗ[ℤ] ℤ),
        ∀ z, B' (F i) z = B' (F 0) z + b z • a := by
    obtain ⟨p,t,e⟩ := s.colour i hi
    exact lift_rank (B := B) J e
  have other : ¬Injective (B' (F 1)) :=
    singular_second h (ha 1) (hb 1) (edit_left (a.swap 1) H) (relation 2 (by decide))
  intro i hi
  have both : Injective (A' (F i)) := inj.comp hi
  fin_cases i
  · exact singular_zero h (ha 0) (hb 0) (edit_right s J 0) (relation 1 (by decide)) other both
  · exact singular_color h 1 2 (by decide) (by decide) (by decide) nonzero same
      (ha 1) (hb 1) (edit_right s J 1) both
  · exact singular_color h 2 1 (by decide) (by decide) (by decide) nonzero same
      (ha 2) (hb 2) (edit_right s J 2) both

end Reset

theorem forward_reset {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n}
    (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (wide : ∀ l : Option K, ¬Small (A (l,true))) :
    ∀ i : K, Small (A (F i)) := by
  intro i
  by_contra bad
  exact Reset.reset_all a s ok wide i (Reset.wide_inj bad)


namespace Reset

open Function

/- A flag and the marked blank have the same second transition. On
   the invariant line of the kept colours they give two independent
   first states. -/
private theorem twoStates {A : L → EndV} {t : V} (a : ShapeA A)
    (wide : ∀ l : Option K, ¬Small (A (l,true))) (nt : t ≠ 0) (pt : A D t = 0)
    (imP : ∀ z, Along t (A D z)) (jt : Along t (A (G 0) t)) :
    ∀ z, z ≠ 0 → Along t z → ∀ f : Test, f (A (G 0) z) = 0 →
      f (A U z) = 0 → ∀ r, f r = 0 := by
  have nQ : A U t ≠ 0 := image_ne (wide none) nt
  have out : ¬ Along t (A U t) := by
    intro dep
    have nd : (A U - A D) t ≠ 0 := by rwa [LinearMap.sub_apply,pt,sub_zero]
    have line (z : V) : Along t (A U z) := by
      intro f hf
      have e : f ((A U - A D) t) = 0 := by
        rw [LinearMap.sub_apply,pt,sub_zero]
        exact dep f hf
      have q := a.blank t nd z f e
      rwa [LinearMap.sub_apply,map_sub,imP z f hf,sub_zero] at q
    apply wide none
    intro x nx z f hf
    exact line z f ((line x).symm nx f hf)
  obtain ⟨g,gt,gq⟩ : ∃ g : Test, g t = 0 ∧ g (A U t) ≠ 0 := by
    by_contra! h
    exact out h
  intro z nz line f fJ fQ r
  have gJ : g (A (G 0) z) = 0 := line.map (A (G 0)) g (jt g gt)
  have gQ : g (A U z) ≠ 0 := fun e => gq ((line.symm nz).map (A U) g e)
  exact plane gQ gJ (image_ne (wide (some 0)) nz) fQ fJ r

private def flags0 (m : ℕ) := List.replicate m (G 0)

private theorem flags0_clean (m : ℕ) : Clean (flags0 m) := by
  apply flags_clean
  intro e he
  exact ⟨0,(List.mem_replicate.mp he).2⟩

private theorem flags0_good (m : ℕ) (k : K) : good (flags0 m) k := by
  intro e he
  rw [(List.mem_replicate.mp he).2]
  exact Or.inl rfl

private theorem joined {w t : List L} (h : Clean w) (g : Clean t) : Clean (w ++ t) := by
  unfold Clean at *
  rw [List.filter_append,h,g,List.append_nil]

private theorem legal_clean {w : List L} (h : Clean w) : Legal w := by
  unfold Legal
  unfold Clean at h
  rw [h]
  decide

private theorem joined_good {w t : List L} {k : K} (h : good w k) (g : good t k) :
    good (w ++ t) k := by
  intro e he
  rcases List.mem_append.mp he with hi | hi
  · exact h e hi
  · exact g e hi

private theorem walk_flags0 {M : Type} [AddCommGroup M] (A : L → Module.End ℤ M)
    (z : M) (m : ℕ) : walk A z (flags0 m) = (A (G 0) ^ m) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp]
    exact ih (A (G 0) z)

private theorem walk_cat {M : Type} [AddCommGroup M] (A : L → Module.End ℤ M)
    (z : M) (w q : List L) : walk A z (w ++ q) = walk A (walk A z w) q := by
  simp only [walk,List.foldl_append]

private theorem walk_extra {M : Type} [AddCommGroup M] (A : L → Module.End ℤ M)
    (z : M) (w : List L) (e : L) (m : ℕ) (q : List L) :
    walk A z (w ++ [e] ++ flags0 m ++ q) =
      word A q ((A (G 0) ^ m) (A e (walk A z w))) := by
  rw [walk_cat,walk_cat,walk_snoc,walk_flags0,word_apply]

private theorem flag_inj {J : EndV} (h : ¬Small J) (m : ℕ) : Injective (J ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact fun _ _ e => e
  | succ m ih => rw [pow_succ']; exact (wide_inj h).comp ih

private theorem reject_tail {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} {w q : List L}
    (s : ShapeB B u v) (ok : Forward A B x y C)
    (hw : Clean w) (bad : ¬good w 0) (hq : Clean q) (e : L) (he : e = G 0 ∨ e = U)
    (m : ℕ) :
    C 0 (word B q ((B (G 0) ^ (m+1)) (walk B y w)))
      (word A q ((A (G 0) ^ m) (A e (walk A x w)))) = 0 := by
  have eq : B e = B (G 0) := by rcases he with rfl | rfl; exact rfl; exact s.flag
  have legal : Legal (w ++ [e] ++ flags0 m ++ q) := by
    have clean := flags0_clean m
    unfold Legal
    unfold Clean at hw hq clean
    rw [List.filter_append,List.filter_append,List.filter_append,hw,hq,clean,
      List.nil_append,List.append_nil,List.append_nil]
    rcases he with rfl | rfl <;> decide
  have test := ok _ legal 0
  change C 0 (walk B y (w ++ [e] ++ flags0 m ++ q))
      (walk A x (w ++ [e] ++ flags0 m ++ q)) ≠ 0 ↔ _ at test
  rw [walk_extra,walk_extra,eq] at test
  rw [pow_succ,mul_apply_eq_comp]
  by_contra hit
  apply bad
  intro l hl
  exact test.mp hit l (List.mem_append.mpr (Or.inl (List.mem_append.mpr
    (Or.inl (List.mem_append.mpr (Or.inl hl))))))

/- Stabilizing only the second flag suffices here. The first flag has
   an inverse up to a nonzero integer multiple. -/
private theorem blocked {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} {w q : List L} {t : V} {m : ℕ}
    (s : ShapeB B u v) (ok : Forward A B x y C) (wide : ¬Small (A (G 0)))
    (two : ∀ z, z ≠ 0 → Along t z → ∀ f : Test, f (A (G 0) z) = 0 →
      f (A U z) = 0 → ∀ r, f r = 0)
    (backward : ∀ (f : W n →ₗ[ℤ] ℤ) (y : W n),
      (∀ j : ℕ, f ((B (G 0) ^ (m+j+1)) y) = 0) → f ((B (G 0) ^ m) y) = 0)
    (hw : Clean w) (bad : ¬good w 0) (nz : walk A x w ≠ 0)
    (line : Along t (walk A x w)) (hq : Clean q) (z : V) :
    C 0 (word B q ((B (G 0) ^ m) (walk B y w))) (word A q z) = 0 := by
  let f := ((C 0).flip (word A q z)).comp (word B q)
  apply backward f (walk B y w)
  intro j
  let g := (C 0 (word B q ((B (G 0) ^ (m+j+1)) (walk B y w)))).comp (word A q)
  have van : ∀ r, g ((A (G 0) ^ (m+j)) r) = 0 :=
    two _ nz line (g.comp (A (G 0) ^ (m+j)))
      (reject_tail s ok hw bad hq (G 0) (Or.inl rfl) (m+j))
      (reject_tail s ok hw bad hq U (Or.inr rfl) (m+j))
  obtain ⟨d,r,nd,hr⟩ := multiple (flag_inj wide (m+j)) z
  have e := van r
  rw [hr,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left nd

end Reset

open Reset

theorem forwardLast {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} {t : V}
    (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (wide : ∀ l : Option K, ¬Small (A (l,true)))
    (thin : ∀ i : K, Small (A (F i)))
    (nt : t ≠ 0) (pt : A D t = 0)
    (imP : ∀ z, Along t (A D z))
    (im : ∀ i : K, i ≠ 0 → ∀ z, Along t (A (F i) z))
    (jt : Along t (A (G 0) t)) : False := by
  obtain ⟨m,backward⟩ := forward_powers (B (G 0))
  have two := twoStates a wide nt pt imP jt
  have large : ¬Small (A (G 0)) := wide (some 0)
  have read : Reads A B x y C := ok
  have hf (i : K) : Clean [F i] := rfl
  have gf (i : K) : good [F i] i := by simp [good,F]
  have first (i : K) : A (F i) x ≠ 0 :=
    liveV ((read [F i] (legal_clean (hf i)) i).mpr (gf i))
  have line (i : K) (hi : i ≠ 0) (z : V) : Along t (A (F i) z) :=
    fun f h => thin i x (first i) z f (im i hi x f h)
  have stay (i : K) (hi : i ≠ 0) : A (F i) t ≠ 0 := by
    have alive : A (F i) (A (F i) x) ≠ 0 :=
      liveV ((read ([F i] ++ [F i]) (legal_clean (joined (hf i) (hf i))) i).mpr
        (joined_good (gf i) (gf i)))
    intro e
    exact alive (line_of_zero ((line i hi x).map (A (F i))) e)
  let r := (A (G 0) ^ m) (A (F 0) x)
  let f := ((C 0).flip r).comp (B (G 0) ^ m)
  have hit : f (B (F 0) y) ≠ 0 := by
    have z := (read ([F 0] ++ flags0 m)
      (legal_clean (joined (hf 0) (flags0_clean m))) 0).mpr
      (joined_good (gf 0) (flags0_good m 0))
    rw [walk_cat,walk_flags0,walk_cat,walk_flags0] at z
    exact z
  have bad (i : K) (hi : i ≠ 0) : ¬ good [F i] 0 := by simpa [good,F] using hi
  have miss (i : K) (hi : i ≠ 0) : f (B (F i) y) = 0 :=
    blocked s ok large two backward (hf i) (bad i hi) (first i) (line i hi x)
      (q := []) rfl r
  let z := (B (G 0) ^ m) (B (F 1) y)
  let z' := (A (G 0) ^ m) (A (F 1) x)
  have annihilate : f (B (F 0) z) = 0 := by
    have e := blocked s ok large two backward (hf 1) (bad 1 (by decide)) (first 1)
      (line 1 (by decide) x) (joined (hf 0) (flags0_clean m)) x
    rw [word_apply,walk_cat,walk_flags0,word_apply,walk_cat,walk_flags0] at e
    exact e
  have nz' : z' ≠ 0 := by
    intro e
    exact first 1 (flag_inj large m (e.trans (map_zero _).symm))
  have l' : Along t z' := by
    change Along t ((A (G 0) ^ m) (A (F 1) x))
    have each (j : ℕ) : Along t ((A (G 0) ^ j) (A (F 1) x)) := by
      induction j with
      | zero => rw [pow_zero,one_apply_eq_self]; exact line 1 (by decide) x
      | succ j ih =>
        rw [pow_succ',mul_apply_eq_comp]
        exact fun g h => (ih.map (A (G 0))) g (jt g h)
    exact each m
  have live (i : K) (hi : i ≠ 0) : A (F i) z' ≠ 0 :=
    fun h => stay i hi (line_of_zero ((l'.symm nz').map (A (F i))) h)
  let w (i : K) := [F 1] ++ flags0 m ++ [F i]
  have clean (i : K) : Clean (w i) := joined (joined (hf 1) (flags0_clean m)) (hf i)
  have aw (i : K) : walk A x (w i) = A (F i) z' := by
    unfold w
    rw [walk_snoc,walk_cat,walk_flags0]
    rfl
  have bw (i : K) : walk B y (w i) = B (F i) z := by
    unfold w
    rw [walk_snoc,walk_cat,walk_flags0]
    rfl
  have miss' (i : K) (hi : i ≠ 0) : f (B (F i) z) = 0 := by
    have no : ¬good (w i) 0 :=
      fun h => bad 1 (by decide) (fun e he =>
        h e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he)))))
    have nz : walk A x (w i) ≠ 0 := by rw [aw]; exact live i hi
    have along : Along t (walk A x (w i)) := by rw [aw]; exact line i hi z'
    have e := blocked s ok large two backward (clean i) no nz along (q := []) rfl r
    rw [bw] at e
    exact e
  have agree (i : K) (hi : i ≠ 0) : B (F i) z = B (F 0) z := by
    obtain ⟨p,b,step⟩ := s.colour i hi
    have init := miss i hi
    have last := miss' i hi
    rw [step,map_add,map_smul,smul_eq_mul] at init
    have seen : f p ≠ 0 := by
      intro h
      rw [h,mul_zero,add_zero] at init
      exact hit init
    rw [step,map_add,map_smul,smul_eq_mul,annihilate,zero_add] at last
    rw [step,(mul_eq_zero.mp last).resolve_right seen,zero_smul,add_zero]
  have yes := (read (w 1) (legal_clean (clean 1)) 1).mpr
    (joined_good (joined_good (gf 1) (flags0_good m 1)) (gf 1))
  have no : C 1 (walk B y (w 2)) (walk A x (w 2)) = 0 := by
    by_contra h
    have test := (read (w 2) (legal_clean (clean 2)) 1).mp h
    have wrong := test (F 2) (List.mem_append.mpr (Or.inr (by simp)))
    simp at wrong
  rw [aw,bw,agree 1 (by decide)] at yes
  rw [aw,bw,agree 2 (by decide)] at no
  exact yes (line 1 (by decide) z' _ ((line 2 (by decide) z').symm (live 2 (by decide)) _ no))

/- In the one-dimensional case we use the letter H as the final
   letter of every test. On a prefix accepted by some target, the
   forward state after H is nonzero and lies on one fixed line. -/
namespace CollapseProof

private def probe (C : Out n) (z : V) (k : K) : W n →ₗ[ℤ] ℤ where
  toFun := fun b => C k b z
  map_add' := by intro b c; simp
  map_smul' := by
    intro r b
    change C k (r • b) z = r • C k b z
    rw [map_smul, LinearMap.smul_apply]

private structure Marks (B : L → EndW n) (s : W n) (d : K → W n →ₗ[ℤ] ℤ) : Prop where
  keep : ∀ i c, d c (B (F i) s) ≠ 0 ↔ i = c
  flag : ∀ i c, d c (B (G i) s) ≠ 0
  twice : ∀ i c, d c (B (F i) (B (F i) s)) ≠ 0 ↔ i = c
  outer : ∀ i j c, d c (B (G i) (B (F j) s)) ≠ 0 ↔ j = c
  inner : ∀ i j c, d c (B (F i) (B (G j) s)) ≠ 0 ↔ i = c

/- If a second colour has the same change direction as the blank,
   the tests for that colour and the third one cannot be separated. -/
private theorem sharedDirection {B : L → EndW n} {s u : W n}
    {d : K → W n →ₗ[ℤ] ℤ} {v : W n →ₗ[ℤ] ℤ}
    (m : Marks B s d) (blank : ∀ z, B (G 0) z = B (F 0) z + v z • u)
    (j k : K) (hj : j ≠ 0) (hk : k ≠ 0) (ne : j ≠ k)
    (other : ∃ t : W n →ₗ[ℤ] ℤ, ∀ z, B (G j) z = B (F j) z + t z • u) :
    False := by
  obtain ⟨t,shift⟩ := other
  have off : d k (B (F 0) s) = 0 := by
    by_contra hn
    exact hk ((m.keep 0 k).mp hn).symm
  have on := m.flag 0 k
  rw [blank, map_add, map_smul, smul_eq_mul, off, zero_add] at on
  obtain ⟨vs,uk⟩ := mul_ne_zero_iff.mp on
  have van (c : K) (hc : c ≠ 0) : d c (B (F 0) (B (F j) s)) = 0 := by
    have e : d c (B (F 0) (B (F 0) s)) = 0 := by
      by_contra hn
      exact hc ((m.twice 0 c).mp hn).symm
    have z (i : K) : d c (B (F 0) (B (G i) s)) = 0 := by
      by_contra hn
      exact hc ((m.inner 0 i c).mp hn).symm
    have first := z 0
    simp only [blank, map_add, map_smul, smul_eq_mul, e, zero_add] at first
    have kill := (mul_eq_zero.mp first).resolve_left vs
    have later := z j
    simpa only [shift, map_add, map_smul, smul_eq_mul, kill, mul_zero, add_zero] using later
  have hit (c : K) (hc : c ≠ 0) : v (B (F j) s) * d c u ≠ 0 ↔ j = c := by
    have e := m.outer 0 j c
    rw [blank, map_add, map_smul, smul_eq_mul, van c hc, zero_add] at e
    exact e
  have nz := (mul_ne_zero_iff.mp ((hit j hj).mpr rfl)).1
  exact ne ((hit k hk).mp (mul_ne_zero nz uk))

/- If all changes share their input functional, every kept
   single-colour state is in its kernel. The second reader then
   cannot tell the two modes apart on that state. -/
private theorem sharedRow {B : L → EndW n} {s : W n}
    {d : K → W n →ₗ[ℤ] ℤ} {v : W n →ₗ[ℤ] ℤ}
    (m : Marks B s d)
    (steps : ∀ i, ∃ a : W n, ∀ z, B (G i) z = B (F i) z + v z • a)
    (i j : K) : d j (B (F i) (B (F j) s)) ≠ 0 := by
  obtain ⟨k,ne⟩ : ∃ k : K, j ≠ k := by
    by_cases h : j = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,h⟩
  obtain ⟨a,step⟩ := steps j
  have off : d k (B (F j) s) = 0 := by
    by_contra hn
    exact ne ((m.keep j k).mp hn)
  have on := m.flag j k
  rw [step, map_add, map_smul, smul_eq_mul, off, zero_add] at on
  have e : d k (B (F j) (B (F j) s)) = 0 := by
    by_contra hn
    exact ne ((m.twice j k).mp hn)
  have z : d k (B (G j) (B (F j) s)) = 0 := by
    by_contra hn
    exact ne ((m.outer j j k).mp hn)
  rw [step, map_add, map_smul, smul_eq_mul, e, zero_add] at z
  have kill := (mul_eq_zero.mp z).resolve_right (mul_ne_zero_iff.mp on).2
  obtain ⟨b,step'⟩ := steps i
  have yes := (m.outer i j j).mpr rfl
  rw [step', kill, zero_smul, add_zero] at yes
  exact yes

/- Three independent tests cannot be supported in the plane.
   Use the determinant identity over the integers directly. -/
private theorem noDiagonal (p : K → V) (f : K → Test)
    (diag : ∀ i, f i (p i) ≠ 0)
    (off : ∀ i j, i ≠ j → f j (p i) = 0) : False := by
  let det := fun a b : V => a 0*b 1 - a 1*b 0
  have rel : det (p 0) (p 1) • p 2 =
      det (p 2) (p 1) • p 0 + det (p 0) (p 2) • p 1 := by
    funext i
    fin_cases i <;> simp [det] <;> ring
  have e := congrArg (f 2) rel
  simp only [map_add, map_smul, smul_eq_mul, off 0 2 (by decide), off 1 2 (by decide),
    mul_zero, add_zero] at e
  have pair : p 0 0 * p 1 1 = p 0 1 * p 1 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (diag 2))
  have z : p 1 = 0 := by
    funext i
    have dep : p 1 i • p 0 = p 0 i • p 1 := by
      funext j
      fin_cases i <;> fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
        first | ring1 | exact (mul_comm _ _).trans pair | exact (mul_comm _ _).trans pair.symm
    have eq := congrArg (f 0) dep
    rw [map_smul, map_smul, smul_eq_mul, off 1 0 (by decide), smul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (diag 0)
  exact diag 1 (by rw [z,map_zero])

end CollapseProof

open CollapseProof

theorem forwardWide {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} (s : ShapeB B u v) (ok : Forward A B x y C)
    (h : Option K) (sm : Small (A (h,true))) : False := by
  let H : L := (h,true)
  have flagH : H.2 = true := rfl
  have terminal (q : List L) (hf : (q.filter fun e => e.1.isNone) = [])
      (_hl : q.length ≤ 2) (k : K) :
      C k (B H (runB B y q)) (A H (go A x q)) ≠ 0 ↔ good q k := by
    have goodH : good (q ++ [H]) k ↔ good q k := by
      constructor
      · intro h e he
        exact h e (List.mem_append.mpr (Or.inl he))
      · intro h e he
        rcases List.mem_append.mp he with hm | hm
        · exact h e hm
        · rw [List.mem_singleton] at hm
          subst e
          exact Or.inl flagH
    have clean : ((q ++ [H]).filter fun e => e.1.isNone).length ≤ 1 := by
      rw [List.filter_append, hf, List.nil_append]
      cases h <;> simp [H]
    have h := ok (q ++ [H]) clean k
    rw [goodH] at h
    simpa only [go,runB,List.foldl_append,List.foldl_cons,List.foldl_nil] using h
  have nx : A H x ≠ 0 := by
    have live : C 0 (B H y) (A H x) ≠ 0 :=
      (terminal [] rfl (by decide) 0).mpr (by simp [good])
    intro h
    exact live (by rw [h,map_zero])
  let d (k : K) := (probe C (A H x) k).comp (B H)
  have readTest (q : List L) (hf : (q.filter fun e => e.1.isNone) = [])
      (hl : q.length ≤ 2) (r : K) (hr : good q r) (k : K) :
      d k (runB B y q) ≠ 0 ↔ good q k := by
    have nz : A H (go A x q) ≠ 0 := by
      intro h
      exact (terminal q hf hl r).mpr hr (by rw [h,map_zero])
    change C k (B H (runB B y q)) (A H x) ≠ 0 ↔ good q k
    rw [← terminal q hf hl k]
    exact ⟨fun h z => h (sm _ nz x _ z), fun h z => h (sm _ nx _ _ z)⟩
  have m : Marks B y d := by
    constructor
    · intro i k
      simpa [runB,good,F] using readTest [F i] rfl (by simp) i (by simp [good,F]) k
    · intro i k
      exact (readTest [G i] rfl (by simp) i (by simp [good,G]) k).mpr (by simp [good,G])
    · intro i k
      simpa [runB,good,F] using readTest [F i,F i] rfl (by simp) i (by simp [good,F]) k
    · intro i j k
      simpa [runB,good,F,G] using readTest [F j,G i] rfl (by simp) j (by simp [good,F,G]) k
    · intro i j k
      simpa [runB,good,F,G] using readTest [G j,F i] rfl (by simp) i (by simp [good,F,G]) k
  rcases s.swap 1 (by decide) with left1 | right1
  · exact sharedDirection m s.step 1 2 (by decide) (by decide) (by decide) left1
  rcases s.swap 2 (by decide) with left2 | right2
  · exact sharedDirection m s.step 2 1 (by decide) (by decide) (by decide) left2
  have steps : ∀ i, ∃ a : W n, ∀ z, B (G i) z = B (F i) z + v z • a := by
    intro i
    fin_cases i
    · exact ⟨u,s.step⟩
    · exact right1
    · exact right2
  let f (j : K) : Test :=
    (C j (B H (B (F j) (B (F j) y)))).comp ((A H).comp (A (F j)))
  apply noDiagonal (fun i => A (F i) x) f
  · intro j
    exact (terminal [F j,F j] rfl (by simp) j).mpr (by simp [good,F])
  · intro i j ne
    have disappear : A H (A (F j) (A (F i) x)) = 0 := by
      by_contra hn
      have live : C i (B H (B (F j) (B (F i) y))) (A H x) ≠ 0 := sharedRow m steps j i
      have goodij := (terminal [F i,F j] rfl (by simp) i).mp
        (fun z => live (sm _ hn x _ z))
      exact ne.symm (Option.some.inj ((goodij (F j) (by simp)).resolve_left (by simp)))
    change C j (B H (B (F j) (B (F j) y))) (A H (A (F j) (A (F i) x))) = 0
    rw [disappear,map_zero]

/- In the forward problem we can use the blank in place of any
   occurrence of red. When the altered left state is nonzero,
   the two states span the plane, with exactly the same right state. -/
namespace Together

variable {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n} {t : V}

def LiveRed (w : List L) :=
  (w.filter fun e => e.1.isNone) = [] ∧ good w 0

def Span (p q : V) := ∃ f : Test, f p ≠ 0 ∧ f q = 0 ∧ q ≠ 0

theorem transit {x y z : V} (a : Along x y) (b : Along y z) : Along x z :=
  fun l h => b l (a l h)

theorem spanOf {p q : V} {f : Test} (ep : f p ≠ 0) (eq : f q = 0) (nq : q ≠ 0) :
    Span p q := ⟨f,ep,eq,nq⟩

theorem vanishes {p q : V} (h : Span p q) (l : Test) (e : l p = 0) (d : l q = 0)
    (z : V) : l z = 0 := by
  obtain ⟨f,u,v,n⟩ := h
  exact plane u v n e d z

theorem go_append (w : List L) (l : L) : go A x (w ++ [l]) = A l (go A x w) := by
  simp only [go,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem run_append (w : List L) (l : L) :
    runB B y (w ++ [l]) = B l (runB B y w) := by
  simp only [runB,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem red (w : List L) (hw : LiveRed w) (ok : Forward A B x y C) :
    C 0 (runB B y w) (go A x w) ≠ 0 :=
  (ok w (by rw [hw.1]; decide) 0).mpr hw.2

theorem live (ok : Forward A B x y C) (i : K) :
    C i (B (F i) y) (A (F i) x) ≠ 0 :=
  (ok [F i] (by simp [F]) i).mpr (by simp [good,F])

theorem twice (ok : Forward A B x y C) (i : K) :
    C i (B (F i) (B (F i) y)) (A (F i) (A (F i) x)) ≠ 0 :=
  (ok [F i,F i] (by simp [F]) i).mpr (by simp [good,F])

theorem snoc (ok : Forward A B x y C) {w : List L}
    (hw : (w.filter fun e => e.1.isNone).length ≤ 1) (i k : K) :
    C k (B (F i) (runB B y w)) (A (F i) (go A x w)) ≠ 0 ↔
      good w k ∧ i = k := by
  have t := ok (w ++ [F i]) (by simpa [List.filter_append,F] using hw) k
  rw [run_append,go_append] at t
  simpa [good,F,or_imp,forall_and] using t

theorem blankZero (s : ShapeB B u v) (ok : Forward A B x y C)
    {w : List L} (hw : LiveRed w) (k : K) :
    C k (B (F 0) (runB B y w)) (A D (go A x w)) = 0 := by
  rw [← s.blank,← run_append,← go_append]
  by_contra hn
  have f := (ok (w ++ [D]) (by simp [List.filter_append,hw.1,D]) k).mp hn
  simpa [D] using f D (by simp)

theorem emptyRed : LiveRed [] := ⟨rfl,by simp [good]⟩

theorem addRed {w : List L} (h : LiveRed w) : LiveRed (w ++ [F 0]) :=
  ⟨by simp [List.filter_append,h.1,F],by simpa [good,or_imp,forall_and,F] using h.2⟩

theorem before (s : ShapeB B u v) (ok : Forward A B x y C)
    {w : List L} (hw : LiveRed w) (nw : A D (go A x w) ≠ 0) :
    Span (A (F 0) (go A x w)) (A D (go A x w)) := by
  have h := red _ (addRed hw) ok
  rw [go_append,run_append] at h
  exact spanOf h (blankZero s ok hw 0) nw

theorem colourZero (s : ShapeB B u v) (ok : Forward A B x y C)
    {w : List L} (hw : LiveRed w) (nw : A D (go A x w) ≠ 0)
    {i : K} (hi : i ≠ 0) (z : V) :
    C i (B (F 0) (runB B y w)) z = 0 := by
  apply vanishes (before s ok hw nw) _ _ (blankZero s ok hw i)
  by_contra hn
  exact hi (((snoc ok (w := w) (by rw [hw.1]; decide) 0 i).mp hn).2.symm)

theorem visible (s : ShapeB B u v) (ok : Forward A B x y C) (nx : A D x ≠ 0)
    {i : K} (hi : i ≠ 0) {b : W n →ₗ[ℤ] ℤ} {a : W n}
    (step : ∀ z, B (F i) z = B (F 0) z + b z • a) :
    C i a (A (F i) x) ≠ 0 := by
  have l := live ok i
  have q : C i (B (F 0) y) (A (F i) x) = 0 := colourZero s ok emptyRed nx hi _
  rw [step,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,q,zero_add] at l
  exact right_ne_zero_of_mul l

def Blind (A : L → EndV) (B : L → EndW n) (C : Out n) (b : W n) :=
  ∀ i : K, i ≠ 0 → ∀ z : V, C i (B (F i) b) (A (F i) z) = 0

theorem blindPair (ok : Forward A B x y C) {p q : List L}
    (hp : (p.filter fun e => e.1.isNone).length ≤ 1)
    (hq : (q.filter fun e => e.1.isNone).length ≤ 1)
    (gp : ∀ i : K, i ≠ 0 → ¬good p i) (gq : ∀ i : K, i ≠ 0 → ¬good q i)
    (e : runB B y q = runB B y p)
    (h : Span (go A x p) (go A x q)) : Blind A B C (runB B y p) := by
  intro i hi z
  apply vanishes h ((C i (B (F i) (runB B y p))).comp (A (F i))) _ _ z
  · by_contra hn
    exact gp i hi ((snoc ok hp i i).mp hn).1
  · rw [← e]
    by_contra hn
    exact gq i hi ((snoc ok hq i i).mp hn).1

theorem blindRed (s : ShapeB B u v) (ok : Forward A B x y C)
    {w : List L} (hw : LiveRed w) (nw : A D (go A x w) ≠ 0) :
    Blind A B C (B (F 0) (runB B y w)) := by
  rw [← run_append]
  apply blindPair (q := w ++ [D]) ok
  · simp [List.filter_append,hw.1,F]
  · simp [List.filter_append,hw.1,D]
  · intro i hi g
    exact hi (by simpa [F] using ((g (F 0) (by simp)).resolve_left (by simp)).symm)
  · intro i _ g
    simpa [D] using g D (by simp)
  · rw [run_append,run_append,s.blank]
  · rw [go_append,go_append]
    exact before s ok hw nw

theorem sameB (s : ShapeB B u v) (ok : Forward A B x y C) (nx : A D x ≠ 0)
    {w : List L} (hw : LiveRed w) (nw : A D (go A x w) ≠ 0)
    (blind : Blind A B C (runB B y w)) {i : K} (hi : i ≠ 0) :
    B (F i) (runB B y w) = B (F 0) (runB B y w) := by
  obtain ⟨a,b,step⟩ := s.colour i hi
  have h := blind i hi x
  rw [step,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,colourZero s ok hw nw hi _,zero_add] at h
  have e := (mul_eq_zero.mp h).resolve_right (visible s ok nx hi step)
  rw [step,e,zero_smul,add_zero]

theorem colourArm (s : ShapeB B u v) (ok : Forward A B x y C) (nx : A D x ≠ 0)
    {w : List L} (hw : LiveRed w) (nw : A D (go A x w) ≠ 0)
    (blind : Blind A B C (runB B y w)) {i : K} (hi : i ≠ 0) :
    Along (A D (go A x w)) (A (F i) (go A x w)) := by
  have l := red _ (addRed hw) ok
  rw [run_append,go_append] at l
  apply sameKer l nw (blankZero s ok hw 0)
  rw [← sameB s ok nx hw nw blind hi]
  by_contra hn
  exact hi ((snoc ok (w := w) (by rw [hw.1]; decide) i 0).mp hn).2

theorem rRed : LiveRed [F 0] := addRed emptyRed

theorem rrRed : LiveRed [F 0,F 0] := addRed rRed

theorem blindFirst (s : ShapeB B u v) (ok : Forward A B x y C)
    (nx : A D x ≠ 0) : Blind A B C (B (F 0) y) := blindRed s ok emptyRed nx

theorem blindJ (s : ShapeB B u v) (ok : Forward A B x y C)
    (wide : ∀ l : Option K, ¬Small (A (l,true))) (nx : A D x ≠ 0) :
    Blind A B C (B (G 0) (B (F 0) y)) := by
  have p := red _ (show LiveRed [F 0,G 0] from ⟨rfl,by simp [good,F,G]⟩) ok
  have d : C 0 (runB B y [D,G 0]) (go A x [D,G 0]) = 0 := by
    by_contra hn
    have e := (ok [D,G 0] (by decide) 0).mp hn
    simpa [D] using e D (by simp)
  have e : runB B y [D,G 0] = runB B y [F 0,G 0] := by
    simp only [runB,List.foldl_cons,List.foldl_nil,s.blank]
  rw [e] at d
  have n : go A x [D,G 0] ≠ 0 := image_ne (wide (some 0)) nx
  exact blindPair ok (p := [F 0,G 0]) (q := [D,G 0]) (by decide) (by decide)
    (fun i hi h => hi (by simpa [F] using ((h (F 0) (by simp)).resolve_left (by simp)).symm))
    (fun _ _ h => by simpa [D] using h D (by simp)) e (spanOf p d n)

/- Three successive red letters furnish one nonzero functional that
   kills the entire image of the blank. -/
theorem smallBlank (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (thin : ∀ i, Small (A (F i))) : Small (A D) := by
  let P := A D
  let R := A (F 0)
  let E := A (F 1)
  let T := B (F 0)
  let r := R x
  let d := P r
  let f := C 0 (T (T (T y)))
  have nr : r ≠ 0 := liveV (live ok 0)
  have nx : x ≠ 0 := by
    intro e
    exact nr (by simp [r,R,e])
  by_cases px : P x = 0
  · exact small_of_ker nx px
  by_cases pd : d = 0
  · exact small_of_ker nr pd
  have r2 : R r ≠ 0 := liveV (twice ok 0)
  have link : Along (R r) r := thin 0 _ r2 x
  have p2 : P (R r) ≠ 0 := by
    intro e
    exact pd (line_of_zero (link.map P) e)
  have b1 : B (F 1) (T y) = T (T y) := sameB s ok px rRed pd
    (blindFirst s ok px) (by decide : (1 : K) ≠ 0)
  have b2 : B (F 1) (T (T y)) = T (T (T y)) := sameB s ok px rrRed p2
    (blindRed s ok rRed pd) (by decide : (1 : K) ≠ 0)
  have plus : f (R (R r)) ≠ 0 := red _ (addRed rrRed) ok
  have neg : f d = 0 := (link.map P) f (blankZero s ok rrRed 0)
  have pos : f r ≠ 0 := by
    intro z
    exact plus (thin 0 x nr (R r) f z)
  have e1 : f (P (E r)) = 0 := by
    have z : C 0 (B D (B (F 1) (T y))) (P (E r)) = 0 := by
      by_contra hn
      have h := (ok [F 0,F 1,D] (by decide) 0).mp hn
      simpa [D] using h D (by simp)
    rw [s.blank,b1] at z
    exact z
  have e2 : f (E d) = 0 := by
    have z : C 0 (B (F 1) (T (T y))) (E d) = 0 := by
      have eq : B D = T := s.blank
      have h : C 0 (B (F 1) (B D (T y))) (E d) = 0 := by
        by_contra hn
        have q := (ok [F 0,D,F 1] (by decide) 0).mp hn
        simpa [D] using q D (by simp)
      rw [eq] at h
      exact h
    rw [b2] at z
    exact z
  have e3 : f (P d) = 0 := by
    by_cases w : E r = 0
    · have h : (E - P) r ≠ 0 := by
        simpa only [LinearMap.sub_apply,w,zero_sub,neg_ne_zero] using pd
      have z : f ((E - P) r) = 0 := by
        rw [LinearMap.sub_apply,w,zero_sub,map_neg,neg,neg_zero]
      have res : f ((E - P) d) = 0 := a.colour 1 (by decide) _ h d f z
      rw [LinearMap.sub_apply,map_sub,e2,zero_sub,neg_eq_zero] at res
      exact res
    · have l : Along d (E r) :=
        colourArm s ok px rRed pd (blindFirst s ok px) (by decide : (1 : K) ≠ 0)
      exact (l.symm w).map P f e1
  have pf : ∀ b, f (P b) = 0 := fun b =>
    plane (g := f.comp P) pos neg pd neg e3 b
  intro b nb z
  exact sameKer pos nb (pf b) (pf z)

theorem nonzeroBlank (a : ShapeA A) (wide : ∀ l : Option K, ¬Small (A (l,true))) :
    ∃ t : V, t ≠ 0 ∧ ∃ x : V, A D x = t := by
  by_contra h
  have e : A D = 0 := by
    apply LinearMap.ext
    intro x
    by_contra n
    exact h ⟨A D x,n,x,rfl⟩
  have m := a.blank
  rw [e,sub_zero] at m
  exact wide none m

def Outside (A : L → EndV) (x t : V) (i : K) := ¬Along t (A (F i) x)

theorem subImage {a p : EndV} (hp : ∀ z, Along t (p z)) (hs : Small (a - p))
    {z : V} (nz : p z ≠ 0) (e : a z = 0) (b : V) : Along t (a b) := by
  intro l hl
  have n : (a - p) z ≠ 0 := by
    simpa [e] using nz
  have f : l ((a - p) z) = 0 := by
    rw [LinearMap.sub_apply,e,zero_sub,map_neg,hp z l hl,neg_zero]
  have h := hs z n b l f
  rw [LinearMap.sub_apply,map_sub,hp b l hl,sub_zero] at h
  exact h

theorem outsideNotZero (a : ShapeA A) (hp : ∀ z, Along t (A D z))
    {i : K} (hi : i ≠ 0) (outside : Outside A x t i) {z : V} (nz : A D z ≠ 0) :
    A (F i) z ≠ 0 :=
  fun e => outside (subImage hp (a.colour i hi) nz e x)

theorem outsideKills (a : ShapeA A) (hp : ∀ z, Along t (A D z))
    (thin : ∀ i, Small (A (F i))) (has : ∃ z, A D z ≠ 0)
    {i : K} (hi : i ≠ 0) (outside : Outside A x t i) {z : V} (e : A D z = 0) :
    A (F i) z = 0 := by
  by_contra nz
  obtain ⟨b,hb⟩ := has
  have d : (A (F i) - A D) z = A (F i) z := by simp [e]
  have nd : (A (F i) - A D) z ≠ 0 := d.symm ▸ nz
  have along : Along (A (F i) z) (A D b) := by
    intro l hl
    have w := a.colour i hi z nd b l (by rw [d,hl])
    rw [LinearMap.sub_apply,map_sub,thin i z nz b l hl,zero_sub,neg_eq_zero] at w
    exact w
  exact outside (transit (hp b) (transit (along.symm hb) (thin i z nz x)))

theorem outsideStep (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (thin : ∀ i, Small (A (F i))) (hp : ∀ z, Along t (A D z))
    {i : K} (hi : i ≠ 0) (outside : Outside A x t i) (nx : A D x ≠ 0)
    {w : List L} (hw : LiveRed w) (blind : Blind A B C (runB B y w)) :
    A D (go A x w) = 0 := by
  by_contra nw
  have e := colourArm s ok nx hw nw blind hi
  have nn := outsideNotZero a hp hi outside nw
  exact outside (transit (hp _) (transit e (thin i _ nn x)))

theorem outsideMoves (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (wide : ∀ l : Option K, ¬Small (A (l,true))) (thin : ∀ i, Small (A (F i)))
    (hp : ∀ z, Along t (A D z)) (has : ∃ z, A D z ≠ 0)
    {i : K} (hi : i ≠ 0) (outside : Outside A x t i) {z : V} (nz : A D z ≠ 0) :
    A (F i) (A (G 0) z) ≠ 0 := by
  have nx : A D x ≠ 0 := by
    intro q
    exact liveV (live ok i) (outsideKills a hp thin has hi outside q)
  have e : A D (A (F 0) x) = 0 :=
    outsideStep a s ok thin hp hi outside nx rRed (blindFirst s ok nx)
  have w : A D (A (G 0) (A (F 0) x)) = 0 :=
    outsideStep a s ok thin hp hi outside nx (w := [F 0,G 0])
      ⟨rfl,by simp [good,F,G]⟩ (blindJ s ok wide nx)
  apply outsideNotZero a hp hi outside
  intro hz
  obtain ⟨l,hl⟩ := separate nz
  have span : Span z (A (F 0) x) :=
    spanOf (f := l.comp (A D)) hl (by simp [e]) (liveV (live ok 0))
  have all (b : V) : A D (A (G 0) b) = 0 := by
    funext j
    let m : Test := LinearMap.proj j
    exact vanishes span ((m.comp (A D)).comp (A (G 0)))
      (by simp [hz]) (by simp [w]) b
  apply wide (some 0)
  intro b nb c
  exact sameKer (f := l.comp (A D)) (p := z) hl nb (by simp [all]) (by simp [all])

theorem beforeAlive (a : ShapeA A) (ok : Forward A B x y C)
    (thin : ∀ i, Small (A (F i))) (hp : ∀ z, Along t (A D z)) (ht : A D t ≠ 0)
    {i : K} (hi : i ≠ 0) : A D (A (F i) x) ≠ 0 := by
  intro h
  by_cases on : Along t (A (F i) x)
  · exact ht (line_of_zero ((on.symm (liveV (live ok i))).map (A D)) h)
  · exact liveV (twice ok i) (outsideKills a hp thin ⟨t,ht⟩ hi on h)

theorem afterAlive (a : ShapeA A) (ok : Forward A B x y C)
    (hp : ∀ z, Along t (A D z)) (ht : A D t ≠ 0)
    {i : K} (hi : i ≠ 0) : A (F i) t ≠ 0 := by
  intro e
  have on := subImage hp (a.colour i hi) ht e x
  exact liveV (twice ok i) (line_of_zero (on.map _) e)

/- Inserting a blank and then a flagged red in its place makes
   the two nonred diagonal tests differ by a rank-one array.
   This array is nonzero off the diagonal too. -/
def Square (A : L → EndV) (B : L → EndW n) (C : Out n) (z : K → V) (b : K → W n) :=
  ∀ i j : K, i ≠ 0 → j ≠ 0 →
    C i (B (F i) (B (F 0) (b j))) (A (F i) (A D (z j))) = 0 ∧
    (C i (B (F i) (B (G 0) (b j))) (A (F i) (A (G 0) (z j))) ≠ 0 ↔ j = i)

theorem sqBase (s : ShapeB B u v) (ok : Forward A B x y C) :
    Square A B C (fun j => A (F j) x) (fun j => B (F j) y) := by
  intro i j _ _
  constructor
  · rw [← s.blank]
    by_contra hn
    have e := (ok [F j,D,F i] (by simp [F,D]) i).mp hn
    simpa [D] using e D (by simp)
  · simpa [runB,go,good,F,G] using ok [F j,G 0,F i] (by simp [F,G]) i

theorem sqMarked (s : ShapeB B u v) (ok : Forward A B x y C) :
    Square A B C (fun j => A (G 0) (A (F j) x)) (fun j => B (G 0) (B (F j) y)) := by
  intro i j _ _
  constructor
  · rw [← s.blank]
    by_contra hn
    have e := (ok [F j,G 0,D,F i] (by simp [F,G,D]) i).mp hn
    simpa [D] using e D (by simp)
  · simpa [runB,go,good,F,G] using ok [F j,G 0,G 0,F i] (by simp [F,G]) i

theorem crossZero (s : ShapeB B u v) (ok : Forward A B x y C)
    (thin : ∀ i, Small (A (F i))) {z : K → V} {b : K → W n}
    (sq : Square A B C z b)
    (non : ∀ i j : K, i ≠ 0 → j ≠ 0 → A (F i) (A D (z j)) ≠ 0)
    {i j : K} (hi : i ≠ 0) (hj : j ≠ 0) (ne : j ≠ i) :
    A (F i) (A (G 0) (z j)) = 0 := by
  have eq (k l : K) (hk : k ≠ 0) (hl : l ≠ 0) :
      C k (B (F k) (B (G 0) (b l))) (A (F k) x) =
        v (b l) * C k (B (F k) u) (A (F k) x) := by
    have e := thin k _ (non k l hk hl) x _ (sq k l hk hl).1
    rw [s.step,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,e,zero_add]
  have diag (k : K) (hk : k ≠ 0) : v (b k) * C k (B (F k) u) (A (F k) x) ≠ 0 := by
    rw [← eq k k hk hk]
    intro h
    exact (sq k k hk hk).2.mpr rfl (thin k x (liveV (live ok k)) _ _ h)
  have both : C i (B (F i) (B (G 0) (b j))) (A (F i) x) ≠ 0 := by
    rw [eq i j hi hj]
    exact mul_ne_zero (left_ne_zero_of_mul (diag j hj)) (right_ne_zero_of_mul (diag i hi))
  by_contra n
  exact ne ((sq i j hi hj).2.mp (fun h => both (thin i _ n x _ h)))

theorem crossed {z : K → V} {b : K → W n} (s : ShapeB B u v)
    (ok : Forward A B x y C) (thin : ∀ i, Small (A (F i)))
    (sq : Square A B C z b)
    (non : ∀ i j : K, i ≠ 0 → j ≠ 0 → A (F i) (A D (z j)) ≠ 0)
    (same : Along (z 2) (z 1)) : False := by
  have e := crossZero s ok thin sq non (i := 1) (j := 2)
    (by decide) (by decide) (by decide)
  have n := liveV ((sq 1 1 (by decide) (by decide)).2.mpr rfl)
  exact n (line_of_zero ((same.map (A (G 0))).map (A (F 1))) e)

theorem other (i : K) : ∃ j : K, j ≠ 0 ∧ j ≠ i := by
  fin_cases i
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨2,by decide,by decide⟩
  · exact ⟨1,by decide,by decide⟩

theorem nilpotent (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (wide : ∀ l : Option K, ¬Small (A (l,true))) (thin : ∀ i, Small (A (F i)))
    (hp : ∀ z, Along t (A D z)) : A D t = 0 := by
  by_contra h
  have pre (j : K) (hj : j ≠ 0) : A D (A (F j) x) ≠ 0 :=
    beforeAlive a ok thin hp h hj
  have non (i j : K) (hi : i ≠ 0) (hj : j ≠ 0) :
      A (F i) (A D (A (F j) x)) ≠ 0 := by
    intro w
    exact afterAlive a ok hp h hi (line_of_zero (((hp _).symm (pre j hj)).map _) w)
  have on (i : K) (hi : i ≠ 0) : Along t (A (F i) x) := by
    by_contra q
    obtain ⟨j,hj,hji⟩ := other i
    exact outsideMoves a s ok wide thin hp ⟨t,h⟩ hi q (pre j hj)
      (crossZero s ok thin (sqBase s ok) non hi hj hji)
  exact crossed s ok thin (sqBase s ok) non
    (transit ((on 2 (by decide)).symm (liveV (live ok 2))) (on 1 (by decide)))

theorem aligned (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C)
    (thin : ∀ i, Small (A (F i)))
    (hp : ∀ z, Along t (A D z)) (pt : A D t = 0) (has : ∃ z, A D z ≠ 0)
    (i : K) (hi : i ≠ 0) (z : V) : Along t (A (F i) z) := by
  have on : Along t (A (F i) x) := by
    by_contra q
    have nx : A D x ≠ 0 := by
      intro hx
      exact liveV (live ok i) (outsideKills a hp thin has hi q hx)
    have er : A D (A (F 0) x) = 0 :=
      outsideStep a s ok thin hp hi q nx rRed (blindFirst s ok nx)
    obtain ⟨b,hb⟩ := has
    obtain ⟨l,hl⟩ := separate hb
    have r : Along (A D x) (A (F 0) x) := sameKer (p := b) (f := l.comp (A D))
      hl nx (by simp [line_of_zero ((hp x).map (A D)) pt]) (by simp [er])
    exact live ok 0 (r _ (blankZero s ok emptyRed 0))
  exact transit on (thin i x (liveV (live ok i)) z)

theorem invariant (s : ShapeB B u v) (ok : Forward A B x y C)
    (thin : ∀ i, Small (A (F i))) (hp : ∀ z, Along t (A D z))
    (nt : t ≠ 0) (pt : A D t = 0) (has : ∃ z, A D z ≠ 0)
    (on : ∀ i : K, i ≠ 0 → ∀ z, Along t (A (F i) z)) :
    Along t (A (G 0) t) := by
  have h : A D (A (G 0) t) = 0 := by
    by_contra ng
    have non (i j : K) (hi : i ≠ 0) (hj : j ≠ 0) :
        A (F i) (A D (A (G 0) (A (F j) x))) ≠ 0 := by
      have m : A D (A (G 0) (A (F j) x)) ≠ 0 := by
        intro e
        have r := (on j hj x).symm (liveV (live ok j))
        exact ng (line_of_zero ((r.map (A (G 0))).map (A D)) e)
      intro z
      have v := line_of_zero (((hp _).symm m).map (A (F i))) z
      exact liveV (twice ok i) (line_of_zero ((on i hi x).map (A (F i))) v)
    have same := transit ((on 2 (by decide) x).symm (liveV (live ok 2))) (on 1 (by decide) x)
    exact crossed s ok thin (sqMarked s ok) non (same.map (A (G 0)))
  obtain ⟨b,hb⟩ := has
  obtain ⟨l,hl⟩ := separate hb
  exact sameKer (p := b) (f := l.comp (A D)) hl nt (by simp [pt]) (by simp [h])

end Together

theorem general {A : L → EndV} {B : L → EndW n} {x : V} {y u : W n}
    {v : W n →ₗ[ℤ] ℤ} {C : Out n}
    (a : ShapeA A) (s : ShapeB B u v) (ok : Forward A B x y C) : False := by
  have wide : ∀ l : Option K, ¬Small (A (l,true)) := forwardWide s ok
  have thin := forward_reset a s ok wide
  obtain ⟨t,nt,b,hb⟩ := Together.nonzeroBlank a wide
  have nb : A D b ≠ 0 := by rwa [hb]
  have hp (z : V) : Along t (A D z) := by
    rw [← hb]
    exact Together.smallBlank a s ok thin b nb z
  have pt := Together.nilpotent a s ok wide thin hp
  have has : ∃ z, A D z ≠ 0 := ⟨b,nb⟩
  have im := Together.aligned a s ok thin hp pt has
  have jt := Together.invariant s ok thin hp nt pt has im
  exact forwardLast a s ok wide thin nt pt hp im jt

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

theorem smallUpdate {R T : Mat 2} {u b : V}
    (h : ∀ i j, T i j = R i j + u i * b j) : Small (action T - action R) := by
  apply rankOne (a := u) (b := dot b)
  intro z
  rw [LinearMap.sub_apply,update h,add_sub_cancel_left]

def fit := fun (n : ℕ) (A : L → Mat n) (r p : Fin 3 → ℕ) =>
  ∃ u v : W n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → W n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

theorem leftShape {A : L → Mat 2} {r p : K → ℕ} (a : fit 2 A r p)
    (one : ∀ i, i ≠ (0 : K) → r i = 1) : ShapeA (fun e => action (A e)) := by
  obtain ⟨u,v,sw,ch⟩ := a
  refine ⟨smallUpdate (u := u) (b := v) sw,?_,?_⟩
  · intro i hi
    obtain ⟨l,m,h,w⟩ := ch i
    apply smallUpdate (u := l 0) (b := m 0)
    intro a b
    simpa [F,D,one i hi,Fin.sum_univ_two] using (w a b).1
  · intro i
    obtain ⟨l,m,h,w⟩ := ch i
    apply smallUpdate
      (u := fun a => u a + ∑ k : Fin 2, if p i ≤ k.val ∧ k.val < r i then h k * l k a else 0)
      (b := fun b => v b + ∑ k : Fin 2, if k.val < p i then h k * m k b else 0)
    exact fun a b => (w a b).2

theorem rightShape {B : L → Mat n} {r p : K → ℕ} (a : fit n B r p)
    (zr : r 0 = 0) (zp : p 0 = 0) (one : ∀ i, i ≠ (0 : K) → r i = 1) :
    ∃ (u : W n) (v : W n →ₗ[ℤ] ℤ), ShapeB (fun e => action (B e)) u v := by
  obtain ⟨u,v,sw,ch⟩ := a
  obtain ⟨l,m,h,w⟩ := ch 0
  have eb : B D = B (F 0) := by
    funext i j
    simpa [F,D,zr] using (w i j).1.symm
  have ef : B U = B (G 0) := by
    funext i j
    have e := (w i j).2
    simpa [U,G,F,D,zr,zp,(w i j).1,sw] using e.symm
  refine ⟨u,dot v,congrArg action eb,congrArg action ef,?_,?_,?_⟩
  · intro z
    rw [← ef,← eb]
    exact update sw z
  · intro c hc
    obtain ⟨a,b,t,col⟩ := ch c
    refine ⟨a 0,dot (b 0),?_⟩
    rw [← eb]
    apply update
    intro i j
    simpa [F,D,one c hc,Fin.sum_univ_two] using (col i j).1
  · intro c hc
    obtain ⟨a,b,t,col⟩ := ch c
    by_cases e : p c = 0
    · right
      refine ⟨fun i => u i + t 0 * a 0 i,?_⟩
      apply update
      intro i j
      simpa [F,G,one c hc,e,Fin.sum_univ_two] using (col i j).2
    · left
      refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < p c then t k * b k j else 0),?_⟩
      apply update
      intro i j
      have neg (k : Fin 2) : ¬(p c ≤ k.val ∧ k.val < r c) := by
        rw [one c hc]
        omega
      simpa [F,G,neg] using (col i j).2

def rawRun (A : L → Mat n) (x : W n) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem coordinate {A : L → Mat 2} {B : L → Mat n} {x : V} {y : W n}
    {C : K → Fin 2 → W n} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit n B s t)
    (zr : s 0 = 0) (zp : t 0 = 0)
    (one : ∀ i, i ≠ (0 : K) → r i = 1) (two : ∀ i, i ≠ (0 : K) → s i = 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,v,b'⟩ := rightShape b zr zp two
  apply general (x := x) (y := y) (C := output C) (leftShape a one) b'
  exact ok

end ForwardPair

theorem OG.Sd94d1e4b9c09f868e894d53285cce4af : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 160 + 63) % 220) 0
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
¬ ∃ (A : L → M 2) (B : L → M 3) (x : V 2) (y : V 3) (C : Fin 3 → Fin 2 → Fin 3 → ℤ),
  fit 2 A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit 3 B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 3, C c i j * run 2 A x w i * run 3 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  apply ForwardPair.coordinate (x := x) (y := y) (C := C) hA hB
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · exact ok
