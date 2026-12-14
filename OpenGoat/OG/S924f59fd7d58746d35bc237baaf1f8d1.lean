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

/- The right reader processes the word backwards. Every retained
   colour is at rank distance at most one from the blank. -/
namespace Against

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

def Change {N : Type} [AddCommGroup N] (T R : Module.End ℤ N) : Prop :=
  ∃ (a : N) (b : N →ₗ[ℤ] ℤ), ∀ z, R z = T z + b z • a

structure Side {N : Type} [AddCommGroup N] (B : L → Module.End ℤ N) : Prop where
  mark : Change (B D) (B U)
  colour : ∀ i, Change (B D) (B (F i))
  flag : ∀ i, Change (B (F i)) (B (G i))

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

def runB (B : L → EndW n) (y : W n) (w : List L) :=
  w.foldl (fun z e => B e z) y

def Opposite (A : L → EndV) (B : L → EndW n) (x : V) (y : W n) (C : Out n) :=
  ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 →
  ∀ k : K, C k (runB B y w.reverse) (go A x w) ≠ 0 ↔ good w k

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
private def word (A : L → Module.End ℤ M) : List L → Module.End ℤ M
  | [] => LinearMap.id
  | e :: w => (word A w).comp (A e)

private theorem word_apply (A : L → Module.End ℤ M) (w : List L) (x : M) :
    word A w x = walk A x w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact ih (A e x)

private def Legal (w : List L) := (w.filter fun e => e.1.isNone).length ≤ 1

private theorem inverse_inj [Module.IsTorsionFree ℤ M] {a b : Module.End ℤ M} {d : ℤ}
    (h : Inverse a b d) : Injective b := by
  intro z t eq
  apply smul_right_injective M h.nz
  change d • z = d • t
  rw [← h.right,← h.right,eq]

end Reset

namespace Reset
open Function
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {A : L → Module.End ℤ M} {B : L → Module.End ℤ N}
    {x : M} {y : N} {i : K} {c : PairTest M N}

private def Bad (A : L → Module.End ℤ M) (B : L → Module.End ℤ N)
    (x : M) (y : N) (i : K) (c : PairTest M N) :=
  ∀ w, Clean w → F i ∈ w → c (walk B y w.reverse) (walk A x w) = 0

private def Signal (A : L → Module.End ℤ M) (B : L → Module.End ℤ N)
    (i : K) (p : N) (v : N →ₗ[ℤ] ℤ) : Prop :=
  ∀ (u : M) (z : N) (f : PairTest M N), Bad A B u z i f →
    (f z u ≠ 0 ↔ v z ≠ 0 ∧ f p u ≠ 0)

private theorem cat (A : L → Module.End ℤ M) (x : M) (u w : List L) :
    walk A x (u ++ w) = walk A (walk A x u) w := by simp only [walk,List.foldl_append]

private theorem walkCons (A : L → Module.End ℤ M) (x : M) (e : L) (w : List L) :
    walk A x (e :: w) = walk A (A e x) w := rfl

private theorem repeatWalk (A : L → Module.End ℤ M) (u : M) (e : L) (n : ℕ) :
    walk A u (List.replicate n e) = (A e ^ n) u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,pow_succ,mul_apply_eq_comp]
    exact ih (A e u)

private theorem pullPow (a : Module.End ℤ M) (b : Module.End ℤ N)
    (f : PairTest M N) (x : M) (y : N) (n : ℕ) :
    ((pull a b ^ n) f) y x = f ((b ^ n) y) ((a ^ n) x) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pull_apply,ih,pow_succ,pow_succ]
    rfl

private def eval (x : M) (y : N) : PairTest M N →ₗ[ℤ] ℤ where
  toFun c := c y x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsNoetherian ℤ M] [IsNoetherian ℤ N]

private theorem prior {a : Module.End ℤ M} {b : Module.End ℤ N}
    (ha : Injective a) (hb : Injective b)
    (dead : ∀ n : ℕ, c ((b ^ (n + 1)) y) ((a ^ (n + 1)) x) = 0) : c y x = 0 := by
  apply powersOn (T := pull a b) ⊤ (fun _ _ _ _ h => pull_inj ha hb h)
    (fun _ _ => Submodule.mem_top) (eval x y) c Submodule.mem_top
  intro n
  exact (pullPow a b c x y (n + 1)).trans (dead n)

/- An inverse flag may be inserted immediately before a retained
   letter by testing all positive powers of the flag. On the right
   reader the two operations occur in the opposite order. -/
private theorem before {a : Module.End ℤ M} {b : Module.End ℤ N} {r s : ℤ}
    (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (ea : Inverse (A (G i)) a r) (eb : Inverse (B (G i)) b s)
    (h : Bad A B x y i c) (w : List L) (hw : Clean w) :
    c (b (B (F i) (walk B y w.reverse))) (walk A (A (F i) (a x)) w) = 0 := by
  let z := B (F i) (walk B y w.reverse)
  let f := pull ((word A w).comp (A (F i))) (1 : Module.End ℤ N) c
  have act (u : M) (v : N) : f v u = c v (walk A (A (F i) u) w) := by
    change c v (word A w (A (F i) u)) = _
    rw [word_apply]
  suffices f (b z) (a x) = 0 by rwa [act] at this
  apply prior ha hb
  intro m
  have legal : Clean (List.replicate m (G i) ++ F i :: w) := by
    unfold Clean at *
    rw [List.filter_append,List.filter_cons,hw]
    simp [G]
  have no := h _ legal (by simp)
  have miss : f ((B (G i) ^ m) z) ((A (G i) ^ m) x) = 0 := by
    rw [act]
    rw [List.reverse_append,List.reverse_cons,List.reverse_replicate] at no
    simp only [cat,walkCons,repeatWalk] at no
    exact no
  rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,ea.right,eb.right,
    map_smul,map_smul,map_smul,LinearMap.smul_apply,map_smul,miss,smul_zero,smul_zero]

/- Iterating the previous reduction isolates the scaled projection
   on the right, with an injective step remaining on the left. -/
omit [IsNoetherian ℤ N] in
private theorem project {a : Module.End ℤ M} {b : Module.End ℤ N} {d : ℤ}
    (ha : Injective a) (nd : d ≠ 0) (sq : ∀ z, b (b z) = d • b z)
    (step : ∀ u z f, Bad A B u z i f → ∀ w, Clean w →
      f (b (walk B z w.reverse)) (walk A (a u) w) = 0)
    (h : Bad A B x y i c) : c (b y) x = 0 := by
  have aux (m : ℕ) : ∀ u f, Bad A B u y i f → f (b y) ((a ^ (m+1)) u) = 0 := by
    induction m with
    | zero =>
      intro u f hf
      rw [zero_add,pow_one]
      exact step u y f hf [] rfl
    | succ m ih =>
      intro u f hf
      have z := ih (a u) (pull 1 b f) (fun w hw _ => step u y f hf w hw)
      rw [pull_apply,sq,one_apply_eq_self,map_smul,LinearMap.smul_apply,smul_eq_mul] at z
      rw [pow_succ,mul_apply_eq_comp]
      exact (mul_eq_zero.mp z).resolve_left nd
  exact powersOn ⊤ (fun _ _ _ _ e => ha e) (fun _ _ => Submodule.mem_top)
    (c (b y)) x Submodule.mem_top (fun m => aux m x c h)

variable [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ N]

private theorem reset (keep : Injective (A (F i)))
    (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (edit : Change (B (F i)) (B (G i)))
    (off : Bad A B x y i c) (live : c y x ≠ 0) :
    ∃ (p : N) (v : N →ₗ[ℤ] ℤ), Signal A B i p v := by
  obtain ⟨a,r,ea⟩ := inverse ha
  obtain ⟨b,e,eb⟩ := inverse hb
  obtain ⟨q,v,move⟩ := edit
  let p := b q
  let R := b.comp (B (F i))
  have eq (z : N) : e • z = R z + v z • p := by
    have h := congrArg b (move z)
    rwa [eb.left,map_add,map_smul] at h
  obtain ⟨z,nz,hz⟩ : ∃ z, z ≠ 0 ∧ B (F i) z = 0 := by
    by_contra none
    apply live
    have inj : Injective (B (F i)) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro z h
      by_contra nh
      exact none ⟨z,nh,h⟩
    apply prior keep inj
    intro m
    have t := off (List.replicate (m+1) (F i))
      (by simp [Clean,F]) (by simp [List.replicate_succ])
    rwa [List.reverse_replicate,repeatWalk,repeatWalk] at t
  have vp : v p = e := by
    have rel := eq z
    have e0 : R z = 0 := by rw [show R z = b (B (F i) z) from rfl,hz,map_zero]
    rw [e0,zero_add] at rel
    have vn : v z ≠ 0 := by
      intro h
      exact smul_ne_zero eb.nz nz (by rw [rel,h,zero_smul])
    have test := congrArg v rel
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm e] at test
    exact (mul_left_cancel₀ vn test).symm
  have sq (z : N) : R (R z) = e • R z := by
    have h := congrArg v (eq z)
    rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,vp,mul_comm e] at h
    have zero := add_right_cancel (h.symm.trans (zero_add _).symm)
    have t := eq (R z)
    rw [zero,zero_smul,add_zero] at t
    exact t.symm
  refine ⟨p,v,?_⟩
  intro u s f hf
  have van : f (R s) u = 0 :=
    project (a := (A (F i)).comp a) (b := R)
      (keep.comp (inverse_inj ea)) eb.nz sq
      (fun _ _ _ h => before ha hb ea eb h) hf
  have rel := congrArg (fun w => f w u) (eq s)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,van,zero_add] at rel
  constructor
  · intro non
    exact mul_ne_zero_iff.mp (by rw [← rel]; exact mul_ne_zero eb.nz non)
  · rintro ⟨nv,nf⟩ h
    exact mul_ne_zero nv nf (by rw [← rel,h,mul_zero])

end Reset

namespace Reset
open Function
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {A : L → Module.End ℤ M} {B : L → Module.End ℤ N}
    {x : M} {y : N} {i : K} {c : PairTest M N}

private def Reads (A : L → Module.End ℤ M) (B : L → Module.End ℤ N)
    (x : M) (y : N) (C : K → PairTest M N) : Prop :=
  ∀ w, Legal w → ∀ k, C k (walk B y w.reverse) (walk A x w) ≠ 0 ↔ good w k

/- After a suffix q has been fixed, the second reader has already
   processed it, while the first will process it at the very end. -/
private def After (A : L → Module.End ℤ M) (B : L → Module.End ℤ N)
    (C : K → PairTest M N) (i : K) (q : List L) (x : M) (y : N) : Prop :=
  ∀ w, Legal (w ++ q) → ∀ k, k ≠ i →
    (C k (walk B y w.reverse) (walk A x (w ++ q)) ≠ 0 ↔ good (w ++ q) k)

variable {C : K → PairTest M N} {q : List L} {k : K} {p : N} {v : N →ₗ[ℤ] ℤ}

private theorem start (h : Reads A B x y C) (i : K) : After A B C i [] x y := by
  intro w hw k _
  rw [List.append_nil] at hw ⊢
  exact h w hw k

private theorem advance (h : After A B C i q x y) (e : L) :
    After A B C i (e :: q) x (B e y) := by
  intro w hw k hk
  have t := h (w ++ [e]) (by simpa only [List.append_assoc,List.singleton_append] using hw) k hk
  simpa only [List.reverse_append,List.reverse_singleton,List.append_assoc,List.singleton_append,
    walkCons] using t

private theorem peek (h : After A B C i q x y) (l : Legal q) (hk : k ≠ i) :
    C k y (walk A x q) ≠ 0 ↔ good q k := h [] l k hk

private theorem pass (h : After A B C i q x y) (sig : Signal A B i p v)
    (w : List L) (hw : Legal (w ++ q)) (hk : k ≠ i) :
    v y ≠ 0 ∧ C k (walk B p w.reverse) (walk A x (w ++ q)) ≠ 0 ↔ good (w ++ q) k := by
  let f := pull (word A q) (word B w.reverse) (C k)
  have off : Bad A B (walk A x w) y i f := by
    intro t ht hi
    have ok : Legal (w ++ t ++ q) := by
      unfold Legal at *
      unfold Clean at ht
      rw [List.filter_append,List.filter_append,ht,List.append_nil]
      rwa [List.filter_append] at hw
    by_contra live
    have z := (h (w ++ t) ok k hk).mp (by
      simpa only [f,pull_apply,word_apply,cat,List.reverse_append] using live)
    have no := z (F i) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hi))))
    exact hk (Option.some.inj (no.resolve_left (by simp))).symm
  have z := sig _ _ _ off
  simp only [f,pull_apply,word_apply,← cat] at z
  exact z.symm.trans (h w hw k hk)

private theorem changeState (h : After A B C i q x y) (sig : Signal A B i p v)
    (nz : v y ≠ 0) : After A B C i q x p := by
  intro w hw k hk
  exact (and_iff_right nz).symm.trans (pass h sig w hw hk)

private theorem restore (h : After A B C i q x y) (sig : Signal A B i p v)
    (hw : Legal q) (hk : k ≠ i) (g : good q k) :
    v y ≠ 0 ∧ After A B C i q x p := by
  have nz := ((pass h sig [] hw hk).mpr g).1
  exact ⟨nz,changeState h sig nz⟩

private theorem firstReset [IsNoetherian ℤ M] [IsNoetherian ℤ N]
    [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ N] (h : Reads A B x y C)
    (keep : Injective (A (F i))) (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (edit : Change (B (F i)) (B (G i))) (hk : k ≠ i) :
    ∃ (p : N) (v : N →ₗ[ℤ] ℤ), Signal A B i p v ∧ After A B C i [] x p := by
  have off : Bad A B x y i (C k) := by
    intro w hw he
    have legal : Legal w := by unfold Clean at hw; simp [Legal,hw]
    by_contra live
    have no := (h w legal k).mp live (F i) he
    exact hk (Option.some.inj (no.resolve_left (by simp))).symm
  obtain ⟨p,v,s⟩ := reset keep ha hb edit off
    ((h [] (by simp [Legal]) k).mpr (by simp [good]))
  exact ⟨p,v,s,(restore (start h i) s (by simp [Legal]) hk (by simp [good])).2⟩

end Reset

namespace Reset
open Function
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {A : L → Module.End ℤ M} {B : L → Module.End ℤ N}

private theorem reverseLift (w t : List L) :
    (w ++ (t.flatMap fun e => e :: w)).reverse =
      w.reverse ++ (t.reverse.flatMap fun e => e :: w.reverse) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [List.reverse_append] at ih
    simp only [List.flatMap_cons,List.reverse_append,List.reverse_cons,
      List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc,
      List.singleton_append]
    rw [← List.append_assoc _ w.reverse,ih]
    simp only [List.append_assoc]

/- Choose a product whose kernel is maximal among products of nonblank flags. -/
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
    {C : Out n} {w : List L} (h : Opposite A B x y C) (fw : Flags w) :
    Reads (fun l => (word A w).comp (A l)) (shrink (word B w.reverse) B)
      (word A w x) ((word B w.reverse).rangeRestrict y)
      (fun k => (C k).comp (LinearMap.range (word B w.reverse)).subtype) := by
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
  have hy : (LinearMap.range (word B w.reverse)).subtype
      (walk (shrink (word B w.reverse) B) ((word B w.reverse).rangeRestrict y) t.reverse) =
      runB B y (w ++ (t.flatMap fun e => e :: w)).reverse := by
    have e := lifted (A := B) (B := shrink (word B w.reverse) B)
      (w := w.reverse) (LinearMap.range (word B w.reverse)).subtype (fun _ _ => rfl)
        ((word B w.reverse).rangeRestrict y) t.reverse
    change _ = walk B (word B w.reverse y) (t.reverse.flatMap fun e => e :: w.reverse) at e
    simpa only [word_apply,walk,runB,List.foldl_append,reverseLift] using e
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
    walk A z q = 0 := by
  have changed := changeState h sig live
  have vanish (m : K) (hm : m ≠ i) : C m p (walk A z q) = 0 :=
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
      (bad : ∀ m, ¬good q m) (ok : Legal q) : walk A z q = 0 := by
    by_contra nz
    have miss (m : K) (hm : m ≠ i) : C m p (walk A z q) = 0 :=
      Classical.byContradiction fun e => bad m ((peek hz ok hm).mp e)
    have dep := sameKer red (liveV blue) roff (miss j hj)
    exact blue (dep.symm nz (C k p) (miss k hk))
  refine ⟨red,blue,roff,boff,?_,?_⟩
  · apply cross (changeState (advance hj' (F k)) sig vk)
    · intro m h
      have pair : k = m ∧ j = m := by simpa [good,F] using h
      exact ne (pair.2.trans pair.1.symm)
    · simp [Legal,F]
  · apply cross (changeState (advance hk' (F j)) sig vj)
    · intro m h
      have pair : j = m ∧ k = m := by simpa [good,F] using h
      exact ne (pair.1.trans pair.2.symm)
    · simp [Legal,F]

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

private theorem identify {p : N} {v : N →ₗ[ℤ] ℤ} {e : L}
    (sig : Signal A B i p v) (basis : Axes A x (C j p) (C k p) j k)
    (hj : j ≠ i) (hk : k ≠ i) (h : Reads A B x y C)
    (change : Change (B D) (B e))
    (atY : v (B D y) = 0) (atZ : v (B D (B (F i) y)) = 0)
    (legal : Legal [e]) {l : K} (hl : l ≠ i) (ok : good [e] l)
    (nz : A (F i) (A e x) ≠ 0) : B e (B (F i) y) = B D (B (F i) y) := by
  have hit : v (B e y) ≠ 0 := (restore (advance (start h i) e) sig legal hl ok).1
  have miss : v (B e (B (F i) y)) = 0 := by
    by_contra live
    apply nz
    apply dark (advance (advance (start h i) (F i)) e) sig basis hj hk _ _ live
    · change Legal ([e] ++ [F i])
      unfold Legal
      rw [List.filter_append,show [F i].filter (fun l => l.1.isNone) = [] from rfl,List.append_nil]
      exact legal
    · intro m hm g
      have eq := g (F i) (by simp)
      exact hm (Option.some.inj (eq.resolve_left (by simp))).symm
  obtain ⟨a,b,t⟩ := change
  rw [t,map_add,atY,zero_add,map_smul,smul_eq_mul] at hit
  rw [t,map_add,atZ,zero_add,map_smul,smul_eq_mul] at miss
  rw [t,(mul_eq_zero.mp miss).resolve_right (right_ne_zero_of_mul hit),zero_smul,add_zero]

variable [IsNoetherian ℤ N] [Module.IsTorsionFree ℤ N]

/- Two other colours give independent directions after the reset.
   With an injective last step, both wrong colours and a marked blank
   then agree on the second reader. -/
private theorem needSmall (h : Reads A B x y C)
    (a : ∀ l, Change (A D) (A (F l))) (b : Side B)
    (ha : Injective (A (G i))) (hb : Injective (B (G i)))
    (hj : j ≠ i) (hk : k ≠ i) (ne : j ≠ k) (keep : Injective (A (F i))) :
    False := by
  obtain ⟨p,v,sig,init⟩ := firstReset h keep ha hb (b.flag i) hj
  have basis := axes init sig hj hk ne
  have nd := basis.blank a keep (alive h j) (alive h k)
  have atY : v (B D y) = 0 := by
    by_contra live
    exact nd (dark (advance (start h i) D) sig basis hj hk (by simp [Legal,D])
      (by intro m _; simp [good,D]) live)
  have atZ : v (B D (B (F i) y)) = 0 := by
    by_contra live
    exact nonzero keep nd (dark (advance (advance (start h i) (F i)) D) sig basis hj hk
      (by simp [Legal,D,F]) (by intro m _; simp [good,D,F]) live)
  let f := (C i (B D (B (F i) y))).comp (A (F i))
  have hit : f (A U x) ≠ 0 := by
    have z : C i (B U (B (F i) y)) (A (F i) (A U x)) ≠ 0 :=
      (h [U,F i] (by simp [Legal,F,U]) i).mpr (by simp [good,F,U])
    rw [identify sig basis hj hk h b.mark atY atZ (by simp [Legal,U]) hj
      (by simp [good,U]) (liveV z)] at z
    exact z
  have part (m : K) (hm : m ≠ i) : f (A (F m) x) = 0 := by
    by_contra e
    have eq := identify sig basis hj hk h (b.colour m) atY atZ (by simp [Legal,F])
      hm (by simp [good,F]) (nonzero keep (alive h m))
    have z : C i (B (F m) (B (F i) y)) (A (F i) (A (F m) x)) ≠ 0 := by
      rw [eq]
      exact e
    have bad := (h [F m,F i] (by simp [Legal,F]) i).mp z
    simp [good,F,hm] at bad
  exact hit (plane basis.red basis.redOff (alive h k) (part j hj) (part k hk) _)

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

private def Pure (C : K → N →ₗ[ℤ] Test) (z : N) (t : V) (i : K) :=
  ∀ k, C k z t ≠ 0 ↔ i = k

variable {z : N} {p q : V}

private theorem Pure.on (h : Pure C z p i) : C i z p ≠ 0 := (h i).mpr rfl

private theorem Pure.off (h : Pure C z p i) (ne : i ≠ j) : C j z p = 0 :=
  Classical.byContradiction fun e => ne ((h j).mp e)

private theorem Pure.apart (a : Pure C z p i) (b : Pure C z q j) (ne : i ≠ j)
    (h : Along p q) : False := b.on (h _ (a.off ne))

private theorem Pure.missing (a : Pure C z p i) (b : Pure C z q j)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (t : V) : C k z t = 0 :=
  plane a.on (b.off ij.symm) (liveV b.on) (a.off ik) (b.off jk) t

private structure Data (A : L → EndV) (B : L → Module.End ℤ N) (x : V)
    (y : N) (C : K → N →ₗ[ℤ] Test) : Prop where
  read : Reads A B x y C
  slim : ∀ i, Small (A (F i))

private theorem Data.path (d : Data A B x y C) (i : K) (w : List L)
    (hw : Legal w) (k : K) :
    A (F i) (walk A x w) ≠ 0 ∧ C k (walk B (B (F i) y) w.reverse) (A (F i) x) ≠ 0 ↔
      good w k ∧ i = k := by
  have t := d.read (w ++ [F i]) (by simpa [Legal,F] using hw) k
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,walkCons,walk_snoc] at t
  have r : good (w ++ [F i]) k ↔ good w k ∧ i = k := by
    simp [good,F,or_imp,forall_and]
  rw [r] at t
  constructor
  · rintro ⟨nz,h⟩
    exact t.mp ((d.slim i _ nz x).live h)
  · intro h
    have e := t.mpr h
    exact ⟨liveV e,(d.slim i x (alive d.read i) _).live e⟩

private theorem Data.trace (d : Data A B x y C) {e g : L} {a : N} {r : N →ₗ[ℤ] ℤ}
    (h : ∀ z, B g z = B e z + r z • a) (w : List L) (he : Legal (e :: w))
    (hg : Legal (g :: w)) (bad : ¬good (e :: w) i) (ok : good (g :: w) i)
    (nz : A (F i) (walk A (A e x) w) ≠ 0) :
    Pure C a (A (F i) x) i ∧ r (walk B (B (F i) y) w.reverse) ≠ 0 := by
  have ee (k : K) := d.path i (e :: w) he k
  have gg (k : K) := d.path i (g :: w) hg k
  simp only [walkCons,List.reverse_cons,walk_snoc] at ee gg
  have miss (k : K) : C k (B e (walk B (B (F i) y) w.reverse)) (A (F i) x) = 0 := by
    by_contra nf
    obtain ⟨yes,rfl⟩ := (ee k).mp ⟨nz,nf⟩
    exact bad yes
  have test (k : K) : r (walk B (B (F i) y) w.reverse) * C k a (A (F i) x) ≠ 0 ↔
      i = k := by
    have live := ((gg i).mpr ⟨ok,rfl⟩).1
    have eq := gg k
    rw [and_iff_right live,h,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,miss,zero_add] at eq
    exact eq.trans ⟨And.right,fun same => ⟨same ▸ ok,same⟩⟩
  have nr := left_ne_zero_of_mul ((test i).mpr rfl)
  exact ⟨fun k => ⟨fun t => (test k).mp (mul_ne_zero nr t),
    fun e => right_ne_zero_of_mul ((test k).mpr e)⟩,nr⟩

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

variable {a : N} {r : N →ₗ[ℤ] ℤ}

private theorem Data.force (d : Data A B x y C)
    (h : ∀ z, B (G j) z = B (F j) z + r z • a) (ne : j ≠ i)
    (nz : A (F i) (A (F j) x) ≠ 0) :
    Pure C a (A (F i) x) i ∧ r (B (F i) y) ≠ 0 :=
  d.trace h [] (by simp [Legal,F]) (by simp [Legal,G])
    (by simp [good,F,ne]) (by simp [good,G]) nz

private theorem Data.forceFlag (d : Data A B x y C)
    (h : ∀ z, B (G j) z = B (F j) z + r z • a) (ne : j ≠ i) (k : K)
    (nz : A (F i) (A (G k) (A (F j) x)) ≠ 0) : Pure C a (A (F i) x) i :=
  (d.trace h [G k] (by simp [Legal,F,G]) (by simp [Legal,G])
    (by simp [good,F,G,ne]) (by simp [good,G]) nz).1

private theorem Data.forceU (d : Data A B x y C)
    (h : ∀ z, B (G j) z = B (F j) z + r z • a) (ne : j ≠ i)
    (nz : A (F i) (A U (A (F j) x)) ≠ 0) : Pure C a (A (F i) x) i :=
  (d.trace h [U] (by simp [Legal,F,U]) (by simp [Legal,G,U])
    (by simp [good,F,U,ne]) (by simp [good,G,U]) nz).1

private theorem Data.forceBlank (d : Data A B x y C)
    (h : ∀ z, B U z = B D z + r z • a)
    (nz : A (F i) (A D x) ≠ 0) : Pure C a (A (F i) x) i ∧ r (B (F i) y) ≠ 0 :=
  d.trace h [] (by simp [Legal,D]) (by simp [Legal,U])
    (by simp [good,D]) (by simp [good,U]) nz

private theorem Data.oneLine (d : Data A B x y C) (b : Side B)
    (line : ∀ i j, Along (A (F i) x) (A (F j) x)) : False := by
  obtain ⟨a,r,h⟩ := b.flag 0
  have u := (d.force h (i := 1) (by decide) ((line 0 1).move (again d.read 1))).1
  have v := (d.force h (i := 2) (by decide) ((line 0 2).move (again d.read 2))).1
  exact u.apart v (by decide) (line 1 2)

private theorem noThin {B : L → EndW n} {y : W n} {C : Out n}
    (b : Side B) (ok : Opposite A B x y C) (i : K) : Injective (A (G i)) := by
  by_contra fail
  have small := notInjective fail
  have fw : Flags [G i] := fun _ h => ⟨i,List.mem_singleton.mp h⟩
  have h := reduced ok fw
  let T := word A [G i]
  let S := word B [G i].reverse
  have d : Data (fun e => T.comp (A e)) (shrink S B) (T x)
      (S.rangeRestrict y) (fun k => (C k).comp (LinearMap.range S).subtype) := by
    refine ⟨h,?_⟩
    intro k z nz v
    exact small (A (F k) z) nz (A (F k) v)
  apply d.oneLine (shrinkSide b S)
  intro k j
  exact small (A (F k) (T x)) (alive h k) (A (F j) (T x))

private theorem third (i : K) : ∃ j k : K, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

private theorem needAll {B : L → EndW n} {y : W n} {C : Out n}
    (a : ∀ l, Change (A D) (A (F l))) (b : Side B) (ok : Opposite A B x y C) :
    Data A B x y C := by
  have all := noThin b ok
  obtain ⟨w,fw,hb⟩ := choose_flags B
  have clean : Flags w.reverse := fun e he => fw e (List.mem_reverse.mp he)
  have ha := flag_product clean all
  have h := reduced ok clean
  rw [List.reverse_reverse] at h
  refine ⟨ok,?_⟩
  intro i
  apply notInjective
  intro keep
  obtain ⟨j,k,hj,hk,ne⟩ := third i
  exact needSmall h (fun l => (a l).lift (word A w.reverse)) (shrinkSide b (word B w))
    (ha.comp (all i)) (hb i) hj hk ne (ha.comp keep)

end Reset

def Late {M : Type} [AddCommGroup M] (A : L → Module.End ℤ M) (u : M) (i : K) :=
  ∃ l : M →ₗ[ℤ] ℤ, ∀ z, A (G i) z = A (F i) z + l z • u

def Early {M : Type} [AddCommGroup M] (A : L → Module.End ℤ M)
    (v : M →ₗ[ℤ] ℤ) (i : K) :=
  ∃ a : M, ∀ z, A (G i) z = A (F i) z + v z • a

structure Splits {M : Type} [AddCommGroup M] (A : L → Module.End ℤ M)
    (u : M) (v : M →ₗ[ℤ] ℤ) : Prop where
  mark : ∀ z, A U z = A D z + v z • u
  colour : ∀ i, Change (A D) (A (F i))
  flag : ∀ i, Late A u i ∨ Early A v i

theorem Splits.side {M : Type} [AddCommGroup M] {A : L → Module.End ℤ M}
    {u : M} {v : M →ₗ[ℤ] ℤ} (s : Splits A u v) : Side A := by
  refine ⟨⟨u,v,s.mark⟩,s.colour,?_⟩
  intro i
  rcases s.flag i with ⟨l,h⟩ | ⟨w,h⟩
  · exact ⟨u,l,h⟩
  · exact ⟨w,v,h⟩

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}

variable {a : N} {r : N →ₗ[ℤ] ℤ}

private def Fixed (A : L → EndV) (z : V) := ∀ i, Along z (A (G i) z)

/- An edge from j to i means that at least one of the indicated
   paths between their unmarked letters survives on the left. -/
private def Hit (A : L → EndV) (x : V) (j i : K) :=
  A (F i) (A (F j) x) ≠ 0 ∨
  (∃ k, A (F i) (A (G k) (A (F j) x)) ≠ 0) ∨
  A (F i) (A U (A (F j) x)) ≠ 0

private theorem Data.shift (d : Data A B x y C) (h : K) :
    Data A B x (B (G h) y) (fun k => ((C k).flip.comp (A (G h))).flip) := by
  refine ⟨?_,d.slim⟩
  intro w hw k
  have t := d.read (w ++ [G h]) (by simpa [Legal,G] using hw) k
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,walkCons,walk_snoc] at t
  have eq : good (w ++ [G h]) k ↔ good w k := by simp [good,G]
  exact t.trans eq

private theorem Data.hit (d : Data A B x y C)
    (h : ∀ z, B (G j) z = B (F j) z + r z • a) (ne : j ≠ i)
    (t : Hit A x j i) : Pure C a (A (F i) x) i := by
  rcases t with live | ⟨l,live⟩ | live
  · exact (d.force h ne live).1
  · exact d.forceFlag h ne l live
  · exact d.forceU h ne live

private theorem Data.miss (d : Data A B x y C) (t : ¬Hit A x j i) :
    A (F i) (A (F j) x) = 0 ∧ Fixed A (A (F j) x) := by
  have e : A (F i) (A (F j) x) = 0 := Classical.byContradiction fun n => t (Or.inl n)
  refine ⟨e,fun l => kernel (alive d.read i) (alive d.read j) e ?_⟩
  exact Classical.byContradiction fun n => t (Or.inr (Or.inl ⟨l,n⟩))

private theorem Data.both (d : Data A B x y C) (b : Side B)
    (ji : j ≠ i) (jk : j ≠ k) (ik : i ≠ k) (t : Hit A x j i) (s : Hit A x j k) :
    Fixed A (A (F i) x) := by
  obtain ⟨a,r,h⟩ := b.flag j
  have base := d.hit h ji t
  have other := d.hit h jk s
  intro l
  have endTest : Pure C a (A (G l) (A (F i) x)) i := (d.shift l).hit h ji t
  exact sameKer other.on (alive d.read i) (base.off ik) (endTest.off ik)

private theorem Data.own (d : Data A B x y C)
    (h : ∀ z, B (G j) z = B (F j) z + r z • a) (nz : r (B (F j) y) ≠ 0)
    (ne : j ≠ i) : C i a (A (F j) x) = 0 := by
  have left : C i (B (F j) (B (F j) y)) (A (F j) x) = 0 := by
    by_contra nf
    exact ne (((d.path j [F j] (by simp [Legal,F]) i).mp ⟨again d.read j,nf⟩).2)
  have right : C i (B (G j) (B (F j) y)) (A (F j) x) = 0 := by
    have live := ((d.path j [G j] (by simp [Legal,G]) j).mpr (by simp [good,G])).1
    by_contra nf
    exact ne (((d.path j [G j] (by simp [Legal,G]) i).mp ⟨live,nf⟩).2)
  rw [h,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,left,
    zero_add] at right
  exact (mul_eq_zero.mp right).resolve_left nz

private theorem Data.double (d : Data A B x y C)
    (h : ∀ z, B (G j) z = B (F j) z + r z • a)
    (ji : j ≠ i) (jk : j ≠ k) (ik : i ≠ k)
    (t : Hit A x j i) (s : Hit A x j k) : r (B (F j) y) = 0 := by
  by_contra nz
  have one := d.hit h ji t
  have two := d.hit h jk s
  have dep := sameKer one.on (alive d.read k) (two.off ik.symm) (d.own h nz ji)
  exact two.on (dep.symm (alive d.read j) _ (d.own h nz jk))

private theorem exceptional (C : K → N →ₗ[ℤ] Test) (a : N) (A : L → EndV) (x : V) :
    ∃ i, ¬Pure C a (A (F i) x) i := by
  by_contra! h
  exact (h 2).on ((h 0).missing (h 1) (by decide) (by decide) (by decide) _)

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}
variable {u : V} {v : Test} {a : N} {r : N →ₗ[ℤ] ℤ}

private structure Core (A : L → EndV) (B : L → Module.End ℤ N) (x : V)
    (y : N) (C : K → N →ₗ[ℤ] Test) (u : V) (v : Test)
    (a : N) (r : N →ₗ[ℤ] ℤ) : Prop extends Data A B x y C where
  left : Splits A u v
  right : Splits B a r
  flags : ∀ i, Injective (A (G i))

private theorem Core.outside (d : Core A B x y C u v a r)
    {w : V} {l : Test} (h : ∀ z, A (G i) z = A (F i) z + l z • w)
    (line : Along (A (F i) x) w) : False := by
  have dep (z : V) : Along (A (F i) x) (A (G i) z) := by
    intro f hf
    rw [h,map_add,d.slim i x (alive d.read i) z f hf,map_smul,line f hf,smul_zero,add_zero]
  have all (p q : K) : Along (A (F p) x) (A (F q) x) :=
    pullLine (d.flags i)
      (((dep _).symm (nonzero (d.flags i) (alive d.read p))).trans (dep _))
  exact d.toData.oneLine d.right.side all

private theorem Core.earlyZero (d : Core A B x y C u v a r) (s : Early A v i)
    (fix : Fixed A (A (F i) x)) : v (A (F i) x) = 0 := by
  obtain ⟨w,h⟩ := s
  by_contra nz
  apply d.outside h
  intro f hf
  have t := fix i f hf
  rw [h,map_add,d.slim i x (alive d.read i) _ f hf,zero_add,map_smul,
    smul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left nz

private theorem Core.needsRight (d : Core A B x y C u v a r)
    (e : v (A (F i) x) = 0) : r (B (F i) y) ≠ 0 := by
  intro f
  have live : C i (B (F i) (B U (B (F i) y))) (A (F i) (A U (A (F i) x))) ≠ 0 :=
    (d.read [F i,U,F i] (by simp [Legal,F,U]) i).mpr (by simp [good,F,U])
  rw [d.left.mark,e,zero_smul,add_zero,d.right.mark,f,zero_smul,add_zero] at live
  have no := (d.read [F i,D,F i] (by simp [Legal,F,D]) i).mp live
  simp [good,F,D] at no

private theorem Core.toLate (d : Core A B x y C u v a r) (ij : i ≠ j)
    (line : Along (A (F i) x) (A (F j) x))
    (nz : r (B (F i) y) ≠ 0) : Late B a i := by
  rcases d.right.flag i with l | ⟨w,h⟩
  · exact l
  have t := (d.toData.force h ij (line.move (again d.read j))).1
  exact (t.on (line _ (d.toData.own h nz ij))).elim

/- A fixed early colour kills the common input functional on its
   own image. Every other early colour must then have that very
   same image, but the right flag comparison separates the two. -/
private theorem Core.earlyPair (d : Core A B x y C u v a r) (ij : i ≠ j)
    (s : Early A v i) (t : Early A v j) (fix : Fixed A (A (F i) x)) : False := by
  have e := d.earlyZero s fix
  obtain ⟨w,h⟩ := t
  have same : A (G j) (A (F i) x) = A (F j) (A (F i) x) := by
    rw [h,e,zero_smul,add_zero]
  have nz := nonzero (d.flags j) (alive d.read i)
  rw [same] at nz
  have line := fix j
  rw [same] at line
  have dep := line.trans (d.slim j _ nz x)
  have rev := dep.symm (alive d.read j)
  obtain ⟨_,m⟩ := d.toLate ij dep (d.needsRight e)
  obtain ⟨_,n⟩ := d.toLate ij.symm rev (d.needsRight (i := j) (dep v e))
  have a1 := (d.toData.force m ij (dep.move (again d.read j))).1
  have a2 := (d.toData.force n ij.symm (rev.move (again d.read i))).1
  exact a2.apart a1 ij dep

private theorem Core.lateCross (d : Core A B x y C u v a r)
    (s : Late A u i) (t : Late A u j) (fix : Fixed A (A (F i) x)) :
    A (F j) (A (F i) x) ≠ 0 := by
  intro off
  obtain ⟨_,m⟩ := s
  obtain ⟨l,h⟩ := t
  have live := nonzero (d.flags j) (alive d.read i)
  rw [h,off,zero_add] at live
  have nz : l (A (F i) x) ≠ 0 := fun e => live (by rw [e,zero_smul])
  apply d.outside m
  intro f hf
  have eq := fix j f hf
  rw [h,off,zero_add,map_smul,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left nz

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}
variable {u : V} {v : Test} {a : N} {r : N →ₗ[ℤ] ℤ}

private theorem other (i j : K) : ∃ k : K, i ≠ k ∧ j ≠ k := by
  obtain ⟨s,t,si,ti,st⟩ := third i
  by_cases e : j = s
  · exact ⟨t,ti.symm,by rw [e]; exact st⟩
  exact ⟨s,si.symm,e⟩

private theorem Core.uniqueEarly (d : Core A B x y C u v a r) (ij : i ≠ j)
    (s : Early A v i) (t : Early A v j) : False := by
  obtain ⟨k,ik,jk⟩ := other i j
  by_cases e : Hit A x i j
  · by_cases f : Hit A x i k
    · exact d.earlyPair ij.symm t s (d.toData.both d.right.side ij ik jk e f)
    · exact d.earlyPair ij s t (d.toData.miss f).2
  exact d.earlyPair ij s t (d.toData.miss e).2

/- When i sees the blank image, at least one of the two edges
   from i to the other colours is missing. This works for either
   possible flag placement on the right. -/
private theorem Core.noFork (d : Core A B x y C u v a r)
    (live : A (F i) (A D x) ≠ 0) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (one : Hit A x i j) (two : Hit A x i k) : False := by
  obtain ⟨p,nz⟩ := d.toData.forceBlank d.right.mark live
  rcases d.right.flag i with ⟨l,h⟩ | ⟨w,h⟩
  · have u1 := d.toData.hit h ij one
    have u2 := d.toData.hit h ik two
    exact p.on (u1.missing u2 jk ij.symm ik.symm _)
  · exact nz (d.toData.double h ij ik jk one two)

private theorem Core.regular (d : Core A B x y C u v a r)
    (live : A (F i) (A D x) ≠ 0) : Fixed A (A (F i) x) := by
  obtain ⟨j,k,ji,ki,jk⟩ := third i
  by_cases one : Hit A x i j
  · exact (d.toData.miss (d.noFork live ji.symm ki.symm jk one)).2
  exact (d.toData.miss one).2

private theorem Core.blankLine (d : Core A B x y C u v a r)
    (bad : ¬Pure C a (A (F i) x) i) (nt : A D x ≠ 0) :
    A (F i) (A D x) = 0 ∧ Fixed A (A D x) := by
  have off : A (F i) (A D x) = 0 := by
    by_contra nz
    exact bad (d.toData.forceBlank d.right.mark nz).1
  refine ⟨off,fun l => kernel (alive d.read i) nt off ?_⟩
  by_contra nz
  exact bad (d.toData.trace d.right.mark [G l] (by simp [Legal,D,G]) (by simp [Legal,U,G])
    (by simp [good,D,G]) (by simp [good,U,G]) nz).1

private theorem Core.hidden (d : Core A B x y C u v a r)
    (nt : A D x ≠ 0) (hold : Fixed A (A D x)) (off : A (F i) (A D x) = 0) :
    Early A v i := by
  rcases d.left.flag i with ⟨l,h⟩ | e
  · have flag := nonzero (d.flags i) nt
    rw [h,off,zero_add] at flag
    have nz : l (A D x) ≠ 0 := fun e => flag (by rw [e,zero_smul])
    have kill := line_of_zero ((hold i).map (A (F i))) off
    rw [h,off,zero_add,map_smul] at kill
    have no : A (F i) u = 0 := Classical.byContradiction fun n => smul_ne_zero nz n kill
    have live : A (F i) (A U x) ≠ 0 :=
      liveV ((d.read [U,F i] (by simp [Legal,U,F]) i).mpr (by simp [good,U,F]))
    exact (live (by rw [d.left.mark,map_add,off,map_smul,no,smul_zero,add_zero])).elim
  exact e

end Reset

namespace Reset
open Function
variable {N : Type} [AddCommGroup N] {A : L → EndV} {B : L → Module.End ℤ N}
    {x : V} {y : N} {C : K → N →ₗ[ℤ] Test} {i j k : K}
variable {u : V} {v : Test} {a : N} {r : N →ₗ[ℤ] ℤ}

/- A nonzero blank image is preserved by all flags. Its unique
   invisible colour must be early. The two remaining colours are
   late and meet each other, so neither can meet that first one. -/
private theorem Core.nonzeroBlank (d : Core A B x y C u v a r)
    (nt : A D x ≠ 0) : False := by
  obtain ⟨i,bad⟩ := exceptional C a A x
  obtain ⟨off,hold⟩ := d.blankLine bad nt
  have early := d.hidden nt hold off
  have late {m : K} (ne : m ≠ i) : Late A u m :=
    (d.left.flag m).resolve_right (fun s => d.uniqueEarly ne s early)
  have live {m : K} (ne : m ≠ i) : A (F m) (A D x) ≠ 0 :=
    fun e => d.uniqueEarly ne (d.hidden nt hold e) early
  have kill {m l : K} (mi : m ≠ i) (li : l ≠ i) (ml : m ≠ l) :
      A (F i) (A (F m) x) = 0 := by
    have link := d.lateCross (late mi) (late li) (d.regular (live mi))
    exact (d.toData.miss (d.noFork (live mi) ml mi li (Or.inl link))).1
  obtain ⟨j,k,ji,ki,jk⟩ := third i
  have dep := kernel (alive d.read i) (alive d.read j) (kill ji ki jk) (kill ki ji jk.symm)
  exact (d.toData.forceBlank d.right.mark (live ji)).1.apart
    (d.toData.forceBlank d.right.mark (live ki)).1 jk dep

private theorem Core.zeroMap (d : Core A B x y C u v a r)
    (dead : A D x = 0) (z : V) : A D z = 0 := by
  by_contra nz
  have dep (l : K) := share (d.left.colour l) (d.slim l) dead (alive d.read l) z
  exact d.toData.oneLine d.right.side (fun l m => (dep l).trans ((dep m).symm nz))

/- If the blank image is zero, the entire blank map is zero.
   Its marked version has only one output line, so every pair
   of colours is connected by a path through the marked blank. -/
private theorem Core.zeroBlank (d : Core A B x y C u v a r)
    (dead : A D x = 0) : False := by
  have small : Small (A U) := rank (a := u) (b := v)
    (fun z => by rw [d.left.mark,d.zeroMap dead,zero_add])
  have nz (l : K) : A U (A (F l) x) ≠ 0 := by
    intro e
    exact checkMark d.read l (by rw [e,map_zero])
  have all (l m : K) : Hit A x l m :=
    Or.inr (Or.inr ((small _ (nz l) _).move (checkMark d.read m)))
  have hold (l : K) : Fixed A (A (F l) x) := by
    obtain ⟨m,s,ml,sl,ms⟩ := third l
    exact d.toData.both d.right.side ml ms sl.symm (all m l) (all m s)
  have late (l : K) : Late A u l := by
    rcases d.left.flag l with s | s
    · exact s
    have e := d.earlyZero s (hold l)
    exact (nz l (by rw [d.left.mark,d.zeroMap dead,e,zero_smul,add_zero])).elim
  obtain ⟨i,bad⟩ := exceptional C a A x
  have early {l : K} (ne : l ≠ i) : Early B r l := by
    rcases d.right.flag l with ⟨_,h⟩ | e
    · exact (bad (d.toData.hit h ne (all l i))).elim
    exact e
  obtain ⟨j,k,ji,ki,jk⟩ := third i
  obtain ⟨_,h⟩ := early ji
  obtain ⟨_,t⟩ := early ki
  have live := d.lateCross (late j) (late k) (hold j)
  exact (d.toData.force h jk live).2 (d.toData.double t ki jk.symm ji.symm (all k i) (all k j))

end Reset

theorem general {A : L → EndV} {B : L → EndW n} {x u : V} {v : Test} {y a : W n}
    {r : W n →ₗ[ℤ] ℤ} {C : Out n} (left : Splits A u v) (right : Splits B a r)
    (ok : Opposite A B x y C) : False := by
  have d : Reset.Core A B x y C u v a r :=
    ⟨Reset.needAll left.colour right.side ok,left,right,Reset.noThin right.side ok⟩
  by_cases e : A D x = 0
  · exact d.zeroBlank e
  exact d.nonzeroBlank e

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
    (i : K) (hi : r i ≤ 1) : Change (action (A D)) (action (A (F i))) := by
  obtain ⟨_,_,_,ch⟩ := a
  obtain ⟨l,m,h,w⟩ := ch i
  by_cases e : r i = 0
  · refine ⟨0,dot (m 0),?_⟩
    apply update
    intro j k
    simpa [F,D,e] using (w j k).1
  have one : r i = 1 := by omega
  refine ⟨l 0,dot (m 0),?_⟩
  apply update
  intro j k
  simpa [F,D,one,Fin.sum_univ_two] using (w j k).1

theorem fitSide {A : L → Mat n} {r p : K → ℕ} (a : fit n A r p)
    (one : ∀ i, r i ≤ 1) :
    ∃ (u : W n) (v : W n →ₗ[ℤ] ℤ), Splits (fun e => action (A e)) u v := by
  have simple := fun i => fitColour a i (one i)
  obtain ⟨u,v,sw,ch⟩ := a
  refine ⟨u,dot v,update sw,simple,?_⟩
  intro c
  obtain ⟨a,b,t,col⟩ := ch c
  by_cases e : p c = 0
  · right
    refine ⟨fun i => u i + ∑ k : Fin 2, if k.val < r c then t k * a k i else 0,?_⟩
    apply update
    intro i j
    simpa [F,G,e] using (col i j).2
  · left
    refine ⟨dot (fun j => v j + ∑ k : Fin 2, if k.val < p c then t k * b k j else 0),?_⟩
    apply update
    intro i j
    have neg (k : Fin 2) : ¬(p c ≤ k.val ∧ k.val < r c) := by
      have := one c
      omega
    simpa [F,G,neg] using (col i j).2

theorem coordinateLe {A : L → Mat 2} {B : L → Mat n} {x : V} {y : W n}
    {C : K → Fin 2 → W n} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit n B s t)
    (one : ∀ i, r i ≤ 1) (two : ∀ i, s i ≤ 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False := by
  obtain ⟨u,v,left⟩ := fitSide a one
  obtain ⟨l,m,right⟩ := fitSide b two
  exact general (x := x) (y := y) (C := output C) left right ok

theorem coordinate {A : L → Mat 2} {B : L → Mat n} {x : V} {y : W n}
    {C : K → Fin 2 → W n} {r p s t : K → ℕ}
    (a : fit 2 A r p) (b : fit n B s t)
    (one : ∀ i, r i = 1) (two : ∀ i, s i = 1)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      ∀ k : K, ((∑ i, ∑ j, C k i j * rawRun A x w i * rawRun B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some k)) : False :=
  coordinateLe (x := x) (y := y) (C := C) a b (fun i => (one i).le) (fun i => (two i).le) ok

end Against

theorem OG.S924f59fd7d58746d35bc237baaf1f8d1 : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 65 + 63) % 220) 0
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
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  apply Against.coordinate (x := x) (y := y) (C := C) hA hB
  · unfold table digit layout
    decide +kernel
  · unfold table digit layout
    decide +kernel
  · exact ok
