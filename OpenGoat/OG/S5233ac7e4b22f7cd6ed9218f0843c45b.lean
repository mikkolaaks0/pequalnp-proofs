import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

import Mathlib.LinearAlgebra.Dimension.Constructions

namespace BlankBound

open Function

variable {k : ℕ} {W : Type} [AddCommGroup W]
local notation "K" => Fin k
local notation "X" => (Fin k → ℤ)
local notation "Z" => (W × ℤ)

private def combo (v : K → Z) : X →ₗ[ℤ] Z where
  toFun := fun a => ∑ i, a i • v i
  map_add' := by
    intro a b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    change (∑ i, (r * a i) • v i) = r • ∑ i, a i • v i
    simp only [mul_smul, Finset.smul_sum]

private theorem diagonal (r : K → Z →ₗ[ℤ] ℤ) (v : K → Z)
    (diag : ∀ i j, r i (v j) ≠ 0 ↔ j = i)
    (a : X) (zero : ∀ i, r i (combo v a) = 0) : a = 0 := by
  funext i
  have act := zero i
  change r i (∑ j, a j • v j) = 0 at act
  rw [map_sum, Finset.sum_eq_single i] at act
  · rw [map_smul, smul_eq_mul] at act
    exact (mul_eq_zero.mp act).resolve_right ((diag i i).mpr rfl)
  · intro j _ ne
    have off : r i (v j) = 0 := by
      by_contra hn
      exact ne ((diag i j).mp hn)
    rw [map_smul, off, smul_zero]
  · simp

/- The first k linear forms separate one set of k points and vanish on
   the other set. Only the latter points need be tested by the last k
   linear forms. This gives a block triangular system. -/
private theorem dimension [Module.Free ℤ W] [Module.Finite ℤ W] (r s : K → Z →ₗ[ℤ] ℤ) (v w : K → Z)
    (diag : ∀ i j, r i (v j) ≠ 0 ↔ j = i)
    (kill : ∀ i j, r i (w j) = 0)
    (diag' : ∀ i j, s i (w j) ≠ 0 ↔ j = i) : 2 * k ≤ Module.finrank ℤ W + 1 := by
  let T : X × X →ₗ[ℤ] Z := (combo v).coprod (combo w)
  have inh : Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,b⟩ h
    change combo v a + combo w b = 0 at h
    have ha : a = 0 := by
      apply diagonal r v diag
      intro i
      have hh := congrArg (r i) h
      rw [map_add, map_zero] at hh
      have hw : r i (combo w b) = 0 := by
        change r i (∑ j, b j • w j) = 0
        simp only [map_sum,map_smul,kill,smul_zero,Finset.sum_const_zero]
      rwa [hw, add_zero] at hh
    subst a
    rw [map_zero, zero_add] at h
    have hb : b = 0 := diagonal s w diag' b (by intro i; rw [h, map_zero])
    subst b
    rfl
  have le := LinearMap.finrank_le_finrank_of_injective inh
  simpa only [two_mul, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin] using le

/-- Let a reader store the vectors vⱼ on accepted monochromatic
inputs. Let wⱼ be its states after a final kept blank. Changing that
last blank to a deletion changes wⱼ by a scalar multiple of the same
vector u, since the two blank matrices differ by an outer product.
Whenever the other reader has the same state across colours for each
of these three experiments, its bilinear scores induce the linear
forms r and s below (the first two experiments use the same r).
Already these tests give a width lower bound for k colours. -/
theorem rankOne [Module.Free ℤ W] [Module.Finite ℤ W]
    (r s : K → W →ₗ[ℤ] ℤ) (v w : K → W) (u : W) (h : K → ℤ)
    (diag : ∀ i j, r i (v j) ≠ 0 ↔ j = i)
    (kill : ∀ i j, r i (w j) = 0)
    (diag' : ∀ i j, s i (w j + h j • u) ≠ 0 ↔ j = i) :
    2 * k ≤ Module.finrank ℤ W + 1 := by
  let f : Z →ₗ[ℤ] W := LinearMap.fst ℤ W ℤ
  let g : Z →ₗ[ℤ] W := f + (LinearMap.snd ℤ W ℤ).smulRight u
  exact dimension (fun i => (r i).comp f) (fun i => (s i).comp g)
    (fun j => (v j, 0)) (fun j => (w j, h j)) diag kill diag'

end BlankBound

namespace BlankTest
abbrev I := Fin 3
abbrev W := I → ℤ
abbrev Mat := I → W
abbrev L := Option I × Bool

def act (A : Mat) (x : W) : W := fun i => ∑ j, A i j * x j

def score (C : Mat) (y : W) : W →ₗ[ℤ] ℤ where
  toFun := fun x => ∑ i, ∑ j, C i j * x i * y j
  map_add' := by
    intro x z
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    change (∑ i, ∑ j, C i j * (r * x i) * y j) = r * ∑ i, ∑ j, C i j * x i * y j
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma switch (A B : Mat) (u v : W) (h : ∀ i j, B i j = A i j + u i * v j)
    (x : W) : act B x = act A x + (∑ j, v j * x j) • u := by
  ext i
  simp only [act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end BlankTest
open BlankTest
set_option maxHeartbeats 1400000 in
theorem OG.S5233ac7e4b22f7cd6ed9218f0843c45b : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),
  fit A ![2,2,2] ![2,2,2] ∧
  fit B ![0,0,0] ![0,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → (w.length ≤ 2 ∨ (w.filter fun e => e.1.isNone).length = 1) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro K V M D fit run
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  obtain ⟨u,v,sw,_⟩ := hA
  obtain ⟨_,_,_,col⟩ := hB
  have be (c : K) : B (some c,false) = B (none,false) := by
    obtain ⟨a,b,h,step⟩ := col c
    have z : (![0,0,0] : K → ℕ) c = 0 := by fin_cases c <;> rfl
    funext i j
    simpa [z] using (step i j).1
  let E (j : K) := act (A (some j,false)) x
  let F (i j : K) := act (A (some i,false)) (E j)
  let N (j : K) := act (A (none,false)) (E j)
  let H (j : K) := ∑ t, v t * E j t
  let Y (b : Bool) := act (B (none,false)) (act (B (none,b)) y)
  let r (i : K) := score (C i) (Y false)
  let s (i : K) := score (C i) (Y true)
  have diag (i j : K) : r i (F j j) ≠ 0 ↔ j = i := by
    have test := ok [(some j,false),(some j,false)] (by simp) (by simp)
      (Or.inl (by simp)) i
    simp only [run,List.foldl_cons,List.foldl_nil,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,be] at test
    simpa [r,score,Y,F,E,act] using test
  have kill (i j : K) : r i (N j) = 0 := by
    have test := ok [(some j,false),(none,false)] (by simp) (by simp)
      (Or.inl (by simp)) i
    simp only [run,List.foldl_cons,List.foldl_nil,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,be] at test
    simpa [r,score,Y,N,E,act] using test
  have live (i j : K) : s i (N j + H j • u) ≠ 0 ↔ j = i := by
    have test := ok [(some j,false),(none,true)] (by simp) (by simp)
      (Or.inl (by simp)) i
    simp only [run,List.foldl_cons,List.foldl_nil,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,be] at test
    have eq : N j + H j • u = act (A (none,true)) (E j) :=
      (BlankTest.switch _ _ u v sw _).symm
    rw [eq]
    simpa [s,score,Y,E,act] using test
  have dim := BlankBound.rankOne r s (fun j => F j j) N u H diag kill live
  simp [W,BlankTest.I] at dim
