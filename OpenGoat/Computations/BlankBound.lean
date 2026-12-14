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

abbrev State (m : ℕ) := (Fin (m+1) → ℤ) × (Fin m → ℤ)

/-- The three groups of observations in rankOne are compatible in
    dimension exactly 2k-1, for each positive number k = m+1 of colours.
    This construction only addresses those observations. -/
theorem sharp (m : ℕ) :
    2 * (m + 1) = Module.finrank ℤ (State m) + 1 ∧
    ∃ (r s : Fin (m+1) → State m →ₗ[ℤ] ℤ) (v w : Fin (m+1) → State m)
      (u : State m) (h : Fin (m+1) → ℤ),
      (∀ i j, r i (v j) ≠ 0 ↔ j = i) ∧
      (∀ i j, r i (w j) = 0) ∧
      ∀ i j, s i (w j + h j • u) ≠ 0 ↔ j = i := by
  constructor
  · simp only [State, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  · let r : Fin (m+1) → State m →ₗ[ℤ] ℤ :=
      fun i => (LinearMap.proj i).comp (LinearMap.fst ℤ _ _)
    let t : Fin m → State m →ₗ[ℤ] ℤ :=
      fun i => (LinearMap.proj i).comp (LinearMap.snd ℤ _ _)
    let s : Fin (m+1) → State m →ₗ[ℤ] ℤ := Fin.cases (r 0) t
    let v : Fin (m+1) → State m := fun j => ((fun i => if j = i then 1 else 0), 0)
    let w : Fin (m+1) → State m := fun j => (0, fun i => if j = i.succ then 1 else 0)
    let h : Fin (m+1) → ℤ := fun j => if j = 0 then 1 else 0
    refine ⟨r,s,v,w,v 0,h,?_,?_,?_⟩
    · intro i j
      simp [r, v]
    · intro i j
      rfl
    · intro i j
      cases i using Fin.cases with
      | zero => by_cases hj : j = 0 <;> simp [s, r, w, v, h, hj]
      | succ i => simp [s, t, w, v]

end BlankBound
