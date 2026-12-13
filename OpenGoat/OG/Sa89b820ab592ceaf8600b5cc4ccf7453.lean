import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum

namespace AffineProof

private abbrev Sq (n : ℕ) (K : Type) := Fin n → Fin n → K
variable {K : Type} [Field K] {n : ℕ}

private def per (X : Sq n K) : K := ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)
private def cell (i j : Fin n) : Sq n K := fun r c => if r = i ∧ c = j then 1 else 0
private def minorP (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (X : Sq n K) : K :=
  ∑ σ : Equiv.Perm (Fin n), if ∀ r ∈ S, σ r = τ r then ∏ i ∈ Sᶜ, X i (σ i) else 0

-- A finite difference in a single entry pins that row of the permutation.
private theorem pin (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i ∉ S) (X : Sq n K) :
    minorP (insert i S) τ X = minorP S τ (X + cell i (τ i)) - minorP S τ X := by
  unfold minorP
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have split : Sᶜ = insert i (insert i S)ᶜ := by
    ext r
    by_cases h : r = i <;> simp [h, hi]
  have fresh : i ∉ (insert i S)ᶜ := by simp
  have rest : (∏ r ∈ (insert i S)ᶜ, (X + cell i (τ i) : Sq n K) r (σ r)) =
      ∏ r ∈ (insert i S)ᶜ, X r (σ r) := by
    apply Finset.prod_congr rfl
    intro r hr
    have ne : r ≠ i := fun e => fresh (e ▸ hr)
    simp [cell,ne]
  rw [split, Finset.prod_insert fresh, Finset.prod_insert fresh, rest]
  by_cases agrees : ∀ r ∈ S, σ r = τ r
  · rw [ite_eq_left agrees, ite_eq_left agrees]
    by_cases eq : σ i = τ i
    · have h : ∀ r ∈ insert i S, σ r = τ r := by
        intro r hr
        rcases Finset.mem_insert.mp hr with e | mem
        · subst r; exact eq
        · exact agrees r mem
      rw [ite_eq_left h]
      simp only [Pi.add_apply, cell, eq, and_self, ite_true]
      ring
    · simp [eq, cell]
  · simp [agrees]

private theorem transferPins (U V : Sq n K) (c : K)
    (relation : ∀ X, per (X+U) + c * per (X+V) = (1+c)*per X)
    (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (X : Sq n K) :
    minorP S τ (X+U) + c * minorP S τ (X+V) = (1+c)*minorP S τ X := by
  induction S using Finset.induction_on generalizing X with
  | empty => simpa [minorP,per] using relation X
  | @insert i S hi ih =>
    rw [pin S τ i hi, pin S τ i hi, pin S τ i hi,
      add_right_comm X U, add_right_comm X V]
    linear_combination ih (X + cell i (τ i)) - ih X

private theorem fixed_add (σ τ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (agrees : ∀ i ∈ Tᶜ, σ i = τ i) (i : Fin n) (hi : i ∈ T) :
    τ.symm (σ i) ∈ T := by
  by_contra outside
  have eq := agrees _ (Finset.mem_compl.mpr outside)
  rw [Equiv.apply_symm_apply] at eq
  apply outside
  rw [σ.injective eq]
  exact hi

private theorem leave_one (i : Fin n) (τ : Equiv.Perm (Fin n)) (X : Sq n K) :
    minorP {i}ᶜ τ X = X i (τ i) := by
  unfold minorP
  rw [Finset.sum_eq_single τ]
  · simp
  · intro σ _ ne
    apply ite_eq_right
    intro fixed
    apply ne
    ext1 r
    by_cases hr : r = i
    · subst r
      have e := Finset.mem_singleton.mp (fixed_add σ τ {i} fixed i (by simp))
      exact (τ.symm_apply_eq).mp e
    · exact fixed r (by simp [hr])
  · simp

private theorem leave_two (i k : Fin n) (ik : i ≠ k)
    (τ : Equiv.Perm (Fin n)) (X : Sq n K) :
    minorP {i,k}ᶜ τ X = X i (τ i) * X k (τ k) + X i (τ k) * X k (τ i) := by
  let ρ := (Equiv.swap i k).trans τ
  have atI : ρ i = τ k := by simp [ρ]
  have atK : ρ k = τ i := by simp [ρ]
  have other (r : Fin n) (hr : r ≠ i) (hk : r ≠ k) : ρ r = τ r := by
    simp [ρ, Equiv.swap_apply_of_ne_of_ne hr hk]
  have distinct : τ ≠ ρ := by
    intro e
    exact ik (τ.injective ((congrArg (fun σ : Equiv.Perm (Fin n) => σ i) e).trans atI))
  have ok : ∀ r ∈ ({i,k} : Finset (Fin n))ᶜ, ρ r = τ r := by
    intro r hr
    simp at hr
    exact other r hr.1 hr.2
  unfold minorP
  rw [← Finset.sum_subset (Finset.subset_univ ({τ,ρ} : Finset (Equiv.Perm (Fin n))))]
  · rw [Finset.sum_pair distinct, ite_eq_left (by simp), ite_eq_left ok, compl_compl,
      Finset.prod_pair ik, Finset.prod_pair ik, atI, atK]
  · intro σ _ out
    apply ite_eq_right
    intro fixed
    have img (r : Fin n) (hr : r ∈ ({i,k} : Finset (Fin n))) : σ r = τ i ∨ σ r = τ k := by
      have e := fixed_add σ τ {i,k} fixed r hr
      simpa only [Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq] using e
    have h1 := img i (by simp)
    have h2 := img k (by simp)
    have ne : σ i ≠ σ k := fun e => ik (σ.injective e)
    apply out
    rcases h1 with e | e
    · have h := h2.resolve_left (fun f => ne (e.trans f.symm))
      apply Finset.mem_insert.mpr
      left
      ext1 r
      by_cases a : r = i
      · subst r; exact e
      by_cases b : r = k
      · subst r; exact h
      exact fixed r (by simp [a,b])
    · have h := h2.resolve_right (fun f => ne (e.trans f.symm))
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_singleton.mpr
      ext1 r
      by_cases a : r = i
      · subst r; exact e.trans atI.symm
      by_cases b : r = k
      · subst r; exact h.trans atK.symm
      exact (fixed r (by simp [a,b])).trans (other r a b).symm

-- Avoid finitely many vanishing linear forms by varying one scalar at a time.
private theorem avoidZeros [Infinite K] {I : Type} [Fintype I]
    (p : I → (Fin n → K) → K)
    (linear : ∀ i u v (t : K), p i (u + t • v) = p i u + t * p i v)
    (nz : ∀ i, ∃ v, p i v ≠ 0) : ∃ v, ∀ i, p i v ≠ 0 := by
  classical
  have aux (S : Finset I) : ∃ v, ∀ i ∈ S, p i v ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨u, good⟩ := ih
      obtain ⟨v, atI⟩ := nz i
      obtain ⟨t, off⟩ :=
        Infinite.exists_notMem_finset ((insert i S).image fun j => -(p j u) / p j v)
      refine ⟨u + t • v, ?_⟩
      intro j hj
      rw [linear]
      intro e
      by_cases van : p j v = 0
      · have ji : j ≠ i := fun same => atI (same ▸ van)
        have old : j ∈ S := (Finset.mem_insert.mp hj).resolve_left ji
        exact good j old (by simpa [van] using e)
      · apply off
        apply Finset.mem_image.mpr
        exact ⟨j,hj,(div_eq_iff van).mpr (by linear_combination -e)⟩
  obtain ⟨v,hv⟩ := aux Finset.univ
  exact ⟨v,fun i => hv i (Finset.mem_univ _)⟩

private def outer (u v : Fin n → K) : Sq n K := fun i j => u i * v j

-- A generic rank-one matrix has a preimage with every coordinate nonzero.
-- Apply the finite avoidance argument to the two factors in turn.
private theorem densePreimage [Infinite K] (L : Sq n K ≃ₗ[K] Sq n K) :
    ∃ (u v : Fin n → K), ∀ i j, L (outer u v) i j ≠ 0 := by
  classical
  have reaches (a : Fin n × Fin n) : ∃ u v, L (outer u v) a.1 a.2 ≠ 0 := by
    let B := L.symm (cell a.1 a.2)
    let e (i : Fin n) : Fin n → K := fun r => if r = i then 1 else 0
    have rows : (∑ i, outer (e i) (B i)) = B := by
      funext r c
      simp [Finset.sum_apply, outer, e, ite_mul]
    by_contra! silent
    have bad : L B a.1 a.2 = 0 := by
      rw [← rows, map_sum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => silent (e i) (B i)
    simp [B, cell] at bad
  choose x y h using reaches
  let p (a : Fin n × Fin n) (u : Fin n → K) := L (outer u (y a)) a.1 a.2
  have linear (a : Fin n × Fin n) (u v : Fin n → K) (t : K) :
      p a (u + t • v) = p a u + t * p a v := by
    have split : outer (u + t • v) (y a) = outer u (y a) + t • outer v (y a) := by
      funext i j
      simp [outer, add_mul, mul_assoc]
    simp [p, split, map_add, map_smul]
  obtain ⟨u,hu⟩ := avoidZeros p linear (fun a => ⟨x a, h a⟩)
  let q (a : Fin n × Fin n) (v : Fin n → K) := L (outer u v) a.1 a.2
  have linear' (a : Fin n × Fin n) (v w : Fin n → K) (t : K) :
      q a (v + t • w) = q a v + t * q a w := by
    have split : outer u (v + t • w) = outer u v + t • outer u w := by
      funext i j
      simp [outer, mul_add, mul_left_comm]
    simp [q, split, map_add, map_smul]
  obtain ⟨v,hv⟩ := avoidZeros q linear' (fun a => ⟨y a, hu a⟩)
  exact ⟨u,v,fun i j => hv (i,j)⟩

private def detF (A : Fin n → Fin n → K) : K :=
  ∑ τ : Equiv.Perm (Fin n), (-1 : K) ^
    (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ τ e.2 < τ e.1).card *
    ∏ i, A i (τ i)

-- Mathlib indexes the same inversions by the larger input first.
private theorem inversion_sign (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign τ = (-1 : ℤˣ) ^
      (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ τ e.2 < τ e.1).card := by
  have aux : Equiv.Perm.sign τ = Equiv.Perm.signAux τ := by
    induction τ using Equiv.Perm.swap_induction_on with
    | one => rw [Equiv.Perm.sign_one, Equiv.Perm.signAux_one]
    | swap_mul f i j hij ih =>
      rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, Equiv.Perm.sign_swap hij,
        Equiv.Perm.signAux_swap hij, ih]
  rw [aux, Equiv.Perm.signAux, ← Finset.prod_filter, Finset.prod_const]
  apply congrArg (fun k : ℕ => (-1 : ℤˣ) ^ k)
  refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun e _ => ⟨e.2, e.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨lt, le⟩ := Finset.mem_filter.mp hp
    have h := Equiv.Perm.mem_finPairsLT.mp lt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,
      lt_of_le_of_ne le (fun eq => h.ne' (τ.injective eq))⟩
  · intro e he
    obtain ⟨_, lt, rev⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Equiv.Perm.mem_finPairsLT.mpr lt, rev.le⟩
  · intros
    rfl
  · intros
    rfl

private theorem detF_eq (A : Fin n → Fin n → K) :
    detF A = (Matrix.of A).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  unfold detF
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [inversion_sign τ]
  simp

-- Use one nonzero entry of u as a pivot. The same row operations remove
-- every perturbation off the pivot row for all three determinants.
private theorem det_line (A : Fin n → Fin n → K) (u v : Fin n → K) :
    detF (fun i j => A i j + u i * v j) + detF (fun i j => A i j - u i * v j) =
      2 * detF A := by
  classical
  by_cases hu : ∀ i, u i = 0
  · simp [hu, two_mul]
  obtain ⟨k, hk⟩ := not_forall.mp hu
  let c (i : Fin n) : K := if i = k then 0 else -(u i / u k)
  have ck : c k = 0 := by simp [c]
  let E := Matrix.of (fun i j => A i j + c i * A k j)
  let D (w : Fin n → K) := Matrix.of (fun i j => A i j + u i * w j)
  let row (w : Fin n → K) := fun j => A k j + u k * w j
  have reduce (w : Fin n → K) : (D w).det = (E.updateRow k (row w)).det := by
    symm
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c k ck
    intro i j
    by_cases h : i = k
    · subst i
      rw [Matrix.updateRow_self, ck, zero_mul, add_zero]
      rfl
    · rw [Matrix.updateRow_ne h]
      change A i j + c i * A k j = A i j + u i * w j + c i * (A k j + u k * w j)
      have cancel : c i * u k = -u i := by
        unfold c
        rw [ite_eq_right h, neg_mul, div_mul_cancel₀ _ hk]
      rw [mul_add (c i), ← mul_assoc (c i) (u k), cancel]
      ring
  have negD : Matrix.of (fun i j => A i j - u i * v j) = D (-v) := by
    ext i j
    simp [D, sub_eq_add_neg]
  have zeroD : Matrix.of A = D 0 := by
    ext i j
    simp [D]
  have rows : row v + row (-v) = (2 : K) • row 0 := by
    funext j
    simp [row, two_mul]
    ring
  rw [detF_eq, detF_eq, detF_eq, negD, zeroD]
  change (D v).det + (D (-v)).det = 2 * (D 0).det
  rw [reduce v, reduce (-v), reduce 0, ← Matrix.det_updateRow_add, rows,
    Matrix.det_updateRow_smul]

private theorem faithful (L : Sq n K →ₗ[K] Sq n K) (B : Sq n K)
    (repr : ∀ X, detF (L X + B) = per X) : Function.Injective L := by
  have trivialKernel (U : Sq n K) (zero : L U = 0) : U = 0 := by
    have rel (X : Sq n K) :
        per (X+U) + (0 : K)*per (X+U) = (1+0)*per X := by
      simp only [← repr, map_add, zero, add_zero, zero_mul, one_mul]
    funext i j
    let τ := Equiv.swap i j
    have one := transferPins U U 0 rel {i}ᶜ τ 0
    rw [leave_one, leave_one] at one
    simpa [τ] using one
  intro X Y eq
  exact sub_eq_zero.mp (trivialKernel (X-Y) (by rw [map_sub, eq, sub_self]))

private theorem two_images (i k j l : Fin n) (ik : i ≠ k) (jl : j ≠ l) :
    ∃ τ : Equiv.Perm (Fin n), τ i = j ∧ τ k = l := by
  let σ := Equiv.swap i j
  have h : σ i = j := Equiv.swap_apply_left _ _
  have ok : j ≠ σ k := fun e => ik (σ.injective (h.trans e))
  refine ⟨σ.trans (Equiv.swap (σ k) l), ?_, ?_⟩
  · rw [Equiv.trans_apply,h]
    exact Equiv.swap_apply_of_ne_of_ne ok jl
  · exact Equiv.swap_apply_left _ _

-- Every two-row subpermanent must vanish on a direction in which the
-- full permanent is affine. This is impossible for a dense direction.
private theorem pair_zero [CharZero K] (U : Sq n K)
    (rel : ∀ X, per (X + U) + per (X - U) = 2 * per X)
    (i k j l : Fin n) (ik : i ≠ k) (jl : j ≠ l) :
    U i j * U k l + U i l * U k j = 0 := by
  obtain ⟨τ,hj,hl⟩ := two_images i k j l ik jl
  have eq (X : Sq n K) : per (X+U) + 1 * per (X+ -U) = (1+1)*per X := by
    simpa only [one_mul, one_add_one_eq_two, sub_eq_add_neg] using rel X
  have h := transferPins U (-U) 1 eq {i,k}ᶜ τ 0
  simp only [leave_two i k ik, hj, hl, zero_add, one_mul, Pi.zero_apply, Pi.neg_apply,
    neg_mul_neg, add_zero, mul_zero] at h
  have two : (2 : K) ≠ 0 := by norm_num
  apply (mul_eq_zero.mp (show (2 : K) * (U i j * U k l + U i l * U k j) = 0 from
    by rw [two_mul]; exact h)).resolve_left two

private theorem equalSize [CharZero K] (hn : 3 ≤ n)
    (L : Sq n K →ₗ[K] Sq n K) (B : Sq n K)
    (repr : ∀ X, detF (L X + B) = per X) : False := by
  let _ : Infinite K := Infinite.of_injective (fun t : ℕ => (t : K)) Nat.cast_injective
  have inj := faithful L B repr
  let e := LinearEquiv.ofBijective L ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  obtain ⟨u,v,full⟩ := densePreimage e.symm
  let U := e.symm (outer u v)
  have update : L U = outer u v := e.apply_symm_apply _
  have rel (X : Sq n K) : per (X+U) + per (X-U) = 2 * per X := by
    rw [← repr, ← repr, ← repr, map_add, map_sub, update,
      add_right_comm (L X) (outer u v) B, sub_add_eq_add_sub]
    exact det_line (L X + B) u v
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  have p := pair_zero U rel i j i j ij ij
  have q := pair_zero U rel i j i k ij ik
  have r := pair_zero U rel i j j k ij jk
  have obstruction : 2 * U i i * U j j * U j k = 0 := by
    linear_combination U j k * p + U j j * q - U j i * r
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (full i i)) (full j j))
    (full j k)) obstruction

private theorem permanentScalar : ∀ {K : Type} [Field K] [CharZero K] (n : ℕ),
let P := fun X : Fin n → Fin n → K => ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)
∀ t : K, P (fun i j => if i = j then t else 0) = t ^ n := by
  intro K inst ch n P t
  unfold P
  rw [Finset.sum_eq_single (Equiv.refl (Fin n))]
  · simp
  · intro σ _ ne
    have moved : ∃ i, i ≠ σ i := by
      by_contra! fixed
      exact ne (Equiv.ext fun i => (fixed i).symm)
    obtain ⟨i, hi⟩ := moved
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · simp

private theorem restrictToScalars : ∀ {K : Type} [Field K] [CharZero K] (m n : ℕ), m < n →
let D := fun A : Fin m → Fin m → K => ∑ τ : Equiv.Perm (Fin m), (-1 : K) ^ (Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ τ e.2 < τ e.1).card * ∏ i, A i (τ i)
let P := fun X : Fin n → Fin n → K => ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)
∀ (T : (Fin n → Fin n → K) → Fin m → Fin m → K) (B : Fin m → Fin m → K), (∀ a X i j, T (fun r c => a * X r c) i j = a * T X i j) → (∀ X, D (fun i j => T X i j + B i j) = P X) → ∃ A : Fin m → Fin m → K, (∀ t : K, D (fun i j => t * A i j + B i j) = t ^ n) := by
  intro K inst ch m n _ D P T B hom repr
  let I : Fin n → Fin n → K := fun i j => if i = j then 1 else 0
  refine ⟨T I, fun t => ?_⟩
  have shape : (fun r c => t * I r c) = (fun r c => if r = c then t else 0) := by
    funext r c
    simp [I, mul_ite]
  calc
    _ = D (fun i j => T (fun r c => t * I r c) i j + B i j) := by
      simp only [hom t I]
    _ = P (fun r c => t * I r c) := repr _
    _ = t^n := by
      rw [shape]
      exact permanentScalar n t

open Polynomial in
private theorem degreeObstruction : ∀ {K : Type} [Field K] [CharZero K] (m n : ℕ), m < n →
let D := fun A : Fin m → Fin m → K => ∑ τ : Equiv.Perm (Fin m), (-1 : K) ^ (Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ τ e.2 < τ e.1).card * ∏ i, A i (τ i)
∀ (A B : Fin m → Fin m → K), (∀ t : K, D (fun i j => t * A i j + B i j) = t ^ n) → False := by
  intro K inst ch m n mn D A B all
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  let sign (τ : Equiv.Perm (Fin m)) := (-1 : K) ^
    (Finset.univ.filter fun e : Fin m × Fin m =>
      e.1 < e.2 ∧ τ e.2 < τ e.1).card
  let entry (i j : Fin m) : K[X] := X * C (A i j) + C (B i j)
  let p : K[X] := ∑ τ : Equiv.Perm (Fin m), C (sign τ) * ∏ i, entry i (τ i)
  have eq : p = X^n := by
    apply Polynomial.funext
    intro t
    simp only [p, entry, eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C,
      eval_pow]
    exact all t
  have cap : p.natDegree ≤ m := by
    unfold p
    apply natDegree_sum_le_of_forall_le
    intro τ _
    apply le_trans (natDegree_C_mul_le _ _)
    apply le_trans (natDegree_prod_le _ _)
    calc
      _ ≤ ∑ _i : Fin m, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold entry
        apply le_trans (natDegree_add_le _ _)
        apply max_le
        · exact le_trans (natDegree_mul_le) (by simp)
        · simp
      _ = m := by simp
  rw [eq, natDegree_X_pow] at cap
  exact Nat.not_le_of_lt mn cap

end AffineProof

open AffineProof in

theorem OG.Sa89b820ab592ceaf8600b5cc4ccf7453 : ∀ {K : Type} [Field K] [CharZero K] (n m : ℕ),
3 ≤ n → m ≤ n →
let D := fun A : Fin m → Fin m → K => ∑ τ : Equiv.Perm (Fin m), (-1 : K) ^ (Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ τ e.2 < τ e.1).card * ∏ i, A i (τ i)
let P := fun X : Fin n → Fin n → K => ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)
¬ ∃ (T : (Fin n → Fin n → K) → (Fin m → Fin m → K)) (B : Fin m → Fin m → K), (∀ X Y i j, T (fun r c => X r c + Y r c) i j = T X i j + T Y i j) ∧ (∀ a X i j, T (fun r c => a * X r c) i j = a * T X i j) ∧ ∀ X, D (fun i j => T X i j + B i j) = P X := by
  intro K inst ch n m hn le D P ex
  obtain ⟨T, B, add, hom, repr⟩ := ex
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst m
    let L : Sq n K →ₗ[K] Sq n K :=
      { toFun := T
        map_add' := fun X Y => funext (fun i => funext (fun j => add X Y i j))
        map_smul' := fun a X => funext (fun i => funext (fun j => hom a X i j)) }
    exact equalSize hn L B (fun X => repr X)
  · obtain ⟨A, pencil⟩ := restrictToScalars m n lt T B hom repr
    exact degreeObstruction m n lt A B pencil
