import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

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

