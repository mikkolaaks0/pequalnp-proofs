import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Combinatorics.Hall.Finite

namespace SingleMatching

private def diff (x : Bool → Fin 2) : ℚ := (x false).val - ((x true).val : ℚ)
private def sign (b : Bool) : ℚ := if b then -1 else 1

private theorem orient (x : Bool → Fin 2) (b : Bool) (h : diff x ≠ 0) :
    diff x = sign b * (2 * ((x b).val : ℚ) - 1) := by
  unfold diff at *
  cases b <;> generalize x false = u at * <;> generalize x true = v at * <;>
    fin_cases u <;> fin_cases v <;> norm_num [sign] at *

private theorem local_sign (x y : Bool → Fin 2) (s t : Bool) (e : x s = y t)
    (h : diff x * diff y ≠ 0) : diff x * diff y = sign s * sign t := by
  have hx : diff x ≠ 0 := left_ne_zero_of_mul h
  have hy : diff y ≠ 0 := right_ne_zero_of_mul h
  rw [orient x s hx, orient y t hy, e]
  have square (v : Fin 2) : (2 * (v.val : ℚ) - 1)^2 = 1 := by
    fin_cases v <;> norm_num
  rw [mul_mul_mul_comm, ← pow_two, square, mul_one]

variable {I V : Type}

-- The endpoints of the first matching inject into the endpoints of its
-- neighbours in the second. Hall gives a bijection of incident edges.
private theorem pairEdges [Fintype I] (L R : (I × Bool) ≃ V) :
    ∃ (f : Equiv.Perm I) (s t : I → Bool), ∀ i, L (i,s i) = R (f i,t i) := by
  classical
  let g := L.trans R.symm
  let N (i : I) := Finset.univ.image fun b : Bool => (g (i,b)).1
  have hall (S : Finset I) : S.card ≤ (S.biUnion N).card := by
    have le : (S ×ˢ (Finset.univ : Finset Bool)).card ≤
        (S.biUnion N ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn g
      · rintro ⟨i,b⟩ h
        have hi := (Finset.mem_product.mp h).1
        exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
          ⟨i,hi,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩, Finset.mem_univ _⟩
      · exact g.injective.injOn
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at le
    omega
  obtain ⟨f, inj, inc⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hit (i : I) : ∃ b, (g (i,b)).1 = f i := by
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp (inc i)
    exact ⟨b,h⟩
  choose s hs using hit
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), s,
    fun i => (g (i,s i)).2, ?_⟩
  intro i
  change L (i,s i) = R (f i, (g (i,s i)).2)
  rw [← hs i]
  exact (R.apply_symm_apply _).symm

-- Colour one shared endpoint in each paired edge zero and its complement one.
private theorem witness (L R : (I × Bool) ≃ V) (f : Equiv.Perm I)
    (s t : I → Bool) (link : ∀ i, L (i,s i) = R (f i,t i)) :
    ∃ a : V → Fin 2, ∀ i, diff (fun b => a (L (i,b))) * diff (fun b => a (R (f i,b))) ≠ 0 := by
  let a (v : V) : Fin 2 := if (L.symm v).2 = s (L.symm v).1 then 0 else 1
  have left (i : I) (b : Bool) : a (L (i,b)) = if b = s i then 0 else 1 := by
    simp [a]
  have right (i : I) (b : Bool) : a (R (f i,b)) = if b = t i then 0 else 1 := by
    by_cases h : b = t i
    · subst b
      rw [← link, left]
      simp
    · have off : (L.symm (R (f i,b))).2 ≠ s (L.symm (R (f i,b))).1 := by
        intro same
        let j := (L.symm (R (f i,b))).1
        have eq : L (j,s j) = R (f i,b) := by
          dsimp [j]
          rw [← same]
          exact L.apply_symm_apply _
        rw [link] at eq
        obtain ⟨hi,hb⟩ := Prod.mk.inj (R.injective eq)
        exact h (hb.symm.trans (congrArg t (f.injective hi)))
      simp [a, off, h]
  refine ⟨a, fun i => ?_⟩
  unfold diff
  simp only [left, right]
  cases s i <;> cases t i <;> norm_num

-- Every nonzero summand has the same sign, regardless of the colouring.
private theorem nonvanishing [Fintype I] [Fintype V] [DecidableEq V] (L R : (I × Bool) ≃ V) :
    (∑ a : V → Fin 2, (∏ i : I, diff (fun b => a (L (i,b)))) *
      ∏ j : I, diff (fun b => a (R (j,b)))) ≠ 0 := by
  classical
  obtain ⟨f,s,t,link⟩ := pairEdges L R
  let term (a : V → Fin 2) (i : I) :=
    diff (fun b => a (L (i,b))) * diff (fun b => a (R (f i,b)))
  let weight (a : V → Fin 2) := ∏ i, term a i
  have regroup (a : V → Fin 2) :
      (∏ i : I, diff (fun b => a (L (i,b)))) * (∏ j : I, diff (fun b => a (R (j,b)))) =
        weight a := by
    unfold weight term
    rw [Finset.prod_mul_distrib]
    exact congrArg (fun z => (∏ i : I, diff (fun b => a (L (i,b)))) * z)
      (Equiv.prod_comp f (fun j => diff (fun b => a (R (j,b))))).symm
  have signed (a : V → Fin 2) (ha : weight a ≠ 0) :
      weight a = ∏ i, sign (s i) * sign (t i) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact local_sign _ _ (s i) (t i) (congrArg a (link i)) (Finset.prod_ne_zero_iff.mp ha i hi)
  obtain ⟨a₀, supports⟩ := witness L R f s t link
  have nz : weight a₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => supports i
  let S := Finset.univ.filter (fun a => weight a ≠ 0)
  have size : 0 < S.card := Finset.card_pos.mpr
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  have exactSum : (∑ a, weight a) = (S.card : ℚ) * weight a₀ := by
    calc
      _ = ∑ a ∈ S, weight a := (Finset.sum_filter_of_ne (fun _ _ h => h)).symm
      _ = ∑ _a ∈ S, weight a₀ := by
        exact Finset.sum_congr rfl fun a ha =>
          (signed a (Finset.mem_filter.mp ha).2).trans (signed a₀ nz).symm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [regroup]
  rw [exactSum]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr size.ne') nz

end SingleMatching

open SingleMatching in

theorem OG.S76b95849b2b922e36b8b3ad2ae65585d : ∀ m : ℕ, let w := fun (x : Fin m → Bool) (p : Equiv.Perm (Fin m × Bool × Bool)) => ∑ a : Fin m × Bool × Bool → Fin 2, (∏ i : Fin m, ∏ b : Bool, if x i then ((a (i,false,b)).val : ℚ) - (a (i,true,b)).val else ((a (i,b,false)).val : ℚ) - (a (i,b,true)).val) * ∏ i : Fin m, ∏ b : Bool, (((a (p (i,b,false))).val : ℚ) - (a (p (i,b,true))).val); 0 < m → ∀ (p : Equiv.Perm (Fin m × Bool × Bool)) (c : ℚ), ¬ (∀ x : Fin m → Bool, c * w x p = (if x = (fun _ => false) then 1 else 0)) := by
  intro m w hm p c iso
  have nonzero : c ≠ 0 := by
    intro h
    have base := iso (fun _ => false)
    simp [h] at base
  let L : ((Fin m × Bool) × Bool) ≃ (Fin m × Bool × Bool) :=
    ⟨fun z => (z.1.1,z.2,z.1.2), fun z => ((z.1,z.2.2),z.2.1),
      fun _ => rfl, fun _ => rfl⟩
  let R := (Equiv.prodAssoc (Fin m) Bool Bool).trans p
  have pos : w (fun _ => true) p ≠ 0 := by
    have h := nonvanishing L R
    simp only [Fintype.prod_prod_type] at h
    exact h
  have different : (fun _ : Fin m => true) ≠ (fun _ => false) := by
    intro h
    have e : true = false := congrFun h ⟨0,hm⟩
    contradiction
  have atOnes := iso (fun _ => true)
  rw [ite_eq_right different] at atOnes
  exact mul_ne_zero nonzero pos atOnes
