import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/- The geometric input is the projective bound x(c+1) <= 60.
   See ProjectiveBound.md and the independent census in Price49Q.py. -/
namespace QuotaPricing
open Finset

/-- Deleting any one row from a rectangle leaves area at most 45. -/
theorem after_one_row (x c : ℕ) (h : x * (c+1) ≤ 60) :
    (x-1) * c ≤ 45 := by
  cases x with
  | zero => simp
  | succ u =>
    change u * c ≤ 45
    change (u+1) * (c+1) ≤ 60 at h
    by_contra ht
    have low : 46 ≤ u * c := by omega
    have small : u + c ≤ 13 := by nlinarith
    have hsq : 4 * (u*c) ≤ (u+c)^2 := by
      nlinarith [sq_nonneg ((u : ℤ) - (c : ℤ))]
    have hhi := Nat.mul_le_mul small small
    rw [sq] at hsq
    omega

/-- R is the row closure of t and C is its set of common clear
    columns. A gain of 46 or more forces t to be the entire closure
    and forces it to omit the distinguished row i. -/
theorem closed_of_large_gain {I J : Type} [DecidableEq I] [DecidableEq J]
    (i : I) (t R : Finset I) (C : Finset J) (d : Finset (I × J))
    (hsub : t ⊆ R) (hgeom : R.card * (C.card+1) ≤ 60)
    (hgain : 46 ≤ (d ∩ (t.erase i ×ˢ C)).card) :
    t = R ∧ i ∉ t := by
  have ha := le_trans hgain (card_le_card inter_subset_right)
  rw [card_product] at ha
  have hb : R.card ≤ (t.erase i).card := by
    by_contra h
    have hsmall : (t.erase i).card ≤ R.card - 1 := by omega
    have hc := le_trans ha (Nat.mul_le_mul_right C.card hsmall)
    have hd := after_one_row R.card C.card hgeom
    omega
  have he : t.erase i = R := eq_of_subset_of_card_le
    (Subset.trans (erase_subset i t) hsub) hb
  have hRT : R ⊆ t := he ▸ erase_subset i t
  exact ⟨Subset.antisymm hsub hRT, fun hi => notMem_erase i t (he.symm ▸ hsub hi)⟩

end QuotaPricing
