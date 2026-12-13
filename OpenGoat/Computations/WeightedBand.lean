import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Weighted rectangle accounting over natural numbers.
   X and Y are the two sums of vertex weights squared. Z is the
   sum of edge products in the rectangle. Leaves are matchings.
   A row split adds X and Z, and retains Y. A column split is dual. -/
namespace WeightedBand
open Finset

inductive Tree : ℕ → ℕ → ℕ → ℕ → Prop where
  | leaf {x y z : ℕ} (matching : z^2 ≤ x*y) : Tree 1 x y z
  | rows {p q x u y z t : ℕ} :
      Tree p x y z → Tree q u y t → Tree (p+q) (x+u) y (z+t)
  | cols {p q x y v z t : ℕ} :
      Tree p x y z → Tree q x v t → Tree (p+q) x (y+v) (z+t)

lemma join_bound {p q x u y z t : ℕ}
    (h : z^2 ≤ p*(x*y)) (g : t^2 ≤ q*(u*y)) :
    (z+t)^2 ≤ (p+q)*((x+u)*y) := by
  have cross : 2*z*t ≤ p*(u*y)+q*(x*y) := by
    have mul := Nat.mul_le_mul h g
    have am (r s : ℕ) : 4*(r*s) ≤ (r+s)^2 := by
      rcases le_total r s with l|l
      · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
        ring_nf
        omega
      · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
        ring_nf
        omega
    have aux : (2*z*t)^2 ≤ (p*(u*y)+q*(x*y))^2 := by
      calc
        _ = 4*(z^2*t^2) := by ring
        _ ≤ 4*((p*(x*y))*(q*(u*y))) := Nat.mul_le_mul_left 4 mul
        _ = 4*((p*(u*y))*(q*(x*y))) := by ring
        _ ≤ _ := am _ _
    exact le_of_not_gt fun bad => (not_lt_of_ge aux) (Nat.pow_lt_pow_left bad (by decide))
  calc
    _ = z^2 + t^2 + 2*z*t := by ring
    _ ≤ p*(x*y) + q*(u*y) + (p*(u*y) + q*(x*y)) := Nat.add_le_add (Nat.add_le_add h g) cross
    _ = _ := by ring

theorem tree_bound {p x y z : ℕ} (h : Tree p x y z) : z^2 ≤ p*(x*y) := by
  induction h with
  | leaf h => simpa using h
  | rows _ _ h g => exact join_bound h g
  | @cols p q x y v z t _ _ h g =>
    rw [mul_comm x y] at h
    rw [mul_comm x v] at g
    rw [mul_comm x (y+v)]
    exact join_bound h g

-- Each leaf may be given by a list of products whose two endpoint
-- budgets are bounded by the row and column energies.
lemma matching {ι : Type} (s : Finset ι) (u v : ι → ℕ) {x y : ℕ}
    (hu : ∑ i ∈ s, u i ^ 2 ≤ x) (hv : ∑ i ∈ s, v i ^ 2 ≤ y) :
    Tree 1 x y (∑ i ∈ s, u i * v i) := by
  exact .leaf ((Finset.sum_mul_sq_le_sq_mul_sq s u v).trans (Nat.mul_le_mul hu hv))

section
variable {L R : Type} [Fintype L] [Fintype R]

-- A zero-one incidence matrix suffices, and the proof works for
-- arbitrary nonnegative integer multiplicities.
def right (M : L → R → ℕ) (u : L → ℕ) (j : R) := ∑ i, M i j * u i
def left (M : L → R → ℕ) (v : R → ℕ) (i : L) := ∑ j, M i j * v j
def norm {I : Type} [Fintype I] (u : I → ℕ) := ∑ i, u i ^ 2
def mass (M : L → R → ℕ) (u : L → ℕ) (v : R → ℕ) := ∑ i, u i * left M v i

lemma transpose (M : L → R → ℕ) (u : L → ℕ) :
    mass M u (right M u) = norm (right M u) := by
  unfold mass left
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_two]
  conv_rhs => lhs; unfold right
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lower [Nonempty L] (M : L → R → ℕ) (u : L → ℕ) (b p : ℕ)
    (hu : ∀ i, 0 < u i) (h : ∀ i, b * u i < left M (right M u) i)
    (tr : Tree p (norm u) (norm (right M u)) (mass M u (right M u))) : b < p := by
  have large : b * norm u < mass M u (right M u) := by
    unfold norm mass
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro i _
    rw [show b * u i ^ 2 = u i * (b * u i) by ring]
    exact Nat.mul_lt_mul_of_pos_left (h i) (hu i)
  have bd := tree_bound tr
  rw [transpose] at large bd
  have pos := lt_of_le_of_lt (Nat.zero_le _) large
  rw [pow_two, ← mul_assoc] at bd
  have le : norm (right M u) ≤ p * norm u := Nat.le_of_mul_le_mul_right bd pos
  exact lt_of_not_ge fun bad => (not_lt_of_ge ((le.trans (Nat.mul_le_mul_right _ bad)))) large

end
end WeightedBand
