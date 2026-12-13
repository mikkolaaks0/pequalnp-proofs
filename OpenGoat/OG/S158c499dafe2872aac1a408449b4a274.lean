import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem OG.S158c499dafe2872aac1a408449b4a274 : ∀ (d : ℕ) (A : Fin (d^2) → Fin (d^2) → ℕ) (X : Finset (Fin (d^2))), (∀ i j, A i j ≤ 1) → (∀ i, (∑ j, A i j) = d) → (∀ i h, i ≠ h → (∑ j, A i j * A h j) ≤ 1) → ∀ Y : Finset (Fin (d^2)), (d*X.card*Y.card-d^2*(∑ j ∈ Y, ∑ i ∈ X, A i j))^2 ≤ 4*(d*X.card*Y.card)*(d^2)^2 := by
  intro d A X binary regular overlap Y
  let c (j : Fin (d^2)) := ∑ i ∈ X, A i j
  have mass : (∑ j, c j) = X.card * d := by
    unfold c
    rw [Finset.sum_comm]
    simp [regular]
  -- Expand the column second moment as a sum over ordered row pairs.
  have pairs (i h : Fin (d^2)) : (∑ j, A i j * A h j) ≤
      (if h = i then d else 0) + 1 := by
    by_cases same : h = i
    · subst h
      rw [ite_eq_left rfl]
      have le : (∑ j, A i j * A i j) ≤ ∑ j, A i j :=
        Finset.sum_le_sum fun j _ => by
          simpa using Nat.mul_le_mul_left (A i j) (binary i j)
      rw [regular] at le
      omega
    · simpa [same] using overlap i h (Ne.symm same)
  have seconds : (∑ j, c j ^ 2) ≤ X.card * (d + X.card) := by
    calc
      _ = ∑ i ∈ X, ∑ h ∈ X, ∑ j, A i j * A h j := by
        unfold c
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
      _ ≤ ∑ _i ∈ X, (d + X.card) := by
        refine Finset.sum_le_sum fun i hi => ?_
        calc
          _ ≤ ∑ h ∈ X, ((if h = i then d else 0) + 1) :=
            Finset.sum_le_sum fun h _ => pairs i h
          _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]
      _ = _ := by simp
  let u (j : Fin (d^2)) : ℤ := X.card - (d : ℤ) * c j
  have energy : (∑ j, u j ^ 2) ≤ (d : ℤ)^3 * X.card := by
    have massZ : (∑ j, (c j : ℤ)) = (X.card : ℤ) * d := by exact_mod_cast mass
    have secZ : (∑ j, (c j : ℤ)^2) ≤ (X.card : ℤ) * (d + (X.card : ℤ)) := by
      exact_mod_cast seconds
    calc
      _ = ∑ j, ((X.card : ℤ)^2 - (2*(X.card : ℤ)*d) * c j + (d : ℤ)^2*(c j : ℤ)^2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold u
        ring
      _ = (d : ℤ)^2 * X.card^2 - (2*(X.card : ℤ)*d)*(X.card*d) +
          (d : ℤ)^2*(∑ j, (c j : ℤ)^2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, massZ]
        simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left secZ (sq_nonneg (d : ℤ))
        linarith only [h]
  have cs : (∑ j ∈ Y, u j)^2 ≤ (Y.card : ℤ)*((d : ℤ)^3*X.card) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Y (fun _ => (1 : ℤ)) u
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (u j)).trans energy)
      (by positivity))
  change (d*X.card*Y.card-d^2*(∑ j ∈ Y, c j))^2 ≤ _
  by_cases le : d^2 * (∑ j ∈ Y, c j) ≤ d*X.card*Y.card
  · apply Int.ofNat_le.mp
    rw [Nat.cast_pow, Nat.cast_sub le]
    push_cast
    have diff : (d : ℤ)*X.card*Y.card - (d : ℤ)^2*(∑ j ∈ Y, (c j : ℤ)) =
        d*(∑ j ∈ Y, u j) := by
      unfold u
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [diff, mul_pow]
    have estimate := mul_le_mul_of_nonneg_left cs (sq_nonneg (d : ℤ))
    have nn : 0 ≤ (d : ℤ)^5 * X.card * Y.card := by positivity
    linarith only [estimate, nn]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le)]
    simp
