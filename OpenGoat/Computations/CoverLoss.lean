import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
For any finite family of sets, the mass paid for repeated hits cannot
help cover a point missed by every set. This records the exact accounting
identity as well as a lower bound with a separate charge for repeat visits.
-/

namespace CoverLoss
open Finset
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ}

def hits (Q : Fin n → Finset P) (p : P) :=
  (univ.filter fun i => p ∈ Q i).card

def missed (w : P → ℕ) (Q : Fin n → Finset P) :=
  ∑ p, if hits Q p = 0 then w p else 0

def repeats (w : P → ℕ) (Q : Fin n → Finset P) :=
  ∑ p, (hits Q p - 1) * w p

private theorem payment (w : P → ℕ) (Q : Fin n → Finset P) :
    ∑ i, ∑ p ∈ Q i, w p = ∑ p, hits Q p * w p := by
  have eq (i : Fin n) : ∑ p ∈ Q i, w p = ∑ p, if p ∈ Q i then w p else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem balance (w : P → ℕ) (Q : Fin n → Finset P) :
    (∑ i, ∑ p ∈ Q i, w p) + missed w Q = (∑ p, w p) + repeats w Q := by
  rw [payment,missed,repeats,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  cases hits Q p with
  | zero => simp
  | succ k => simp [Nat.succ_mul, add_comm]

/-- Every repeated positive unit forces an additional unit of missed mass. -/
theorem deficit (w : P → ℕ) (Q : Fin n → Finset P) (b : ℕ)
    (per : ∀ i, ∑ p ∈ Q i, w p ≤ b) :
    (∑ p, w p) + repeats w Q ≤ n * b + missed w Q := by
  rw [← balance]
  have h : (∑ i, ∑ p ∈ Q i, w p) ≤ ∑ _i : Fin n, b :=
    sum_le_sum (fun i _ => per i)
  exact Nat.add_le_add_right (by simpa using h) _

/-- In particular, with 1,271 units and at most ten boxes of price 127,
    one unit plus the full weighted overlap is necessarily left uncovered. -/
theorem residual (w : Fin 25 → Fin 30 → ℕ)
    (Q : Fin n → Finset (Fin 25) × Finset (Fin 30)) (ten : n ≤ 10)
    (total : (∑ i, ∑ j, w i j) = 1271)
    (per : ∀ k, ∑ i ∈ (Q k).1, ∑ j ∈ (Q k).2, w i j ≤ 127) :
    let q := fun i => (Q i).1 ×ˢ (Q i).2
    let W := fun p : Fin 25 × Fin 30 => w p.1 p.2
    repeats W q + 1 + (10 - n) * 127 ≤ missed W q ∧
      ∃ p, 0 < W p ∧ ∀ k, p ∉ q k := by
  intro q W
  have h : (∑ p, W p) = 1271 := by rw [Fintype.sum_prod_type]; exact total
  have hb (i : Fin n) : ∑ p ∈ q i, W p ≤ 127 := by
    rw [show q i = (Q i).1 ×ˢ (Q i).2 from rfl, sum_product]
    exact per i
  have bound := deficit W q 127 hb
  rw [h] at bound
  constructor
  · omega
  · by_contra fail
    have empty : missed W q = 0 := by
      apply sum_eq_zero
      intro p _
      by_cases hz : hits q p = 0
      · rw [ite_eq_left hz]
        by_contra nw
        apply fail
        refine ⟨p, Nat.pos_of_ne_zero nw, ?_⟩
        intro k hk
        have pos : 0 < hits q p :=
          card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _,hk⟩⟩
        omega
      · rw [ite_eq_right hz]
    omega

end CoverLoss
