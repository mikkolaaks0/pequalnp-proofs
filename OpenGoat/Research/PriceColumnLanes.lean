import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Soundness of the batched load comparison in the integer verifiers.
   Lane 0 is the least significant 32-bit word. -/
namespace PriceLanes
open Finset

def packed : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 4294967296 * packed n (fun i => f (i+1))

def pad (n : ℕ) := packed n (fun _ => 2146483647)
def top (n : ℕ) := packed n (fun _ => 2147483648)

theorem shift (x t k : ℕ) (small : x < 4294967296) :
    (x + 4294967296*t).testBit (32+k) = t.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    pow_add, ← Nat.div_div_eq_div_mul]
  have h : (x + 4294967296*t) / 2^32 = t := by
    change (x + 4294967296*t) / 4294967296 = t
    omega
  rw [h]

theorem high (x t : ℕ) (h : x < 2147483648)
    (test : (x + 2146483647 + 4294967296*t).testBit 31 = false) :
    x ≤ 1000000 := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at test
  change decide ((x + 2146483647 + 4294967296*t) / 2147483648 % 2 = 1) = false at test
  have ne := of_decide_eq_false test
  omega

theorem upper (t : ℕ) : (2147483648 + 4294967296*t).testBit 31 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_true
  change (2147483648 + 4294967296*t) / 2147483648 % 2 = 1
  omega

theorem sound (n : ℕ) (f : ℕ → ℕ) (bounded : ∀ i < n, f i < 2147483648)
    (test : ∀ k, (top n).testBit k = true →
      (packed n f + pad n).testBit k = false) : ∀ i < n, f i ≤ 1000000 := by
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    let g : ℕ → ℕ := fun i => f (i+1)
    have ht : top (n+1) = 2147483648 + 4294967296 * top n := rfl
    have hp : packed (n+1) f + pad (n+1) =
        f 0 + 2146483647 + 4294967296 * (packed n g + pad n) := by
      change f 0 + 4294967296 * packed n g + (2146483647 + 4294967296 * pad n) = _
      omega
    rw [ht, hp] at test
    have b := bounded 0 (by omega)
    have next : ∀ k, (top n).testBit k = true →
        (packed n g + pad n).testBit k = false := by
      intro k ak
      have q := test (32+k)
      rw [shift _ _ _ (by decide), shift _ _ _ (by omega)] at q
      exact q ak
    rintro (_|i) hi
    · exact high _ _ b (test 31 (upper _))
    · exact ih g (fun j hj => bounded (j+1) (by omega)) next i (by omega)

variable {I : Type}

theorem packed_sum (S : Finset I) (n : ℕ) (p : I → ℕ → ℕ) :
    (∑ j ∈ S, packed n (p j)) = packed n (fun i => ∑ j ∈ S, p j i) := by
  induction n generalizing p with
  | zero => simp [packed]
  | succ n ih =>
    simp only [packed, sum_add_distrib, ← mul_sum]
    rw [ih (fun j i => p j (i+1))]

/-- Every load in a batch meets the cap when the high-bit test succeeds.
    The price bound times the number of terms is checked before packing. -/
theorem loads (S : Finset I) (n bound : ℕ) (p : I → ℕ → ℕ)
    (small : ∀ j ∈ S, ∀ i < n, p j i ≤ bound)
    (fits : S.card * bound < 2147483648)
    (passed : (((∑ j ∈ S, packed n (p j)) + pad n) &&& top n) = 0) :
    ∀ i < n, (∑ j ∈ S, p j i) ≤ 1000000 := by
  rw [packed_sum] at passed
  apply sound n (fun i => ∑ j ∈ S, p j i)
  · intro i hi
    calc
      _ ≤ ∑ _j ∈ S, bound := sum_le_sum (fun j hj => small j hj i hi)
      _ = S.card * bound := by simp
      _ < 2147483648 := fits
  · intro k hk
    have e := congrArg (fun x : ℕ => x.testBit k) passed
    simp [Nat.testBit_and, hk] at e
    exact e

/-- Actual mask expressions used by the verifier. -/
def ones (n : ℕ) : ℕ := ((1 <<< (32*n)) - 1) / ((1 <<< 32) - 1)

theorem ones_eq (n : ℕ) : ones n = packed n (fun _ => 1) := by
  have formula : 4294967296^n = 1 + 4294967295 * packed n (fun _ => 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih, packed]
      omega
  unfold ones
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul]
  change (4294967296^n - 1) / 4294967295 = _
  omega

theorem repeated (n a : ℕ) : packed n (fun _ => a) = ones n * a := by
  rw [ones_eq]
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    rw [packed, packed, ih, Nat.add_mul, one_mul, Nat.mul_assoc]

theorem masks (n : ℕ) :
    pad n = ones n * (2^31 - 1 - 1000000) ∧ top n = ones n <<< 31 := by
  constructor
  · exact repeated n 2146483647
  · rw [Nat.shiftLeft_eq]
    exact repeated n 2147483648

end PriceLanes
