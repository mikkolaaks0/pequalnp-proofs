import PEqualNP.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_clb_252_aux

theorem logScale (u : ℕ) (hu : 8 ≤ u) : 9 * u + 1 < 2 ^ (u - 1) := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
      rw [show (u + 1) - 1 = (u - 1) + 1 by omega, pow_succ]
      omega

theorem smallTerm (m : ℕ) (hm : 4 ≤ m) : 3 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [pow_succ]
      omega

theorem main : ∀ c : ℕ, ∃ v0 : ℕ, ∀ v : ℕ, v0 ≤ v →
    let m := Nat.log 2 v
    let k := m ^ 2 + 1
    let T := m - 9 * (Nat.log 2 m + 1)
    let w := v / 2 ^ T
    5 ≤ k ∧ T ≤ m ∧ 0 < T ∧
      v ^ c + 3 * T < (w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2)) ^ Nat.sqrt (k - 1) := by
  intro c
  refine ⟨2 ^ (2 ^ (c + 12)), ?_⟩
  intro v hv
  let m := Nat.log 2 v
  let u := Nat.log 2 m + 1
  let k := m ^ 2 + 1
  let T := m - 9 * u
  let w := v / 2 ^ T
  change 5 ≤ k ∧ T ≤ m ∧ 0 < T ∧
    v ^ c + 3 * T < (w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2)) ^ Nat.sqrt (k - 1)
  have hm0 : 2 ^ (c + 12) ≤ m := Nat.le_log_of_pow_le (by decide) hv
  have hu0 : c + 12 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm0
  have hu : c + 13 ≤ u := by dsimp [u]; omega
  have hm : c + 12 ≤ m := hu0.trans (Nat.log_le_self 2 m)
  have lowerM : 2 ^ (u - 1) ≤ m := by
    simpa [u] using Nat.pow_log_le_self 2 (x := m) (by omega)
  have upperM : m < 2 ^ u := Nat.lt_pow_succ_log_self (by decide) m
  have growth : 9 * u + 1 < 2 ^ (u - 1) := logScale u (by omega)
  have capSum : 9 * u + T = m := by dsimp [T]; omega
  have capLe : T ≤ m := Nat.sub_le _ _
  have capPos : 0 < T := by dsimp [T]; omega
  have hvPos : v ≠ 0 := by
    have hp : 0 < (2 : ℕ) ^ ((2 : ℕ) ^ (c + 12)) := by positivity
    omega
  have lowerV : 2 ^ m ≤ v := Nat.pow_log_le_self 2 hvPos
  have upperV : v < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) v
  have hp : 0 < (2 : ℕ) ^ T := by positivity
  have lowerW : 2 ^ (9 * u) ≤ w := by
    apply (Nat.le_div_iff_mul_le hp).2
    rwa [← pow_add, capSum]
  have upperW : w < 2 ^ (9 * u + 1) := by
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [← pow_add, show (9 * u + 1) + T = m + 1 by omega]
    exact upperV
  have logW : Nat.log 2 w = 9 * u := Nat.log_eq_of_pow_le_of_lt_pow lowerW upperW
  have logBound : 9 * u + 1 ≤ 2 ^ u :=
    (Nat.le_of_lt growth).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have kBound : k ≤ 2 * (2 ^ u) ^ 2 := by
    have hsq := Nat.pow_le_pow_left (Nat.le_of_lt upperM) 2
    have hp2 : 1 ≤ ((2 : ℕ) ^ u) ^ 2 := Nat.succ_le_of_lt (by positivity)
    dsimp [k]
    omega
  let d := 16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2
  have dPos : 0 < d := by dsimp [d, k]; positivity
  have dBound : d ≤ 2 ^ (8 * u + 7) := by
    dsimp [d]
    rw [logW]
    calc
      _ ≤ 16 * (2 * (2 ^ u) ^ 2) ^ 3 * (2 ^ u) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left kBound 3))
          (Nat.pow_le_pow_left logBound 2)
      _ = 128 * ((2 : ℕ) ^ u) ^ 8 := by ring
      _ = 2 ^ (8 * u + 7) := by
        change 2 ^ 7 * ((2 : ℕ) ^ u) ^ 8 = 2 ^ (8 * u + 7)
        rw [← pow_mul (2 : ℕ) u 8, ← pow_add, show 7 + u * 8 = 8 * u + 7 by omega]
  have qBound : 2 ^ (c + 3) ≤ w / d := by
    apply (Nat.le_div_iff_mul_le dPos).2
    calc
      2 ^ (c + 3) * d ≤ 2 ^ (c + 3) * 2 ^ (8 * u + 7) := Nat.mul_le_mul_left _ dBound
      _ = 2 ^ ((c + 3) + (8 * u + 7)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (9 * u) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ w := lowerW
  have sqrtK : Nat.sqrt (k - 1) = m := by simpa [k] using Nat.sqrt_eq' m
  have kLe : 5 ≤ k := by
    change (2 : ℕ) ^ 2 + 1 ≤ m ^ 2 + 1
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 1
  let a := (2 : ℕ) ^ (m + 1)
  have aPos : 0 < a := by dsimp [a]; positivity
  have acPos : 1 ≤ a ^ c := Nat.succ_le_of_lt (by positivity)
  have powM : 1 ≤ (2 : ℕ) ^ m := Nat.succ_le_of_lt (by positivity)
  have sumBound : v ^ c + 3 * T ≤ 2 ^ ((m + 1) * (c + 1)) := by
    calc
      v ^ c + 3 * T ≤ a ^ c + 2 ^ m :=
        Nat.add_le_add (Nat.pow_le_pow_left (Nat.le_of_lt upperV) c)
          ((Nat.mul_le_mul_left 3 capLe).trans (smallTerm m (by omega)))
      _ ≤ a ^ c * 2 ^ m + a ^ c * 2 ^ m := by
        exact Nat.add_le_add
          (by simpa using Nat.mul_le_mul_left (a ^ c) powM)
          (by simpa using Nat.mul_le_mul_right (2 ^ m) acPos)
      _ = a ^ (c + 1) := by rw [pow_succ]; dsimp [a]; rw [pow_succ (2 : ℕ) m]; ring
      _ = 2 ^ ((m + 1) * (c + 1)) := (pow_mul _ _ _).symm
  have expBound : (m + 1) * (c + 1) < (c + 3) * m := by nlinarith
  refine ⟨kLe, capLe, capPos, ?_⟩
  rw [sqrtK]
  change v ^ c + 3 * T < (w / d) ^ m
  calc
    _ ≤ 2 ^ ((m + 1) * (c + 1)) := sumBound
    _ < 2 ^ ((c + 3) * m) := Nat.pow_lt_pow_right (by decide) expBound
    _ = (2 ^ (c + 3)) ^ m := pow_mul _ _ _
    _ ≤ (w / d) ^ m := Nat.pow_le_pow_left qBound m

end PEqualNP.Outside.L_clb_252_aux

theorem PEqualNP.Outside.L_clb_252 : ∀ c : ℕ, ∃ v0 : ℕ, ∀ v : ℕ, v0 ≤ v →
    let m := Nat.log 2 v
    let k := m ^ 2 + 1
    let T := m - 9 * (Nat.log 2 m + 1)
    let w := v / 2 ^ T
    5 ≤ k ∧ T ≤ m ∧ 0 < T ∧
      v ^ c + 3 * T < (w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2)) ^ Nat.sqrt (k - 1) :=
  PEqualNP.Outside.L_clb_252_aux.main
