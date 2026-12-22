import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- An exact homogeneous test for the rational score constraint
   in OpenGoat 8f89a4d11e17. This does not assume a particular cover. -/
namespace CoverScore

theorem ray (a b : ℚ) :
    (∀ t : ℚ, 13 * t * a - t^2 * b ≤ 105) ↔ 169 * a^2 ≤ 420 * b := by
  constructor
  · intro h
    by_cases hz : a = 0
    · subst a
      have h1 := h 1
      by_contra! hbad
      have hb : b < 0 := by linarith
      have h2 := mul_le_mul_of_nonpos_left (h (106/b)) hb.le
      have hh : b * ((106/b)^2 * b) = 106^2 := by
        field_simp [ne_of_lt hb]
      nlinarith
    · have h1 := h (210 / (13*a))
      have c : 13 * (210 / (13*a)) * a = 210 := by field_simp
      rw [c] at h1
      have h2 : (210 / (13*a))^2 * b * (13*a)^2 = 210^2*b := by field_simp
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (13*a))
      nlinarith
  · intro h t
    have H := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    nlinarith [sq_nonneg (13*t*a - 210)]


abbrev Probe := Fin 30 → Fin 14 → ℚ
abbrev Cell := Fin 30 → Fin 25 → ℚ

def load (Q : Fin 30 → Finset (Fin 14)) (P : Fin 25 → Finset (Fin 14))
    (t : Probe) : Cell :=
  fun j p => ∑ i ∈ Q j, if i ∈ P p then t j i else 0

def mass (m : Cell) (j : Fin 30) := ∑ p, m j p
def cost (m : Cell) (j : Fin 30) := 600 * (∑ p, m j p ^ 2) - 23 * mass m j ^ 2

def Bound (Q : Fin 30 → Finset (Fin 14)) (P : Fin 25 → Finset (Fin 14)) :=
  ∀ t : Probe, (∑ j, (13 * mass (load Q P t) j - cost (load Q P t) j)) ≤ 105

variable {Q : Fin 30 → Finset (Fin 14)} {P : Fin 25 → Finset (Fin 14)}

theorem rescale (h : Bound Q P) (t : Probe) (c : Fin 30 → ℚ) :
    (∑ j, (13 * c j * mass (load Q P t) j - c j ^ 2 * cost (load Q P t) j)) ≤ 105 := by
  let w : Probe := fun j i => c j * t j i
  have hw (j : Fin 30) (p : Fin 25) : load Q P w j p = c j * load Q P t j p := by
    unfold load
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b : i ∈ P p <;> simp [b, w]
  have hs (j : Fin 30) : mass (load Q P w) j = c j * mass (load Q P t) j := by
    simp only [mass, hw, Finset.mul_sum]
  have hc (j : Fin 30) : cost (load Q P w) j = c j ^ 2 * cost (load Q P t) j := by
    unfold cost
    rw [hs]
    simp only [hw, mul_pow, ← Finset.mul_sum]
    ring
  simpa only [hs, hc, mul_assoc] using h w

theorem test_iff :
    Bound Q P ↔ ∀ t : Probe, 169 * (∑ j, mass (load Q P t) j)^2 ≤
        420 * (∑ j, cost (load Q P t) j) := by
  constructor
  · intro h t
    apply (ray _ _).mp
    intro z
    simpa only [Finset.mul_sum, Finset.sum_sub_distrib] using rescale h t (fun _ => z)
  · intro h t
    simpa only [Finset.sum_sub_distrib, Finset.mul_sum, one_pow, mul_one, one_mul]
      using (ray _ _).mpr (h t) 1

/-- Different scalings for each of the thirty columns. A vanishing
denominator contributes zero by the convention for division in Q. -/
theorem column_test (h : Bound Q P) (t : Probe) :
    (∑ j, 169 * mass (load Q P t) j ^ 2 / (4 * cost (load Q P t) j)) ≤ 105 := by
  let m := load Q P t
  let c (j : Fin 30) := 13 * mass m j / (2 * cost m j)
  refine le_trans (le_of_eq ?_) (rescale h t c)
  apply Finset.sum_congr rfl
  intro j _
  change 169 * mass m j ^ 2 / (4 * cost m j) =
    13 * c j * mass m j - c j ^ 2 * cost m j
  dsimp only [c]
  by_cases hb : cost m j = 0
  · simp [hb]
  · field_simp
    ring


/-- The thirty independent scale checks, including zero loads. -/
theorem column_test_iff : Bound Q P ↔
    ∀ t : Probe, (∀ j, 169 * mass (load Q P t) j ^ 2 ≤ 420 * cost (load Q P t) j) ∧
    (∑ j, 169 * mass (load Q P t) j ^ 2 / (4 * cost (load Q P t) j)) ≤ 105 := by
  constructor
  · intro h t
    refine ⟨?_, column_test h t⟩
    intro j
    apply (ray _ _).mp
    intro z
    have H := rescale h t (fun k => if k = j then z else 0)
    rw [Finset.sum_eq_single j] at H
    · simpa using H
    · intro k _ hne
      simp [hne]
    · simp
  · intro test t
    obtain ⟨hn, hu⟩ := test t
    refine le_trans (Finset.sum_le_sum ?_) hu
    intro j _
    specialize hn j
    set a := mass (load Q P t) j
    set b := cost (load Q P t) j
    by_cases hz : b = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg a]
      simp [ha, hz]
    · have hb : 0 < b := lt_of_le_of_ne (by nlinarith [sq_nonneg a]) (Ne.symm hz)
      apply (le_div_iff₀ (by linarith : 0 < 4 * b)).mpr
      nlinarith [sq_nonneg (13*a - 2*b)]

/-- Check the unweighted multiplicities. This avoids denominators. -/
theorem multiplicity_bound (h : Bound Q P) :
    let m := load Q P (fun _ _ => 1)
    169 * (∑ j, mass m j) ^ 2 + 9660 * (∑ j, mass m j ^ 2) ≤
      252000 * (∑ j, ∑ p, m j p ^ 2) := by
  intro m
  have H := test_iff.mp h (fun _ _ => 1)
  simp only [cost, Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  dsimp only [m]
  linarith


def mult (Q : Fin 30 → Finset (Fin 14)) (P : Fin 25 → Finset (Fin 14))
    (j : Fin 30) (p : Fin 25) : ℕ := (Q j ∩ P p).card

def excess (Q : Fin 30 → Finset (Fin 14)) (P : Fin 25 → Finset (Fin 14)) : ℕ :=
  ∑ j, ∑ p, (mult Q P j p - 1) * (mult Q P j p - 2)

def area (Q : Fin 30 → Finset (Fin 14)) (P : Fin 25 → Finset (Fin 14)) : ℕ :=
  ∑ j, ∑ p, mult Q P j p

def covered (Q : Fin 30 → Finset (Fin 14)) (P : Fin 25 → Finset (Fin 14)) : ℕ :=
  ∑ j, ∑ p, if 0 < mult Q P j p then 1 else 0

lemma unit_load (j : Fin 30) (p : Fin 25) :
    load Q P (fun _ _ => 1) j p = (mult Q P j p : ℚ) := by
  unfold load mult
  rw [← Finset.sum_filter]
  have e : (Q j).filter (fun i => i ∈ P p) = Q j ∩ P p := by
    ext i
    simp
  rw [e]
  simp

lemma cell (k : ℕ) :
    (k : ℚ)^2 = 3 * (k : ℚ) - 2 * (↑(if 0 < k then 1 else 0 : ℕ) : ℚ)
      + ↑((k - 1) * (k - 2)) := by
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | n+2 =>
    rw [ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    ring

theorem floor_bound (h : Bound Q P) (hc : covered Q P = 600) :
    491 * (area Q P : ℚ)^2 ≤ 252000 * (3*(area Q P : ℚ) - 1200 + excess Q P) := by
  let m := load Q P (fun _ _ => 1)
  let a := (area Q P : ℚ)
  have he : (∑ j, mass m j) = a := by
    simp only [mass, m, unit_load, a, area, Nat.cast_sum]
  have he2 : (∑ j, ∑ p, m j p ^ 2) = 3*a - 1200 + excess Q P := by
    have hcell (j : Fin 30) (p : Fin 25) :
        m j p ^ 2 = 3 * (mult Q P j p : ℚ) -
          2 * (↑(if 0 < mult Q P j p then 1 else 0 : ℕ) : ℚ) +
          ↑((mult Q P j p - 1) * (mult Q P j p - 2)) := by
      rw [show m j p = (mult Q P j p : ℚ) from unit_load j p]
      exact cell _
    simp only [hcell, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Nat.cast_sum]
    change 3 * (area Q P : ℚ) - 2 * (covered Q P : ℚ) + (excess Q P : ℚ) = _
    rw [hc]
    dsimp only [a]
    norm_num
  have v : 0 ≤ ∑ j, (mass m j - a/30)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at v
  have w := multiplicity_bound h
  change 169 * (∑ j, mass m j) ^ 2 + 9660 * (∑ j, mass m j ^ 2) ≤
    252000 * (∑ j, ∑ p, m j p ^ 2) at w
  rw [he, he2] at w
  change 491 * a^2 ≤ 252000 * (3*a - 1200 + excess Q P)
  norm_num at v
  linarith

theorem at_664 (h : Bound Q P) (hc : covered Q P = 600) (ha : area Q P = 664) :
    68 ≤ excess Q P := by
  have he := floor_bound h hc
  rw [ha] at he
  norm_num at he
  by_contra! hlt
  have low : (excess Q P : ℚ) ≤ 67 := by exact_mod_cast (show excess Q P ≤ 67 by omega)
  linarith



lemma even_cell (n : ℕ) :
    (n - 1) * (n - 2) = (n - 1) * (n - 2) / 2 + (n - 1) * (n - 2) / 2 := by
  have e : (n - 1) % 2 = 0 ∨ (n - 2) % 2 = 0 := by omega
  have e2 : (n-1)*(n-2)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases e with e | e <;> simp [e]
  omega

lemma even_total (u : Fin 30 → Fin 25 → ℕ) :
    ∃ k : ℕ, (∑ j, ∑ p, (u j p-1)*(u j p-2)) = k + k := by
  refine ⟨∑ j, ∑ p, (u j p-1)*(u j p-2)/2, ?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact even_cell (u j p)

lemma round_bound (a e : ℕ) (h : 491 * (a : ℚ)^2 ≤ 252000 * (3*(a : ℚ) - 1200 + e))
    (ha : a ≤ 720) (hev : ∃ k : ℕ, e = k+k) : 52 ≤ e := by
  obtain ⟨k, hk⟩ := hev
  by_contra! hlt
  have hq : (a : ℚ) ≤ 720 := by exact_mod_cast ha
  have low : (e : ℚ) ≤ 50 := by exact_mod_cast (show e ≤ 50 by omega)
  nlinarith [sq_nonneg ((a : ℚ) - 720)]

theorem through_720 (h : Bound Q P) (hc : covered Q P = 600) (ha : area Q P ≤ 720) :
    52 ≤ excess Q P :=
  round_bound _ _ (floor_bound h hc) ha (even_total (mult Q P))

end CoverScore
