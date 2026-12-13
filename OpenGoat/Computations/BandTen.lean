import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/- An obstruction to using tiny weights for an *optimal* two-step
   certificate. This is a separate question from beating twice the
   best boundary product. The alternating band comprises layers 1 to 7
   of the 10-cube. The largest boundary product is 30. -/
namespace BandTen

def step (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  (if i = 0 then 0 else (1+i)*w (i-1)) +
  (if i < 6 then (10-(1+i))*w (i+1) else 0)

def Cert (b cap : ℕ) :=
  ∃ w : ℕ → ℕ, ∀ i : Fin 7, 0 < w i.val ∧ w i.val ≤ cap ∧
    b * w i.val < step (step w) i.val

-- Even positions have two-step diagonal 18,52,60,28.
-- Write the four positive integer slacks as p, q, 5s, r.
-- The weighted sum 9030p+115885q+1083390s+64680r equals 665z.
-- Below the proposed cap this forces s=1 and r at most five.
lemma minimum_even (x z y t : ℕ)
    (h0 : 77*x < 72*z) (h2 : 43*z < 6*x+42*y)
    (h4 : 35*y < 20*z+20*t) (h6 : 67*t < 42*y) : 2351 ≤ z := by
  by_contra small
  have tight : 4*z+4*t = 7*y+1 := by omega
  let r := 42*y-67*t
  have hr : r + 67*t = 42*y := by unfold r; omega
  have hr1 : 1 ≤ r := by omega
  have hr5 : r ≤ 5 := by omega
  have eq : 301*y+67+4*r = 268*z := by omega
  -- In particular z-9r is 226 modulo 301. There are only
  -- two possible quotients since 1910 < z < 2351.
  have dvd : (301:ℤ) ∣ (z:ℤ)-9*r-226 := by
    refine ⟨228*(y:ℤ) - 203*z + 3*r + 50, ?_⟩
    omega
  obtain ⟨m,hm⟩ := dvd
  have cases : m = 6 ∨ m = 7 := by omega
  rcases cases with h|h <;> interval_cases r <;> omega

lemma exact_minimum (cap : ℕ) : Cert 95 cap ↔ 2351 ≤ cap := by
  constructor
  · rintro ⟨w, hw⟩
    have h0 := (hw 0).2.2
    have h2 := (hw 2).2.2
    have h4 := (hw 4).2.2
    have h6 := (hw 6).2.2
    simp [step] at h0 h2 h4 h6
    apply le_trans _ (hw 2).2.1
    change 2351 ≤ w 2
    exact minimum_even (w 0) (w 2) (w 4) (w 6) (by omega) (by omega) (by omega) (by omega)
  · intro h
    let w : ℕ → ℕ := fun i => [2198,2334,2351,2209,2093,1791,1312].getD i 0
    have ok : ∀ i : Fin 7, 0 < w i.val ∧ w i.val ≤ 2351 ∧
        95*w i.val < step (step w) i.val ∧ step (step w) i.val < 96*w i.val := by
      unfold w
      decide +kernel
    exact ⟨w, fun i => ⟨(ok i).1, (ok i).2.1.trans h, (ok i).2.2.1⟩⟩

-- Odd positions alone cannot support threshold 95 with 8-bit weights either.
lemma odd_obstruction (x y z : ℕ)
    (h1 : 53*x < 56*y) (h3 : 37*y < 12*x+30*z) (h5 : 37*z < 30*y) :
    571 ≤ y := by omega

-- Multipliers 1,13,25,8 on the even rows forbid a strict lower
-- certificate at 96 for every cap.
lemma no_higher (cap : ℕ) : ¬ Cert 96 cap := by
  rintro ⟨w,hw⟩
  have h0 := (hw 0).2.2
  have h2 := (hw 2).2.2
  have h4 := (hw 4).2.2
  have h6 := (hw 6).2.2
  simp [step] at h0 h2 h4 h6
  omega

lemma small_witness : Cert 94 11 := by
  refine ⟨fun i => [8,11,9,11,8,9,5].getD i 0, ?_⟩
  decide +kernel

theorem limits :
    Cert 94 11 ∧ ¬ Cert 95 255 ∧ (∀ c, Cert 95 c ↔ 2351 ≤ c) ∧ (∀ c, ¬ Cert 96 c) :=
  ⟨small_witness, fun h => (by decide : ¬ 2351 ≤ 255) ((exact_minimum 255).mp h),
    exact_minimum, no_higher⟩
end BandTen
