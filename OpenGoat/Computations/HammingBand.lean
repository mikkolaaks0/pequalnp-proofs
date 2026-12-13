import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/- A uniform two-step certificate for an alternating band of Hamming layers.

   Let n = 2a + d + k. There are d+1 layers, from a to a+d.
   A step at layer r sees r neighbours below and n-r above,
   dropping moves out of the band.  The 200 small instances have
   1 ≤ a ≤ 8, 3 ≤ d ≤ 7, 0 ≤ k ≤ 4. We need neither upper bound.
   All weights can be chosen in {1,2,3}. -/
namespace HammingBand

def base (a d n : ℕ) :=
  (Finset.range d).sup fun i => (a+i+1)*(n-(a+i))

def step (a d n : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  (if i = 0 then 0 else (a+i) * w (i-1)) +
  (if i < d then (n-(a+i)) * w (i+1) else 0)

-- The distances to the two ends of the band are i and j, with i+j=d.
def move (a k : ℕ) (v : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  (if i = 0 then 0 else (a+i) * v (i-1) (j+1)) +
  (if j = 0 then 0 else (a+j+k) * v (i+1) (j-1))

def narrow (i _j : ℕ) := if i = 1 then 3 else 1
def wide (i j : ℕ) := if i = 0 ∨ j = 0 then 1 else 2

lemma agree (a d k : ℕ) {w : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    (hw : ∀ i j, i+j=d → w i = v i j) (i j : ℕ) (h : i+j=d) :
    step a d (2*a+d+k) w i = move a k v i j := by
  unfold step move
  have hsub : 2*a+d+k-(a+i) = a+j+k := by omega
  rw [hsub]
  congr 1
  · split
    · rfl
    · rw [hw (i-1) (j+1) (by omega)]
  · by_cases hj : j = 0
    · rw [ite_eq_right (show ¬i < d by omega), ite_eq_left hj]
    · rw [ite_eq_left (show i < d by omega), ite_eq_right hj,hw (i+1) (j-1) (by omega)]

lemma max_pair (a d k : ℕ) : 4 * base a d (2*a+d+k) ≤ (2*a+d+k+1)^2 := by
  have cap : base a d (2*a+d+k) ≤ (2*a+d+k+1)^2 / 4 := by
    refine Finset.sup_le ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have sq (x y : ℕ) : x*y*4 ≤ (x+y)^2 := by
      rcases le_total x y with h|h
      · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
        ring_nf
        omega
      · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
        ring_nf
        omega
    have add : a+i+1+(2*a+d+k-(a+i)) = 2*a+d+k+1 := by omega
    simpa only [add] using sq (a+i+1) (2*a+d+k-(a+i))
  omega

-- After writing a = b+1, the gaps are quadratics with nonnegative
-- coefficients and a positive constant. Only distances 0,1,2,3 and ≥4
-- from each end need to be distinguished.
set_option maxHeartbeats 6000000 in
lemma four_layers (a k : ℕ) (ha : 1 ≤ a) (hk : k ≤ 4) (i j : ℕ) (h : i+j=3) :
    (2*a+3+k+1)^2 * narrow i j < 2 * move a k (move a k narrow) i j := by
  obtain ⟨b,rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
  have hi : i ≤ 3 := by omega
  have hj : j = 3 - i := by omega
  subst j
  interval_cases i
  all_goals interval_cases k <;> simp [move,narrow] <;> ring_nf <;> omega

set_option maxHeartbeats 16000000 in
lemma many_layers (a k : ℕ) (ha : 1 ≤ a) (hk : k ≤ 4) (i j : ℕ) (h : 4 ≤ i+j) :
    (2*a+(i+j)+k+1)^2 * wide i j < 2 * move a k (move a k wide) i j := by
  obtain ⟨b,rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
  rcases i with _|_|_|_|i <;> rcases j with _|_|_|_|j
  all_goals try omega
  all_goals simp [move,wide]
  all_goals interval_cases k <;> ring_nf <;> omega

theorem uniform (a d k : ℕ) (ha : 1 ≤ a) (hd : 3 ≤ d) (hk : k ≤ 4) :
    let n := 2*a+d+k
    ∃ w : ℕ → ℕ, ∀ j : Fin (d+1), let i := j.val
      0 < w i ∧ w i ≤ 3 ∧ (2*base a d n)*w i < step a d n (step a d n w) i := by
  intro n
  let v := if d = 3 then narrow else wide
  let w := fun i => v i (d-i)
  have link (i j : ℕ) (e : i+j=d) : w i = v i j := by
    have hj : d-i = j := by omega
    simp only [w,hj]
  have first := agree a d k link
  have second := agree a d k first
  refine ⟨w,?_⟩
  intro t i
  let j := d-i
  have hj : i+j=d := by have := t.isLt; unfold j i; omega
  have bounds : 0 < w i ∧ w i ≤ 3 := by
    unfold w v
    split <;> simp only [narrow, wide] <;> split <;> decide
  refine ⟨bounds.1,bounds.2,?_⟩
  have upper := Nat.mul_le_mul_right (w i) (max_pair a d k)
  have strict : (2*a+d+k+1)^2 * w i < 2 * step a d n (step a d n w) i := by
    rw [link i j hj,second i j hj]
    by_cases h : d=3
    · simpa only [v, ite_eq_left h, h] using four_layers a k ha hk i j (hj.trans h)
    · have h' := many_layers a k ha hk i j (by omega)
      simpa only [v, ite_eq_right h, hj] using h'
  have gap := lt_of_le_of_lt upper strict
  change 4 * base a d n * w i < 2 * step a d n (step a d n w) i at gap
  rw [show 4 * base a d n * w i = 2 * (2 * base a d n * w i) by ring] at gap
  omega

end HammingBand
