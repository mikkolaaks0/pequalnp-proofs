import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/- The two-level strategy used in OpenGoat 7796c4b83fae. -/
namespace TreePrices
variable {T : Type}

abbrev Entry (T : Type) := (T → Bool) × ℕ × ℕ

def value (w : List (Entry T)) (s : List T) : ℕ :=
  (w.map fun e => (e.2.1 - s.countP e.1) * e.2.2).sum

def load (w : List (Entry T)) (s : List T) (r : T) : ℕ :=
  (w.map fun e =>
    if e.1 r = true ∧ s.countP e.1 < e.2.1 then e.2.2 else 0).sum

theorem spend (w : List (Entry T)) (s : List T) (r : T) :
    value w s = value w (s ++ [r]) + load w s r := by
  induction w with
  | nil => simp [value, load]
  | cons e w ih =>
    have h : (e.2.1 - s.countP e.1) * e.2.2 =
        (e.2.1 - (s ++ [r]).countP e.1) * e.2.2 +
        (if e.1 r = true ∧ s.countP e.1 < e.2.1 then e.2.2 else 0) := by
      rw [List.countP_append]
      by_cases hr : e.1 r = true
      · simp only [List.countP_cons, hr, List.countP_nil, ite_true, zero_add, true_and]
        split
        · rw [← Nat.succ_mul]
          congr 1
          omega
        · have hz : e.2.1 - s.countP e.1 = 0 := by omega
          have hz' : e.2.1 - (s.countP e.1 + 1) = 0 := by omega
          rw [hz, hz']
          simp
      · simp [hr]
    simp only [value, load, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem step (w : List (Entry T)) (s : List T) (r : T) (n : ℕ)
    (h : n * load w s r < value w s) :
    n * value w s < value w s + n * value w (s ++ [r]) := by
  nth_rw 1 [spend w s r]
  rw [Nat.mul_add]
  omega

/-- Only the first two positions are needed. The tie-breaking function
    can be identically zero because the strict branch always suffices. -/
theorem two_levels (base : List T) (legal : T → Prop) (ok : Entry T → Prop)
    (p : List (Entry T)) (q : T → List (Entry T))
    (p_ok : ∀ e ∈ p, ok e) (q_ok : ∀ r, ∀ e ∈ q r, ok e)
    (bound : ∀ r, legal r → value p base ≤ 11 * load p base r →
      ∀ u, legal u → 10 * load (q r) (base ++ [r]) u < value (q r) (base ++ [r])) :
    ∃ w : List T → List (Entry T), (∀ a, ∀ e ∈ w a, ok e) ∧
      ∀ s : List T, s.length = 8 → (∀ r ∈ s, legal r) →
        ∃ (a : List T) (r : T) (b : List T), s = a ++ r::b ∧
          let f (t : List T) := value (w a) (base ++ t)
          let n := b.length + 4
          n * f a < f a + n * f (a ++ [r]) := by
  let w : List T → List (Entry T) := fun z =>
    match z with
    | [] => p
    | r :: _ => q r
  refine ⟨w, ?_, ?_⟩
  · intro a
    cases a with
    | nil => exact p_ok
    | cons r _ => exact q_ok r
  · rintro (_ | ⟨r, _ | ⟨u,b⟩⟩) hs ha
    · simp at hs
    · simp at hs
    simp only [List.length_cons] at hs
    have hr : legal r := ha r (by simp)
    have hu : legal u := ha u (by simp)
    rcases lt_or_ge (11 * load p base r) (value p base) with h | h
    · refine ⟨[], r, u :: b, rfl, ?_⟩
      have hn : (u :: b).length + 4 = 11 := by simp; omega
      simpa only [w, hn, List.nil_append, List.append_nil] using step p base r 11 h
    · refine ⟨[r], u, b, rfl, ?_⟩
      have hn : b.length + 4 = 10 := by omega
      simpa only [w, hn, List.append_assoc] using
        step (q r) (base ++ [r]) u 10 (bound r hr h u hu)

end TreePrices
