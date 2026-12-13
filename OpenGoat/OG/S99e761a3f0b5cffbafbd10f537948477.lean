import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

theorem OG.S99e761a3f0b5cffbafbd10f537948477 : ∀ (n m : ℕ) (B : Fin n → Fin n → ZMod 2) (x : ℕ → Fin n → ZMod 2) (k : ℕ → Fin n), (∃ A : ℕ → Fin n → Fin n → ZMod 2, A 0 = B ∧ (∀ t, t < m → A t (k t) = 0) ∧ (∀ t, t < m → ∀ r, A (t+1) r = if r = k t then x t else A t r)) ↔ (∀ t, t < m → B (k t) = 0) ∧ (∀ a b : ℕ, a < b → b < m → k a = k b → x a = 0) := by
  intro n m B x k
  constructor
  · rintro ⟨A, initial, vacant, update⟩
    -- Vacancies propagate backwards, and every prior write there was zero.
    have past (r : Fin n) (b : ℕ) (hb : b ≤ m) (empty : A b r = 0) :
        B r = 0 ∧ ∀ a < b, k a = r → x a = 0 := by
      induction b with
      | zero => exact ⟨by rw [← initial]; exact empty, fun a ha => by omega⟩
      | succ b ih =>
        rw [update b hb r] at empty
        have prev : A b r = 0 := by
          by_cases h : r = k b
          · rw [h, vacant b hb]
          · simpa [h] using empty
        obtain ⟨base, old⟩ := ih (by omega) prev
        refine ⟨base, ?_⟩
        intro a ha same
        by_cases e : a = b
        · subst a
          simpa [same] using empty
        · exact old a (by omega) same
    exact ⟨fun t ht => (past (k t) t ht.le (vacant t ht)).1,
      fun a b hab hb => (past (k b) b hb.le (vacant b hb)).2 a hab⟩
  · rintro ⟨start, repeats⟩
    let A (t : ℕ) (r : Fin n) : Fin n → ZMod 2 :=
      Nat.rec (B r) (fun u prev => if r = k u then x u else prev) t
    have step (t : ℕ) (r : Fin n) :
        A (t+1) r = if r = k t then x t else A t r := rfl
    refine ⟨A, rfl, ?_, fun t _ => step t⟩
    intro t ht
    have free (b : ℕ) (hb : b ≤ t) : A b (k t) = 0 := by
      induction b with
      | zero => exact start t ht
      | succ b ih =>
        rw [step]
        split
        · next h => exact repeats b t hb ht h.symm
        · exact ih (by omega)
    exact free t le_rfl
