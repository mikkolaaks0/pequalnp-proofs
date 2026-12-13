import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

private theorem legalTrace : ∀ (n m : ℕ) (B : Fin n → Fin n → ZMod 2) (x : ℕ → Fin n → ZMod 2) (k : ℕ → Fin n), (∃ A : ℕ → Fin n → Fin n → ZMod 2, A 0 = B ∧ (∀ t, t < m → A t (k t) = 0) ∧ (∀ t, t < m → ∀ r, A (t+1) r = if r = k t then x t else A t r)) ↔ (∀ t, t < m → B (k t) = 0) ∧ (∀ a b : ℕ, a < b → b < m → k a = k b → x a = 0) := by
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

theorem OG.S1fb12bb323e99dc7cad32b37a09b641f : ∀ (n m : ℕ) (A : ℕ → Fin n → Fin n → ZMod 2) (x : ℕ → Fin n → ZMod 2) (k : ℕ → Fin n), (∀ t, t < m → ∀ j, A t (k t) j = 0) → (∀ t, t < m → ∀ r j, A (t+1) r j = if r = k t then x t j else A t r j) → ∃ f : Fin n → ℕ, ∀ y : Fin n → ZMod 2, (∀ t, t < m → (∑ j : Fin n, x t j * y j) = 0) ↔ (∀ r, f r < m → (∑ j : Fin n, x (f r) j * y j) = 0) := by
  intro n m A x k vacant update
  classical
  have repeats : ∀ a b : ℕ, a < b → b < m → k a = k b → x a = 0 := by
    have trace : ∃ T : ℕ → Fin n → Fin n → ZMod 2, T 0 = A 0 ∧
        (∀ t, t < m → T t (k t) = 0) ∧
        (∀ t, t < m → ∀ r, T (t+1) r = if r = k t then x t else T t r) := by
      refine ⟨A, rfl, fun t ht => funext (vacant t ht), ?_⟩
      intro t ht r
      funext j
      rw [update t ht r j]
      split <;> rfl
    exact ((legalTrace n m (A 0) x k).mp trace).2
  let W (r : Fin n) (t : ℕ) := t < m ∧ k t = r ∧ x t ≠ 0
  let f (r : Fin n) := if h : ∃ t, W r t then Classical.choose h else m
  have retains (t : ℕ) (ht : t < m) (live : x t ≠ 0) : f (k t) = t := by
    have existsHere : ∃ u, W (k t) u := ⟨t, ht, rfl, live⟩
    have picked : W (k t) (f (k t)) := by
      unfold f
      rw [dif_pos existsHere]
      exact Classical.choose_spec existsHere
    obtain ⟨hu, eq, nonzero⟩ := picked
    rcases lt_trichotomy (f (k t)) t with lt | same | gt
    · exact False.elim (nonzero (repeats _ _ lt ht eq))
    · exact same
    · exact False.elim (live (repeats _ _ gt hu eq.symm))
  refine ⟨f, fun y => ⟨fun all r hr => all (f r) hr, ?_⟩⟩
  intro small t ht
  by_cases zero : x t = 0
  · simp [zero]
  · have eq := retains t ht zero
    have pass := small (k t) (by rwa [eq])
    rwa [eq] at pass
