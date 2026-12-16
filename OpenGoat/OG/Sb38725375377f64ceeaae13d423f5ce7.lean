import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

set_option maxHeartbeats 1500000

theorem OG.Sb38725375377f64ceeaae13d423f5ce7 : ∀ (n t : ℕ) (B : ℕ → ℕ), let E := fun p q : ℕ ↦ ((p / n = q / n ∧ (p % n + 1 = q % n ∨ q % n + 1 = p % n)) ∨ (p % n = q % n ∧ (p / n + 1 = q / n ∨ q / n + 1 = p / n))); (∀ r : ℕ, r+1 ≤ t → E (B r) (B (r+1))) → let d := fun a b : ℕ ↦ (a-b)+(b-a); let D := fun a b : ℕ ↦ d (a/n) (b/n) + d (a%n) (b%n); ∀ (m : ℕ) (C R : Fin m → ℕ), (∀ i j, i ≠ j → R i + R j ≤ D (C i) (C j)) → B t = B 0 → (∀ i, R i ≤ D (C i) (B 0)) → ∀ (k : ℕ) (L : ℕ → List ℕ), t ≤ k → (∀ x, (L 0).getD x 1 ≠ (L t).getD x 1 → ∃ r, r ≤ t ∧ B r = x) → (∀ i, (L 0).getD (C i) 1 ≠ (L t).getD (C i) 1) → 2*(∑ i, R i) ≤ k := by
  intro n t B E steps d D m C R sep loop far k L cap hit diff
  have sym (x y : ℕ) : D x y = D y x := by unfold D d; omega
  have walk (a b : ℕ) (ab : a ≤ b) (bt : b ≤ t) : D (B a) (B b) ≤ b - a := by
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst a
      simp [D, d]
    | succ b ih =>
      by_cases last : a = b+1
      · subst a
        simp [D, d]
      have prev := ih (by omega) (by omega)
      have edge := steps b bt
      unfold D d at prev ⊢
      rcases edge with ⟨eq,h|h⟩ | ⟨eq,h|h⟩ <;> omega
  have visits (i : Fin m) : ∃ r, r ≤ t ∧ B r = C i := hit (C i) (diff i)
  choose r time atC using visits
  have left (i : Fin m) : R i ≤ r i := by
    have e := walk 0 (r i) (Nat.zero_le _) (time i)
    rw [atC, sym] at e
    exact (far i).trans (by omega)
  have right (i : Fin m) : r i + R i ≤ t := by
    have e := walk (r i) t (time i) le_rfl
    rw [atC, loop] at e
    have h := far i
    have a := time i
    omega
  -- Assign consecutive slides around a visit, using a half-open interval.
  let P := fun i => Finset.Ico (r i - R i) (r i + R i)
  have distinct : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x xi xj
    obtain ⟨li,ui⟩ := Finset.mem_Ico.mp xi
    obtain ⟨lj,uj⟩ := Finset.mem_Ico.mp xj
    rcases le_total (r i) (r j) with ij | ji
    · have h := walk (r i) (r j) ij (time j)
      rw [atC, atC] at h
      have e := sep i j ne
      omega
    · have h := walk (r j) (r i) ji (time i)
      rw [atC, atC] at h
      have e := sep j i (Ne.symm ne)
      omega
  have contained : Finset.univ.biUnion P ⊆ Finset.range t := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (right i))
  calc
    2 * (∑ i, R i) = ∑ i, (P i).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold P
      rw [Nat.card_Ico]
      have e := left i
      omega
    _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion distinct).symm
    _ ≤ (Finset.range t).card := Finset.card_le_card contained
    _ = t := Finset.card_range t
    _ ≤ k := cap
