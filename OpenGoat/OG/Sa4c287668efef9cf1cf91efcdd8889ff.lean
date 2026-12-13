import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card

theorem OG.Sa4c287668efef9cf1cf91efcdd8889ff : ∀ m n e : ℕ, m ≤ 2 ^ n * (2 * e + 1) → ∃ (tag : Fin m → Fin (2 ^ n)) (P : Fin m → Fin (2 ^ n) → Bool) (E : Fin m → Finset (Fin m)), (∀ j, (E j).card ≤ e) ∧ ∀ i j, i ∉ E j → (P i (tag j) = true ↔ j ≤ i) := by
  intro m n e cap
  let d := 2 * e + 1
  have hd : 0 < d := Nat.succ_pos _
  let tag : Fin m → Fin (2 ^ n) := fun j =>
    ⟨j.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_lt_of_le j.isLt cap)⟩
  let center (t : Fin (2 ^ n)) := t.val * d + e
  let P (i : Fin m) (t : Fin (2 ^ n)) := decide (center t ≤ i.val)
  -- Keep the nominal midpoint even when the last block is truncated.
  let E (j : Fin m) := Finset.univ.filter (fun i : Fin m =>
    min j.val (center (tag j)) ≤ i.val ∧ i.val < max j.val (center (tag j)))
  refine ⟨tag, P, E, ?_, ?_⟩
  · intro j
    let c := center (tag j)
    have near : j.val ≤ c + e ∧ c ≤ j.val + e := by
      change j.val ≤ j.val / d * d + e + e ∧ j.val / d * d + e ≤ j.val + e
      rw [Nat.mul_comm (j.val / d)]
      have split := Nat.mod_add_div j.val d
      have bound := Nat.mod_lt j.val hd
      unfold d at *
      omega
    let offset : Fin m → ℕ := fun i => i.val - min j.val c
    have le : (E j).card ≤ (Finset.range e).card := by
      apply Finset.card_le_card_of_injOn offset
      · intro i hi
        have h : min j.val c ≤ i.val ∧ i.val < max j.val c :=
          (Finset.mem_filter.mp hi).2
        apply Finset.mem_range.mpr
        unfold offset
        omega
      · intro i hi l hl eq
        have h1 : min j.val c ≤ i.val := (Finset.mem_filter.mp hi).2.1
        have h2 : min j.val c ≤ l.val := (Finset.mem_filter.mp hl).2.1
        unfold offset at eq
        apply Fin.ext
        omega
    simpa using le
  · intro i j outside
    have miss : ¬ (min j.val (center (tag j)) ≤ i.val ∧
        i.val < max j.val (center (tag j))) :=
      fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [P, decide_eq_true_eq]
    omega
