import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.Sc22a7090d8297ccee8bd743acef132bd : ∀ (n m : ℕ) (H : ℕ → Finset (Fin n)) (vote : ℕ → Fin n → Bool)
  (label : ℕ → Bool), (H m).Nonempty →
  (∀ i < m, H (i+1) ⊆ (H i).filter (fun h => vote i h = label i)) →
  let bad := (Finset.range m).filter fun i =>
    ((H i).filter (fun h => vote i h = label i)).card ≤
    ((H i).filter (fun h => vote i h ≠ label i)).card
  2^bad.card * (H m).card ≤ (H 0).card ∧
  ((∀ i < m, 2 * (H (i+1)).card ≤ (H i).card) → 2^m ≤ (H 0).card) := by
  intro n m H vote label survive cons bad
  let loses := fun i =>
    ((H i).filter (fun h => vote i h = label i)).card ≤
    ((H i).filter (fun h => vote i h ≠ label i)).card
  have charged (t : ℕ) (ht : t ≤ m) :
      2^((Finset.range t).filter loses).card * (H t).card ≤ (H 0).card := by
    induction t with
    | zero => simp
    | succ t ih =>
      have old := ih (by omega)
      have good := Finset.card_le_card (cons t ht)
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases fail : loses t
      · rw [ite_eq_left fail, Finset.card_insert_of_notMem (by simp), Nat.pow_succ,Nat.mul_assoc]
        apply le_trans _ old
        apply Nat.mul_le_mul_left
        have both := Finset.card_filter_add_card_filter_not (s := H t) (fun h => vote t h = label t)
        change ((H t).filter (fun h => vote t h = label t)).card +
          ((H t).filter (fun h => vote t h ≠ label t)).card = (H t).card at both
        unfold loses at fail
        omega
      · rw [ite_eq_right fail]
        exact le_trans (Nat.mul_le_mul_left _ (good.trans (Finset.card_filter_le _ _))) old
  refine ⟨charged m le_rfl,?_⟩
  intro half
  have all (t : ℕ) (ht : t ≤ m) : 2^t * (H t).card ≤ (H 0).card := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half t ht)).trans (ih (by omega))
  exact le_trans (by simpa using Nat.mul_le_mul_left (2^m) (show 1 ≤ (H m).card from
    Finset.card_pos.mpr survive)) (all m le_rfl)
