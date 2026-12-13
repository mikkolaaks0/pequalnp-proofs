import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem OG.Sc488631ace03da0bad161c2d3bb8b5b6 : ∀ (n r : ℕ) (D : ℕ → Finset (Fin n)) (P : ℕ → (Fin n → Bool) → Bool), (∀ i < r, ∀ X Y : (Fin n → Bool), P i (fun i => if i ∈ D r then Y i else X i) = P i X) → ∀ X Y : (Fin n → Bool), ((Finset.range r).filter (fun i => P i (fun i => if i ∈ D r then Y i else X i) = true)).card = ((Finset.range r).filter (fun i => P i X = true)).card := by
  intro n r D P stable X Y
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  rw [stable i (Finset.mem_range.mp hi) X Y]
