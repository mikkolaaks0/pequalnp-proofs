import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

theorem OG.S5440173db552d4e81a771b0adf7ae23b : ∀ (m1 m2 n1 n2 k : ℕ) (H1 : Fin m1 → Fin n1 → ZMod 2) (H2 : Fin m2 → Fin n2 → ZMod 2) (s1 : Fin m1 → ZMod 2) (s2 : Fin m2 → ZMod 2), (∃ (x1 : Fin n1 → ZMod 2) (x2 : Fin n2 → ZMod 2), (∀ i : Fin m1, (Finset.univ : Finset (Fin n1)).sum (fun j => H1 i j * x1 j) = s1 i) ∧ (∀ i : Fin m2, (Finset.univ : Finset (Fin n2)).sum (fun j => H2 i j * x2 j) = s2 i) ∧ ((Finset.univ : Finset (Fin n1)).filter (fun j => x1 j ≠ 0)).card + ((Finset.univ : Finset (Fin n2)).filter (fun j => x2 j ≠ 0)).card ≤ k) ↔ (∃ k1 k2 : ℕ, k1 + k2 = k ∧ (∃ x1 : Fin n1 → ZMod 2, (∀ i : Fin m1, (Finset.univ : Finset (Fin n1)).sum (fun j => H1 i j * x1 j) = s1 i) ∧ ((Finset.univ : Finset (Fin n1)).filter (fun j => x1 j ≠ 0)).card ≤ k1) ∧ (∃ x2 : Fin n2 → ZMod 2, (∀ i : Fin m2, (Finset.univ : Finset (Fin n2)).sum (fun j => H2 i j * x2 j) = s2 i) ∧ ((Finset.univ : Finset (Fin n2)).filter (fun j => x2 j ≠ 0)).card ≤ k2)) := by
  intro m1 m2 n1 n2 k H1 H2 s1 s2
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    let a := (Finset.univ.filter fun j => x j ≠ 0).card
    change a + _ ≤ k at h
    exact ⟨a, k - a, by omega, ⟨x,hx,le_rfl⟩, ⟨y,hy,by omega⟩⟩
  · rintro ⟨a, b, rfl, ⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩
    exact ⟨x,y,hx,hy,Nat.add_le_add ha hb⟩
