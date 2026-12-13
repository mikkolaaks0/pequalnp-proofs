import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

theorem OG.Sd9bf932005b4c96c6dd3b179d47b9e21 : ∀ (N n q : ℕ) (A B : Finset (Fin n → Fin q)) (r : Fin N → Fin n → Fin q), (∀ x, x ∈ A → x ∈ B → False) → (∀ i j, r i = r j → i = j) → (∀ x, (∃ i, r i = x) ↔ x ∈ A ∨ x ∈ B) → ∀ (f g : (Fin n → Fin q) → Fin q) (a b : Fin q), (Finset.univ.filter fun i => f (r i) = a ∧ g (r i) = b).card = (A.filter fun x => f x = a ∧ g x = b).card + (B.filter fun x => f x = a ∧ g x = b).card := by
  intro N n q A B r disj inj all f g a b
  let pred := fun x => f x = a ∧ g x = b
  have eq : (Finset.univ.filter (fun i => pred (r i))).image r = A.filter pred ∪ B.filter pred := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i,hi,eq⟩
      subst x
      exact ((all (r i)).mp ⟨i,rfl⟩).imp (fun h => ⟨h,hi⟩) (fun h => ⟨h,hi⟩)
    · intro h
      have hh := h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      obtain ⟨i,rfl⟩ := (all x).mpr hh
      exact ⟨i, h.elim And.right And.right, rfl⟩
  have sep : Disjoint (A.filter pred) (B.filter pred) :=
    Finset.disjoint_left.mpr fun x ha hb =>
      disj x (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
  have ri : Function.Injective r := fun i j h => inj i j h
  have count := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ ri, Finset.card_union_of_disjoint sep] at count
  exact count
