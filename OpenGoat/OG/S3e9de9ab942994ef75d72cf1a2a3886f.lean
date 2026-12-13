import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.S3e9de9ab942994ef75d72cf1a2a3886f : ∀ (n : ℕ), ∀ (G : ℕ → ℕ → ((Fin n → Bool) → Prop) → ((Fin n → Bool) → Prop) → Prop), (∀ d s A B, G d s A B ↔ (1 ≤ s ∧ ∃ i : Fin n, (∀ x, A x → x i = true) ∧ ∀ y, B y → y i = false) ∨ ∃ h u v C D, h + 1 ≤ d ∧ u + v ≤ s ∧ (((∀ x, A x ↔ C x ∨ D x) ∧ G h u C B ∧ G h v D B) ∨ ((∀ y, B y ↔ C y ∨ D y) ∧ G h u A C ∧ G h v A D))) → ∀ (p q : ((Fin n → Bool) → Prop) → ℕ), (∀ f, f = p ∨ f = q → ∀ (A C D : (Fin n → Bool) → Prop), (∀ x, A x ↔ C x ∨ D x) → f A ≤ f C + f D) → (∀ (A B : (Fin n → Bool) → Prop) (i : Fin n), (∀ x, A x → x i = true) → (∀ y, B y → y i = false) → p A * q B ≤ 1) → ∀ d s A B, G d s A B → p A * q B ≤ s := by
  intro n G spec p q sub leaf
  have loop (r : ℕ) : ∀ d ≤ r, ∀ s A B, G d s A B → p A * q B ≤ s := by
    induction r with
    | zero =>
      intro d hd s A B g
      rcases (spec _ _ _ _).mp g with ⟨pos,i,x,y⟩|⟨h,u,v,C,D,depth,_⟩
      · exact (leaf _ _ _ x y).trans pos
      · omega
    | succ r ih =>
      intro d hd s A B g
      rcases (spec _ _ _ _).mp g with ⟨pos,i,x,y⟩|⟨h,u,v,C,D,depth,cost,split⟩
      · exact (leaf _ _ _ x y).trans pos
      have lim : h ≤ r := by omega
      rcases split with ⟨cover,l,t⟩|⟨cover,l,t⟩
      · have b := Nat.mul_le_mul_right (q B) (sub p (.inl rfl) _ _ _ cover)
        rw [Nat.add_mul] at b
        exact b.trans ((Nat.add_le_add (ih _ lim _ _ _ l) (ih _ lim _ _ _ t)).trans cost)
      · have b := Nat.mul_le_mul_left (p A) (sub q (.inr rfl) _ _ _ cover)
        rw [Nat.mul_add] at b
        exact b.trans ((Nat.add_le_add (ih _ lim _ _ _ l) (ih _ lim _ _ _ t)).trans cost)
  exact fun d => loop d d le_rfl
