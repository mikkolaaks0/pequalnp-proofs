import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

theorem OG.Sbb5b00f07be3a4c1497c501a10aa88e7 : let owns := fun (p : Fin 3 → Bool) (L R : Fin 4 → Finset (Fin 3)) => (∀ r, ∀ e ∈ L r, p e = true) ∧ (∀ r, ∀ e ∈ R r, p e = false); let fitsMasks := fun (L R : Fin 4 → Finset (Fin 3)) => (∀ r s, (L r ∪ R s).Nonempty) ∧ (∀ r, ∀ e ∈ L r ∪ R r, e.val ≠ r.val); ∀ p, ∃ L R, owns p L R ∧ fitsMasks L R ∧ (∀ r s, (L r ∪ R s).card = 1) := by
  intro owns fitsMasks p
  have two : ∃ a b : Fin 3, a ≠ b ∧ p a = p b := by
    by_cases h : p 0 = p 1
    · exact ⟨0,1,by decide,h⟩
    by_cases g : p 0 = p 2
    · exact ⟨0,2,by decide,g⟩
    exact ⟨1,2,by decide,by
      cases a : p 0 <;> cases b : p 1 <;> cases c : p 2 <;> simp_all⟩
  obtain ⟨a,b,ne,eq⟩ := two
  let f := fun r : Fin 4 => if a.val = r.val then b else a
  have prop (r) : (f r).val ≠ r.val ∧ p (f r) = p a := by
    unfold f
    split
    · next q => exact ⟨fun h => ne (Fin.ext (q.trans h.symm)),eq.symm⟩
    · next q => exact ⟨q,rfl⟩
  cases h : p a with
  | true =>
    refine ⟨fun r => {f r},fun _ => ∅,?_,?_,?_⟩
    · simp [owns,fun r => (prop r).2.trans h]
    · simp [fitsMasks,fun r => (prop r).1]
    · simp
  | false =>
    refine ⟨fun _ => ∅,fun r => {f r},?_,?_,?_⟩
    · simp [owns,fun r => (prop r).2.trans h]
    · simp [fitsMasks,fun r => (prop r).1]
    · simp
