import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.S592d7ba73a269835430eb065fa98664f : ∀ n k s t : ℕ, ∀ (code : Fin n → (Fin k × Fin s × Fin t)), Function.Injective code → let x := fun (h : Fin k) (i : Fin n) (v : Fin t) => (if (code i).1 = h ∧ (code i).2.2 = v then 1 else 0 : ℤ); let y := fun (h : Fin k) (j : Fin n) (u : Fin s) => (if (code j).1 = h ∧ (code j).2.1 = u then 1 else 0 : ℤ); ∀ w : Fin n → ℤ, ∀ o : Fin k → Bool, let L := fun (h : Fin k) (c i : Fin n) (v : Fin t) => x h i v * (if o h then 1 else if i = c then w c else 0); let R := fun (h : Fin k) (c j : Fin n) (u : Fin s) => y h j u * (if o h then (if j = c then w c else 0) else 1); ∀ c i j, (∑ h, L h c i (code j).2.2 * R h c j (code i).2.1) = if i=c ∧ j=c then w c else 0 := by
  intro n k s t code inj x y w o L R c i j
  rw [Finset.sum_eq_single (code i).1]
  · by_cases eq : i = j
    · subst j
      cases h : o (code i).1 <;> simp [L,R,x,y,h]
    · have off : ¬ ((code i).2.2 = (code j).2.2 ∧
          (code j).1 = (code i).1 ∧ (code j).2.1 = (code i).2.1) :=
        fun z => eq (inj (Prod.ext z.2.1.symm (Prod.ext z.2.2.symm z.1)))
      have no : ¬ (i = c ∧ j = c) := fun h => eq (h.1.trans h.2.symm)
      rw [ite_eq_right no]
      by_cases last : (code i).2.2 = (code j).2.2
      · have d : ¬ ((code j).1 = (code i).1 ∧ (code j).2.1 = (code i).2.1) :=
          fun h => off ⟨last,h⟩
        simp [R,y,d]
      · simp [L,x,last]
  · intro j _ ne
    simp [L,x,Ne.symm ne]
  · simp
