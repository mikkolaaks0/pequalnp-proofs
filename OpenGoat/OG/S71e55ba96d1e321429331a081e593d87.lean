import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Action.Defs

theorem OG.S71e55ba96d1e321429331a081e593d87 : ∀ n q : ℕ, let V := Fin (n+1); ∀ (f : Fin q → V → ℤ) (z : Fin q → ℤ), ∃ d : V, (∑ j : Fin q, (Finset.univ.filter (fun x => f j x ≠ z j)).card ^ 3) ≤ (n+1) * (∑ j : Fin q, (Finset.univ.filter (fun t : V × V => f j t.1 ≠ z j ∧ f j t.2 ≠ z j ∧ f j (t.1 + t.2 + d) ≠ z j)).card) := by
  intro n q V f z
  let S (j : Fin q) := Finset.univ.filter (fun x => f j x ≠ z j)
  let T (j : Fin q) (d : V) := Finset.univ.filter (fun t : V × V =>
    f j t.1 ≠ z j ∧ f j t.2 ≠ z j ∧ f j (t.1 + t.2 + d) ≠ z j)
  let score (d : V) := ∑ j : Fin q, (T j d).card
  have count (j : Fin q) : (∑ d : V, (T j d).card) = (S j).card ^ 3 := by
    let P := (S j).product (S j)
    have reduced (d : V) : T j d = P.filter (fun t => f j (t.1+t.2+d) ≠ z j) := by
      ext t
      simp [T,P,S,Finset.mem_product,and_assoc]
    have shift (t : V × V) :
        (∑ d : V, if f j (t.1+t.2+d) ≠ z j then 1 else 0 : ℕ) = (S j).card := by
      calc
        _ = ∑ x : V, if f j x ≠ z j then 1 else 0 :=
          Fintype.sum_equiv (Equiv.addLeft (t.1 + t.2)) _ _ (fun d => rfl)
        _ = _ := by rw [Finset.sum_boole,Nat.cast_id]
    calc
      _ = ∑ d : V, ∑ t ∈ P, if f j (t.1+t.2+d) ≠ z j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro d _
        rw [reduced,Finset.sum_boole,Nat.cast_id]
      _ = ∑ _t ∈ P, (S j).card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun t _ => shift t)
      _ = _ := by
        have pc : P.card = (S j).card * (S j).card := Finset.card_product _ _
        rw [Finset.sum_const,pc,smul_eq_mul,pow_succ,pow_two]
  obtain ⟨d,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset V) score
    ⟨0, Finset.mem_univ _⟩
  refine ⟨d,?_⟩
  change (∑ j : Fin q, (S j).card ^ 3) ≤ (n+1)*score d
  calc
    _ = ∑ e : V, score e := by
      simp only [score]
      rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
      exact Finset.sum_congr rfl (fun j _ => (count j).symm)
    _ ≤ ∑ _e : V, score d := Finset.sum_le_sum best
    _ = _ := by simp [V]
