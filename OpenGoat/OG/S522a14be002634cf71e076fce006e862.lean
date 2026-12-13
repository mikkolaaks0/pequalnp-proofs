import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.S522a14be002634cf71e076fce006e862 : ∀ n : ℕ, let V := Fin (n+1); ∀ (r q E D : ℕ) (bad : Fin r → Fin q → V × V → Bool), (Finset.univ.filter (fun t : Fin r × Fin q × (V × V) => bad t.1 t.2.1 t.2.2 = true)).card < (E+1)*(D+1) → (Finset.univ.filter (fun i : Fin r => D < (Finset.univ.filter (fun s : V × V => ∃ j : Fin q, bad i j s = true)).card)).card ≤ E := by
  intro n V r q E D bad total
  let Z := Finset.univ.filter (fun t : Fin r × Fin q × (V × V) => bad t.1 t.2.1 t.2.2 = true)
  let H := fun i => Finset.univ.filter (fun s : V × V => ∃ j, bad i j s = true)
  let A := Finset.univ.filter (fun i => D < (H i).card)
  let P := fun i => Z.filter (fun t => t.1 = i)
  have cap (i) (hi : i ∈ A) : D + 1 ≤ (P i).card := by
    have s : H i ⊆ (P i).image (fun t => t.2.2) := by
      intro u hu
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_image.mpr ⟨(i,j,u),Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩,rfl⟩
    exact (Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2).trans
      ((Finset.card_le_card s).trans Finset.card_image_le)
  have sep : Set.PairwiseDisjoint (↑A : Set (Fin r)) P := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun x hx hy =>
      ne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have sub : A.biUnion P ⊆ Z := by
    intro t ht
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp hi).1
  have h := Finset.card_le_card sub
  rw [Finset.card_biUnion sep] at h
  have sum := Finset.sum_le_sum cap
  rw [Finset.sum_const_nat (m := D+1) (fun _ _ => rfl)] at sum
  change A.card ≤ E
  by_contra no
  exact total.not_ge ((Nat.mul_le_mul_right (D+1) (show E+1 ≤ A.card by omega)).trans (sum.trans h))
