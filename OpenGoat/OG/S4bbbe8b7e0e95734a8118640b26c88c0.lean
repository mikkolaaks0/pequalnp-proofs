import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff

theorem OG.S4bbbe8b7e0e95734a8118640b26c88c0 : let D : Finset (Fin 25) := {2,8,14,15,21}; ∀ R : Fin 10 → Finset (Fin 25), let v := fun i : Fin 25 => (Finset.univ.filter (fun k => i ∈ R k)).card; (∀ k, (R k).card ≤ 6) → (∀ i, i ∉ D → 24 ≤ 2+9*v i) → 1 ≤ v 14 → False := by
  intro D R v hr hd hv
  let i : Fin 25 := 14
  have hiD : i ∈ D := by unfold i D; decide
  change 1 ≤ v i at hv
  let good := (Finset.univ : Finset (Fin 25)) \ D
  have hc : good.card = 20 := by
    have d : D.card = 5 := by unfold D; decide
    simp only [good, Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin, d]
    <;> decide
  have hi : i ∉ good := fun hh => (Finset.mem_sdiff.mp hh).2 hiD
  have hl : 60 ≤ ∑ j ∈ good, v j := by
    calc
      60 = ∑ _j ∈ good, (3 : ℕ) := by simp [hc]
      _ ≤ ∑ j ∈ good, v j := by
        apply Finset.sum_le_sum
        intro j hj
        have h := hd j (Finset.mem_sdiff.mp hj).2
        omega
  let U := insert i good
  have hu : (∑ j ∈ U, v j) ≤ 60 := by
    calc
      (∑ j ∈ U, v j) = ∑ j ∈ U, ∑ k : Fin 10, if j ∈ R k then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp [v]
      _ = ∑ k : Fin 10, ∑ j ∈ U, if j ∈ R k then (1 : ℕ) else 0 := Finset.sum_comm
      _ ≤ ∑ _k : Fin 10, (6 : ℕ) := by
        apply Finset.sum_le_sum
        intro k _
        have sub : U ∩ R k ⊆ R k := Finset.inter_subset_right
        simpa using (Finset.card_le_card sub).trans (hr k)
      _ = 60 := by simp
  rw [show U = insert i good from rfl, Finset.sum_insert hi] at hu
  omega
