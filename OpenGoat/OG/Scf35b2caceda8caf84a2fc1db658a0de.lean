import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

theorem OG.Scf35b2caceda8caf84a2fc1db658a0de : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool), (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v = true) ↔ (∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j : Fin k, i ≠ j → adj (f i) (f j) = true) := by
  intro n k adj
  constructor
  · rintro ⟨S, size, clique⟩
    let e : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq
      (show Fintype.card ↥S = k by simpa using size)).symm
    refine ⟨fun i => (e i).val, ?_, ?_⟩
    · intro i j eq
      exact e.injective (Subtype.ext eq)
    · intro i j ne
      exact clique _ (e i).property _ (e j).property
        (fun h => ne (e.injective (Subtype.ext h)))
  · rintro ⟨f, inj, edges⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ inj]
      simp
    · intro u hu v hv ne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact edges i j (fun e => ne (congrArg f e))
