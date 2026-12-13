import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

theorem OG.Sd3cfefccb3010ccbd9fa102f7923611a : ∀ n r : ℕ, ∀ S : Finset (Fin n), ∀ C : Finset (Finset (Fin n)), (∀ A ∈ C, A.card ≤ r) → (∀ A ∈ C, ∀ B ∈ C, A ∩ S = B ∩ S → A = B) → C.card ≤ (S.card + 1)^r := by
  intro n r S C weight recover
  classical
  have enc (A : ↥C) : ∃ f : Fin r → Option ↥S, ∀ x : ↥S, x.val ∈ A.val ↔ ∃ i, f i = some x := by
    have le : Fintype.card ↥(A.val) ≤ Fintype.card (Fin r) := by
      simpa using weight A.val A.property
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
    let atSlot (i : Fin r) (x : ↥S) : Prop := ∃ h : x.val ∈ A.val, e ⟨x.val,h⟩ = i
    let f (i : Fin r) : Option ↥S := if h : ∃ x, atSlot i x then some h.choose else none
    refine ⟨f, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · let i := e ⟨x.val,hx⟩
      have ex : ∃ y, atSlot i y := ⟨x,hx,rfl⟩
      refine ⟨i, ?_⟩
      unfold f
      rw [dif_pos ex]
      obtain ⟨hy,eq⟩ := ex.choose_spec
      exact congrArg some (Subtype.ext (congrArg (fun z : ↥(A.val) => z.val) (e.injective eq)))
    · rintro ⟨i,hi⟩
      unfold f at hi
      split at hi
      · next h =>
          have eq := Option.some.inj hi
          rw [← eq]
          exact h.choose_spec.choose
      · contradiction
  choose f hf using enc
  have inj : Function.Injective f := by
    intro A B eq
    apply Subtype.ext
    apply recover A.val A.property B.val B.property
    ext x
    simp only [Finset.mem_inter]
    by_cases h : x ∈ S
    · have h' := hf A ⟨x,h⟩
      rw [eq, ← hf B ⟨x,h⟩] at h'
      exact and_congr h' Iff.rfl
    · simp [h]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj
