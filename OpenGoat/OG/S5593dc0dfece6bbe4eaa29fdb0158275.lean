import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

theorem OG.S5593dc0dfece6bbe4eaa29fdb0158275 : ∀ {V I : Type} [DecidableEq V] (a b : I → V), let U := fun E : Finset I => E.image a ∪ E.image b; ∀ (s : Finset I → V → Bool), let R := fun E : Finset I => E.filter (fun i => s E (a i) = false ∧ s E (b i) = false); ∀ (S : Finset I) (run : Finset I → Prop) [DecidablePred run], (∀ E ⊆ S, run E → R E ⊂ E) → let F := fun E => if run E then R E else E; ∀ k : ℕ, run (F^[k] S) → (U (F^[k] S)).card + k ≤ (U S).card := by
  intro V I dec a b U s R S run inst step F
  have loss (E : Finset I) (h : R E ⊂ E) :
      ∃ v ∈ U E, s E v = true ∧ v ∉ U (R E) := by
    have lost : ∃ i ∈ E, i ∉ R E := by
      apply Classical.byContradiction
      intro neg
      have contra : E ⊆ R E := by
        intro i hi
        exact Classical.byContradiction fun drop => neg ⟨i,hi,drop⟩
      exact h.2 contra
    obtain ⟨i,hi,drop⟩ := lost
    have off : ∀ v ∈ U (R E), s E v = false := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hj).2.1
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hj).2.2
    by_cases ha : s E (a i) = true
    · exact ⟨a i, Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem a hi)), ha,
        fun h => Bool.false_ne_true ((off _ h).symm.trans ha)⟩
    have hb : s E (b i) = true := by
      by_contra hn
      exact drop (Finset.mem_filter.mpr ⟨hi, Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hn⟩)
    exact ⟨b i, Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem b hi)), hb,
      fun h => Bool.false_ne_true ((off _ h).symm.trans hb)⟩
  have invariant (k : ℕ) : F^[k] S ⊆ S ∧
      (run (F^[k] S) → (U (F^[k] S)).card + k ≤ (U S).card) := by
    induction k with
    | zero => exact ⟨Finset.Subset.refl _, fun _ => le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let E := F^[k] S
      change F E ⊆ S ∧ (run (F E) → (U (F E)).card + (k+1) ≤ (U S).card)
      by_cases active : run E
      · have strict := step E ih.1 active
        have eq : F E = R E := ite_eq_left active
        rw [eq]
        refine ⟨Finset.Subset.trans strict.1 ih.1, fun _ => ?_⟩
        obtain ⟨v,hv,_,gone⟩ := loss E strict
        have lt : (U (R E)).card < (U E).card := by
          apply Finset.card_lt_card
          exact ⟨Finset.union_subset_union (Finset.image_mono a strict.1) (Finset.image_mono b strict.1),
            fun rev => gone (rev hv)⟩
        have small : (U E).card + k ≤ (U S).card := ih.2 active
        omega
      · have eq : F E = E := ite_eq_right active
        rw [eq]
        exact ⟨ih.1, fun ha => (active ha).elim⟩
  exact fun k => (invariant k).2
