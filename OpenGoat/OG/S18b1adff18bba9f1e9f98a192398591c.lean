import PEqualNP.Defs.Search

open PEqualNP.Search

theorem OG.S18b1adff18bba9f1e9f98a192398591c : open PEqualNP.Search in
∀ (q : List Bool → Bool), let step := fun (G : CNF) (l : Literal) => [(l.1, q (encodeCNF ([(l.1,true)] :: G)))] :: G; ∀ (G : CNF) (xs : Clause), ∀ l ∈ xs, ∃ b : Bool, [(l.1,b)] ∈ xs.foldl step G := by
  intro q step G xs
  have keep (ys : Clause) (F : CNF) (c : Clause) (hc : c ∈ F) : c ∈ ys.foldl step F := by
    induction ys generalizing F with
    | nil => exact hc
    | cons l ys ih =>
      apply ih (step F l)
      exact List.mem_cons_of_mem _ hc
  induction xs generalizing G with
  | nil => simp
  | cons a xs ih =>
    intro l hl
    rcases List.mem_cons.mp hl with ha | hs
    · subst l
      refine ⟨q (encodeCNF ([(a.1,true)] :: G)),?_⟩
      exact keep xs (step G a) _ (List.mem_cons_self ..)
    · exact ih (step G a) l hs
