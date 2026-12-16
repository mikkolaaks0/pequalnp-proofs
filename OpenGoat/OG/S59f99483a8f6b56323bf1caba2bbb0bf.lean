import PEqualNP.Defs.Oracle

theorem OG.S59f99483a8f6b56323bf1caba2bbb0bf : ∀ (M : PEqualNP.Library.OracleTM2) (A : Language Bool) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) [DecidableEq M.tm.Λ], let q := fun i : ℕ ↦ ((flip bind (M.step A))^[i] (some c)).bind (fun d ↦ if d.l = some M.ask then some ((d.stk M.kq).reverse.map M.queryBit) else none); let L := fun t : ℕ ↦ (List.range t).filterMap q; ∀ t w, w ∈ L t ↔ ∃ i : ℕ, i + 1 ≤ t ∧ ∃ d, (flip bind (M.step A))^[i] (some c) = some d ∧ d.l = some M.ask ∧ (d.stk M.kq).reverse.map M.queryBit = w := by
  intro M A c inst q L t w
  constructor
  · intro hw
    obtain ⟨i, hi, hq⟩ := List.mem_filterMap.mp hw
    refine ⟨i, List.mem_range.mp hi, ?_⟩
    dsimp only [q] at hq
    cases he : (flip bind (M.step A))^[i] (some c) with
    | none => rw [he] at hq; contradiction
    | some d =>
      rw [he] at hq
      refine ⟨d, rfl, ?_⟩
      by_cases h : d.l = some M.ask
      · exact ⟨h, by simpa [h] using hq⟩
      · simp [h] at hq
  · rintro ⟨i, hi, d, he, h, rfl⟩
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    dsimp only [q]
    rw [he]
    simp [h]
