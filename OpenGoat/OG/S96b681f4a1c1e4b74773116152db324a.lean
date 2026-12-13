import Mathlib.Data.Nat.Basic

theorem OG.S96b681f4a1c1e4b74773116152db324a : ∀ (n : ℕ), ∀ (G : ℕ → ℕ → ((Fin n → Bool) → Prop) → ((Fin n → Bool) → Prop) → Prop), (∀ d s A B, G d s A B ↔ (1 ≤ s ∧ ∃ i : Fin n, (∀ x, A x → x i = true) ∧ ∀ y, B y → y i = false) ∨ ∃ h u v C D, h + 1 ≤ d ∧ u + v ≤ s ∧ (((∀ x, A x ↔ C x ∨ D x) ∧ G h u C B ∧ G h v D B) ∨ ((∀ y, B y ↔ C y ∨ D y) ∧ G h u A C ∧ G h v A D))) → ∀ (A B : (Fin n → Bool) → Prop) (d s : ℕ), ∀ (x : Fin n → Bool) (r : Fin s → Fin n), (∀ z, A z ↔ z = x) → (∀ i, x (r i) = true) → (∀ y, B y → ∃ i, y (r i) = false) → 1 ≤ s → s ≤ 2^d → G d s A B := by
  intro n G spec A B d s x r sing yes hit pos upper
  induction d generalizing B s with
  | zero =>
    rw [Nat.pow_zero] at upper
    refine (spec _ _ _ _).mpr (.inl ⟨pos, r ⟨0,pos⟩, ?_, ?_⟩)
    · intro z hz
      rw [(sing z).mp hz]
      exact yes _
    · intro y hy
      obtain ⟨i,hi⟩ := hit y hy
      have ei : i = ⟨0,pos⟩ := by omega
      exact ei ▸ hi
  | succ d ih =>
    by_cases one : s = 1
    · refine (spec _ _ _ _).mpr (.inl ⟨pos, r ⟨0,pos⟩, ?_, ?_⟩)
      · intro z hz
        rw [(sing z).mp hz]
        exact yes _
      · intro y hy
        obtain ⟨i,hi⟩ := hit y hy
        have ei : i = ⟨0,pos⟩ := by omega
        exact ei ▸ hi
    rw [Nat.pow_succ] at upper
    let u := s/2
    let v := s-u
    let l := fun i : Fin u => (⟨i.val,by unfold u at *; omega⟩ : Fin s)
    let h := fun i : Fin v => (⟨u+i.val,by unfold v at *; omega⟩ : Fin s)
    let C := fun y : Fin n → Bool => B y ∧ ∃ i : Fin u, y (r (l i)) = false
    let D := fun y : Fin n → Bool => B y ∧ ∃ i : Fin v, y (r (h i)) = false
    have split (y) : B y ↔ C y ∨ D y := by
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := hit y hy
        by_cases small : i.val < u
        · exact .inl ⟨hy,⟨i.val,small⟩,hi⟩
        · let j : Fin v := ⟨i.val-u, by unfold v; omega⟩
          have eq : h j = i := by apply Fin.ext; simp only [h,j]; omega
          exact .inr ⟨hy,j, by rw [eq]; exact hi⟩
      · rintro (a|a) <;> exact a.1
    exact (spec _ _ _ _).mpr (.inr ⟨d,u,v,C,D,le_rfl,by unfold v u; omega,.inr
      ⟨split,ih C u (fun i => r (l i)) (fun i => yes _) (fun y hy => hy.2)
        (by unfold u; omega) (by unfold u; omega),
       ih D v (fun i => r (h i)) (fun i => yes _) (fun y hy => hy.2)
        (by unfold v u; omega) (by unfold v u; omega)⟩⟩)
