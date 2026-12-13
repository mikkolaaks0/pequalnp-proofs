import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

theorem OG.S84834ebca2394aea371d52fb2ef1b8e6 : ∀ (p b : ℕ) (f : ℕ → ℕ), 1 < p → (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) → 2*b < p → ∀ m : ℕ, ∃ r ≤ b, ∀ i < b, (r*r+m)%p ≠ f i := by
  intro p b f big divs bound m
  have prime : Nat.Prime p := Nat.prime_def.mpr ⟨big,divs⟩
  let g := fun r : ℕ => (r*r+m)%p
  have inj : Set.InjOn g (↑(Finset.range (b+1)) : Set ℕ) := by
    intro i hi j hj eq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have step (a c : ℕ) (ac : a < c) (small : a+c < p) (e : g a = g c) : False := by
      have diff : c*c+m = a*a+m + (c-a)*(c+a) := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ac.le
        rw [Nat.add_sub_cancel_left]
        ring
      have modeq : Nat.ModEq p (a*a+m+0) (a*a+m+(c-a)*(c+a)) := by
        rw [Nat.add_zero,← diff]
        exact e
      have dv := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (a*a+m) modeq).symm
      rcases prime.dvd_mul.mp dv with h|h
      · have : p ≤ c-a := Nat.le_of_dvd (by omega) h
        omega
      · have : p ≤ c+a := Nat.le_of_dvd (by omega) h
        omega
    rcases lt_trichotomy i j with l|same|l
    · exact (step i j l (by omega) eq).elim
    · exact same
    · exact (step j i l (by omega) eq.symm).elim
  by_contra no
  have sub : (Finset.range (b+1)).image g ⊆ (Finset.range b).image f := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    by_contra h
    apply no
    exact ⟨i,by have := Finset.mem_range.mp hi; omega,fun j hj eq =>
      h (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,eq.symm⟩)⟩
  have bad := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injOn inj,Finset.card_range,Finset.card_range] at bad
  omega
