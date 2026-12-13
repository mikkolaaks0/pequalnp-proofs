import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

theorem OG.Sc5e143ffa1dab3078a34f91704d13cf3 : ∀ (m n e : ℕ) (tag : Fin m → Fin (2 ^ n)), (∀ j k : Fin m, tag j = tag k → j.val ≤ k.val + 2 * e) → m ≤ 2 ^ n * (2 * e + 1) := by
  intro m n e tag close
  let d := 2 * e + 1
  have hd : 0 < d := Nat.succ_pos _
  let f : Fin m → Fin (2 ^ n) × Fin d :=
    fun j => (tag j, ⟨j.val % d, Nat.mod_lt _ hd⟩)
  have inj : Function.Injective f := by
    intro j k h
    have eq : tag j = tag k := congrArg Prod.fst h
    have er : j.val % d = k.val % d :=
      congrArg (fun p : Fin (2 ^ n) × Fin d => p.2.val) h
    have left := close j k eq
    have right := close k j eq.symm
    have ej := Nat.mod_add_div j.val d
    have ek := Nat.mod_add_div k.val d
    have step : ∀ a b : ℕ, a < b → d * a + d ≤ d * b := by
      intro a b hab
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left d hab
    apply Fin.ext
    have ed : d = 2 * e + 1 := rfl
    rcases lt_trichotomy (j.val / d) (k.val / d) with lt | he | gt
    · have hlt := step _ _ lt
      omega
    · rw [he] at ej
      omega
    · have hgt := step _ _ gt
      omega
  simpa [d] using Fintype.card_le_of_injective f inj
