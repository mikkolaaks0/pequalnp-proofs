import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.Basic

theorem OG.Sbf00eff2378d884dc472f24c2bcef5ef : ∀ (n r B : ℕ) (adj : Fin n → Fin n → Prop) (f : Fin n → Fin n) (v0 : Fin n) (S : Finset (Fin n)), Function.Injective f → (∀ u v : Fin n, adj u v → |(f u : ℤ) - (f v : ℤ)| ≤ (B : ℤ)) → (∀ w ∈ S, ∃ p : Fin (r + 1) → Fin n, p 0 = v0 ∧ p (Fin.last r) = w ∧ ∀ t : Fin r, p t.castSucc = p t.succ ∨ adj (p t.castSucc) (p t.succ)) → S.card ≤ 2 * r * B + 1 := by
  intro n r B adj f v S hf bw paths
  let z (x : Fin n) : ℤ := f x
  have inj : Function.Injective z := by
    intro x y he
    apply hf
    apply Fin.ext
    exact Int.ofNat_inj.mp he
  let R : ℤ := ↑(r * B)
  have incl : S.image z ⊆ Finset.Icc (z v - R) (z v + R) := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨p, h0, hr, step⟩ := paths w hw
    have walk (j : Fin (r+1)) :
        |z (p j) - z v| ≤ (↑(j.val * B) : ℤ) := by
      induction j using Fin.induction with
      | zero => simp [h0]
      | succ t ih =>
        have bound : |z (p t.castSucc) - z (p t.succ)| ≤ B := by
          rcases step t with e|e
          · simp [e]
          · exact bw _ _ e
        rw [abs_le] at ih bound ⊢
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_mul, one_mul] at ih ⊢
        omega
    have last := abs_le.mp (walk (Fin.last r))
    rw [hr, Fin.val_last] at last
    apply Finset.mem_Icc.mpr
    dsimp [R]
    omega
  have size := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ inj, Int.card_Icc] at size
  dsimp [R] at size
  rw [mul_assoc]
  omega
