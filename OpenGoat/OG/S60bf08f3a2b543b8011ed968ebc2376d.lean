import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

theorem OG.S60bf08f3a2b543b8011ed968ebc2376d : ∀ (n k c d : ℕ) (B : Finset (Fin n)), B.card * d ≤ n * c → (Finset.univ.filter (fun t : Fin k → Fin n ↦ ∀ j : Fin k, t j ∈ B)).card * d ^ k ≤ n ^ k * c ^ k := by
  intro n k c d B cap
  let S := Finset.univ.filter fun t : Fin k → Fin n => ∀ j, t j ∈ B
  let F : ↥S → (Fin k → ↥B) := fun t j =>
    ⟨t.val j, (Finset.mem_filter.mp t.property).2 j⟩
  have inj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun he j)
  have size : S.card ≤ B.card ^ k := by
    simpa [Fintype.card_pi_const] using Fintype.card_le_of_injective F inj
  calc
    S.card * d^k ≤ B.card ^ k * d^k := Nat.mul_le_mul_right _ size
    _ ≤ n^k * c^k := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left cap k
