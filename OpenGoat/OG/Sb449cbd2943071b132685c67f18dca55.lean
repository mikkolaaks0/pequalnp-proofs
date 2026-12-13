import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.Sb449cbd2943071b132685c67f18dca55 : ∀ (I J : Type) (b : I → Bool) (A : Fin 3 → I → ℤ) (B : Fin 3 → J → Bool → ℤ), ∃ (P : Fin 6 → I → ℤ) (Q : Fin 6 → J → ℤ), ∀ i j, (∑ h, A h i * B h j (b i)) = ∑ g, P g i * Q g j := by
  intro I J b A B
  let e : Fin 6 ≃ (Fin 3 ⊕ Fin 3) := Fintype.equivOfCardEq (by decide)
  let p : (Fin 3 ⊕ Fin 3) → I → ℤ :=
    Sum.elim (fun h i => if b i then A h i else 0) (fun h i => if b i then 0 else A h i)
  let q : (Fin 3 ⊕ Fin 3) → J → ℤ :=
    Sum.elim (fun h j => B h j true) (fun h j => B h j false)
  refine ⟨fun g => p (e g), fun g => q (e g), ?_⟩
  intro i j
  rw [Equiv.sum_comp e (fun g => p g i * q g j),Fintype.sum_sum_type]
  cases h : b i <;> simp [p,q,h]
