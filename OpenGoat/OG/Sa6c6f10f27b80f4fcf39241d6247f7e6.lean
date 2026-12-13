import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.Sa6c6f10f27b80f4fcf39241d6247f7e6 : ∀ n : ℕ, let V := Fin (n+1); ∀ (r : ℕ) (a : Fin r → V × V → Bool) (b : Fin r → Bool), 6 * (Finset.univ.filter (fun i => b i = false)).card ≤ r → 6 * (Finset.univ.filter (fun t : Fin r × (V × V) => a t.1 t.2 ≠ b t.1)).card ≤ r * (n+1)^2 → 2 * (r * (n+1)^2) ≤ 3 * (Finset.univ.filter (fun t : Fin r × (V × V) => a t.1 t.2 = true)).card := by
  intro n V r a b rejected error
  let T := Fin r × (V × V)
  let A := Finset.univ.filter (fun t : T => a t.1 t.2 = true)
  let B := Finset.univ.filter (fun i : Fin r => b i = false)
  let D := Finset.univ.filter (fun t : T => a t.1 t.2 ≠ b t.1)
  have size : (Finset.univ : Finset T).card = r * (n+1)^2 := by
    simp [T,V,Fintype.card_prod,pow_two]
  have sub : (Finset.univ : Finset T) ⊆ A ∪ (B.product Finset.univ ∪ D) := by
    intro t _
    by_cases h : a t.1 t.2 = true
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    cases hb : b t.1 with
    | false => exact .inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,Finset.mem_univ _⟩)
    | true => exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hb]⟩)
  have upper := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have both := Finset.card_union_le (B.product (Finset.univ : Finset (V × V))) D
  have bsize : 6 * (B.product (Finset.univ : Finset (V × V))).card ≤ r * (n+1)^2 := by
    have pc : (B.product (Finset.univ : Finset (V × V))).card = B.card * (Finset.univ : Finset (V × V)).card := Finset.card_product _ _
    rw [pc, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      ← Nat.mul_assoc,← pow_two]
    exact Nat.mul_le_mul_right _ rejected
  change 6 * D.card ≤ _ at error
  change _ ≤ 3 * A.card
  omega
