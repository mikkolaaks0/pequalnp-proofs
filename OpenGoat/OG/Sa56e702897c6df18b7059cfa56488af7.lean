import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OG.Sa56e702897c6df18b7059cfa56488af7 : ∀ (n s t : ℕ) (p : Fin n → Fin s) (q : Fin n → Fin t) (L : Fin n → Fin n → Fin t → ℤ) (R : Fin n → Fin n → Fin s → ℤ) (z : Fin n → ℤ), let M := fun i j => ∑ c, z c * (L c i (q j) * R c j (p i)); ((∀ c d i v, L c i v = L d i v) ∨ (∀ c d j u, R c j u = R d j u)) → ∃ (f : Fin n → Fin t → ℤ) (g : Fin n → Fin s → ℤ), ∀ i j, M i j = f i (q j) * g j (p i) := by
  intro n s t p q L R z M side
  rcases side with hl|hr
  · refine ⟨fun i v => L i i v,fun j u => ∑ c, z c * R c j u,?_⟩
    intro i j
    unfold M
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [hl c i i (q j),mul_left_comm]
  · refine ⟨fun i v => ∑ c, z c * L c i v,fun j u => R j j u,?_⟩
    intro i j
    unfold M
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [hr c j j (p i),mul_assoc]
