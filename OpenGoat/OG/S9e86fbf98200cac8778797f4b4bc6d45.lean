import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

theorem OG.S9e86fbf98200cac8778797f4b4bc6d45 : ∀ A B : Fin 4 → Fin 4 → ℕ, (∀ i j, (∑ k, A k i * B k j) = if i = j ∨ (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j < 2) then 1 else 0) → (∀ k, A k k * B k k = 1) → ((A 0 3 = 0 ∧ B 3 0 = 0) ↔ (A 0 1 = 0 ∧ B 3 1 = 0)) := by
  intro A B cover norm
  have units {a b : ℕ} (h : a*b = 1) : a = 1 ∧ b = 1 := by
    have ap : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
    have bp : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
    have u := Nat.le_mul_of_pos_right a bp
    have v := Nat.le_mul_of_pos_left b ap
    omega
  have ha (k) : A k k = 1 := (units (norm k)).1
  have hb (k) : B k k = 1 := (units (norm k)).2
  have empty (i j k : Fin 4) (off : ¬ (i = j ∨ (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j < 2))) :
      A k i * B k j = 0 := by
    have cap := Finset.single_le_sum (s := Finset.univ) (f := fun z => A z i * B z j)
      (fun z _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [cover,ite_eq_right off] at cap
    exact Nat.eq_zero_of_le_zero cap
  have b20 : B 2 0 = 0 := by simpa [ha] using empty 2 0 2 (by decide)
  have b21 : B 2 1 = 0 := by simpa [ha] using empty 2 1 2 (by decide)
  have b01 : B 0 1 = 0 := by simpa [ha] using empty 0 1 0 (by decide)
  have a31 : A 3 1 = 0 := by simpa [hb] using empty 1 3 3 (by decide)
  have e10 := cover 1 0
  have e30 := cover 3 0
  have e31 := cover 3 1
  simp [Fin.sum_univ_succ,ha,hb,b20,b21,b01,a31] at e10 e30 e31
  constructor
  · rintro ⟨p,q⟩
    rw [p,q] at e30
    have h : A 1 3 * B 1 0 = 1 := by omega
    obtain ⟨u,v⟩ := units h
    omega
  · rintro ⟨p,q⟩
    have u : A 1 3 = 1 := by omega
    have v : B 1 0 = 1 := by omega
    rw [u,v] at e30
    omega
