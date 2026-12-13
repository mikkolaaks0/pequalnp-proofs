import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem OG.S2bfe42692339b0bb1b891ef6171fa73f : ∀ (m : ℕ) (B : Fin m → Fin m → ℚ) (s : ℚ), let r : Fin m → ℚ := (fun i => ∑ j, B i j); let c : Fin m → ℚ := (fun j => ∑ i, B i j); let t := (∑ i, ∑ j, B i j); let d := (m : ℚ)-1; 2 ≤ m → ((∃ i j, B i j ≠ 0) ∨ s ≠ 0) → -(∑ i, ∑ j, B i j ^ 2)-(d-1)*((∑ i, r i ^ 2)+(∑ j, c j ^ 2))-t*t-d*m^2*s^2 < 0 := by
  intro m B s r c t d hm hn
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hd : 0 < d := by unfold d; linarith
  have hd' : 0 ≤ d - 1 := by unfold d; linarith
  have hrc : 0 ≤ (d-1)*((∑ i, r i ^ 2)+(∑ j, c j ^ 2)) :=
    mul_nonneg hd' (add_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg (r i))
      (Finset.sum_nonneg fun j _ => sq_nonneg (c j)))
  have ht := mul_self_nonneg t
  have row (i : Fin m) : 0 ≤ ∑ j, B i j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (B i j)
  rcases hn with ⟨i,j,hij⟩ | hs
  · have hy : 0 < ∑ j, B i j ^ 2 :=
      Finset.sum_pos' (fun k _ => sq_nonneg (B i k))
        ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hij⟩
    have hz : 0 < ∑ i, ∑ j, B i j ^ 2 :=
      Finset.sum_pos' (fun k _ => row k) ⟨i, Finset.mem_univ _, hy⟩
    have hlast : 0 ≤ d * (m : ℚ)^2 * s^2 := by positivity
    linarith
  · have hz : 0 ≤ ∑ i, ∑ j, B i j ^ 2 := Finset.sum_nonneg (fun i _ => row i)
    have hmpos : 0 < (m : ℚ) := by linarith
    have hlast : 0 < d * (m : ℚ)^2 * s^2 :=
      mul_pos (mul_pos hd (pow_pos hmpos 2)) (sq_pos_of_ne_zero hs)
    linarith
