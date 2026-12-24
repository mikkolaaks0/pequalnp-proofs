import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/- OpenGoat 7019b1d35640. This file handles the passage from a finite
   cell price table to a single list of the requested charges. -/
namespace PinnedCharge
open Finset

abbrev X := Fin 25 × Fin 30
abbrev T := Finset (Fin 25) × Finset (Fin 30)
abbrev D := (T → Bool) × ℕ × ℕ

def box (u : T) : Finset X := u.1.product u.2

def cell (p : X → ℕ) (x : X) : D :=
  (fun r => decide (x.1 ∈ r.1 ∧ x.2 ∈ r.2), 1, p x)

def value (A B r : T) (w : List D) (t : List T) : ℕ :=
  (w.map fun e => (e.2.1 - ([A,B,r] ++ t).countP e.1) * e.2.2).sum

def weight (p : X → ℕ) (L : List X) (u : T) : ℕ :=
  (L.map fun x => if x.1 ∈ u.1 ∧ x.2 ∈ u.2 then p x else 0).sum

theorem charges (A B r : T) (L : List X) (p : X → ℕ)
    (fresh : ∀ x ∈ L, x ∉ box A ∧ x ∉ box B ∧ x ∉ box r) (u : T) :
    value A B r (L.map (cell p)) [] = (L.map p).sum ∧
    value A B r (L.map (cell p)) [u] + weight p L u = (L.map p).sum := by
  induction L with
  | nil => simp [value, weight]
  | cons x L ih =>
    obtain ⟨e,g⟩ := ih (fun y hy => fresh y (List.mem_cons_of_mem _ hy))
    obtain ⟨a,b,c⟩ := fresh x (by simp)
    have na : ¬ (x.1 ∈ A.1 ∧ x.2 ∈ A.2) := fun q => a (mem_product.mpr q)
    have nb : ¬ (x.1 ∈ B.1 ∧ x.2 ∈ B.2) := fun q => b (mem_product.mpr q)
    have nc : ¬ (x.1 ∈ r.1 ∧ x.2 ∈ r.2) := fun q => c (mem_product.mpr q)
    simp only [weight,value] at e g ⊢
    by_cases h : x.1 ∈ u.1 ∧ x.2 ∈ u.2
    all_goals
      simp [cell, List.countP_cons, na, nb, nc, h] at e g ⊢
      omega

theorem reduction (A B r : T) (allowed : Fin 25 → Fin 30 → Prop)
    (P : T → Prop) (E : Finset X) (L : List X) (p : X → ℕ)
    (legal : ∀ x ∈ L, allowed x.1 x.2)
    (fresh : ∀ x ∈ L, x ∉ box A ∧ x ∉ box B ∧ x ∉ box r)
    (total : (L.map p).sum = 1441858)
    (tests : ∀ u, P u → 131078 ≤ weight p L u →
      ∃ y : X → ℕ, 10000000 < (∑ x ∈ E \ box u, y x) ∧
      ∀ t, P t → (∑ x ∈ box t, y x) ≤ 1000000) :
    ∃ w : List D, (∀ e ∈ w, e.2.1 = 1 ∧ ∃ i j, allowed i j ∧
        e.1 = fun t => decide (i ∈ t.1 ∧ j ∈ t.2)) ∧
      value A B r w [] = 1441858 ∧
      ∀ u, P u → value A B r w [] + 11 * value A B r w [u] ≤ 11 * value A B r w [] →
        ∃ y : X → ℕ, 10000000 < (∑ x ∈ E \ box u, y x) ∧
        ∀ t, P t → (∑ x ∈ box t, y x) ≤ 1000000 := by
  refine ⟨L.map (cell p), ?_, (charges A B r L p fresh A).1.trans total, ?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact ⟨rfl,x.1,x.2,legal x hx,rfl⟩
  · intro u pu threshold
    apply tests u pu
    obtain ⟨a,b⟩ := charges A B r L p fresh u
    omega

end PinnedCharge
