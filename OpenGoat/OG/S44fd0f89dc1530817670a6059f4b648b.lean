import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic

/- This particular exclusion places the initial vector condition
   inside the premise of each word test. An out-of-case vector
   suffices here. This leaves the unguarded parent question open. -/
theorem OG.S44fd0f89dc1530817670a6059f4b648b : ¬ (let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (A : L → M 2) (B : L → M 4) (x : V 2) (y : V 4) (C : Fin 3 → Fin 2 → Fin 4 → ℤ),
  fit 2 A ![2,1,0] ![2,1,0] ∧
  fit 4 B ![0,1,2] ![0,0,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → (x 0 = 0 ∧ x 1 = 0) → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro h
  apply h
  refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ => 1, fun _ => 0, fun _ _ _ => 0, ?_, ?_, ?_⟩
  · refine ⟨0, 0, by simp, ?_⟩
    intro c
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp⟩
  · refine ⟨0, 0, by simp, ?_⟩
    intro c
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp⟩
  · intro w hw hl guard
    simp at guard
