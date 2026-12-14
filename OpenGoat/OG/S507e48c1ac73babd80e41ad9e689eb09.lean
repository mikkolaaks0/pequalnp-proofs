import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,1],![1,0]]
  | (some c,false) => (![![![0,-2],![1,0]],![![0,1],![1,0]],![![0,1],![1,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![2,1],![1,0]]
  | (some c,true) => (![![![2,-2],![1,0]],![![2,1],![1,0]],![![2,1],![1,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![3,1,0,-4]]
  | (some c,false) => (![![![1,0,0,0],![0,0,0,0],![0,0,0,0],![3,1,0,-4]],![![0,0,0,0],![0,1,0,0],![0,0,0,0],![3,1,0,-4]],![![0,0,0,0],![0,0,0,0],![0,0,1,0],![3,1,0,-4]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![1,0,1,-1],![2,0,2,-2],![1,0,1,-1],![0,1,-3,-1]]
  | (some c,true) => (![![![2,0,1,-1],![2,0,2,-2],![1,0,1,-1],![0,1,-3,-1]],![![1,0,1,-1],![2,1,2,-2],![1,0,1,-1],![0,1,-3,-1]],![![1,0,1,-1],![2,0,2,-2],![1,0,2,-1],![0,1,-3,-1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

set_option synthInstance.maxSize 4096 in
theorem OG.S507e48c1ac73babd80e41ad9e689eb09 : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  x 0 * (∑ j : Fin 2, A (none,false) 1 j * x j) ≠ x 1 * (∑ j : Fin 2, A (none,false) 0 j * x j) ∧
  fit 2 A ![1,0,0] ![1,0,0] ∧
  fit 4 B ![1,2,2] ![0,2,1] ∧
  ∀ w : List L, (∀ e ∈ w, e.1 ≠ some 0) → (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![1,1,1,1],
    ![![![-2,0,0,0],![1,0,0,0]],![![0,1,0,0],![0,1,0,1]],![![0,0,1,0],![0,0,1,0]]], ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · refine ⟨![2,0], ![1,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,0],![0,0]],![![0,0],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![0,-3],![0,0]],![![0,0],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![0,0],![0,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![1,2,1,-3], ![1,0,1,-1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,0,0,0],![0,0,0,0]],![![0,1,0,0],![0,0,0,1]],![![0,0,1,0],![0,0,0,1]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![1,0,0,0],![0,0,0,0]],![![0,1,0,0],![0,0,0,0]],![![0,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![0,0],![0,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · intro w noRed hw len
    match w with
    | [] => decide +kernel
    | [a] =>
      have ha := noRed a (by simp)
      clear len hw noRed
      revert a
      decide +kernel
    | [a,b] =>
      have ha := noRed a (by simp)
      have hb := noRed b (by simp)
      clear len noRed
      revert a b
      decide +kernel
    | _ :: _ :: _ :: _ => simp at len
