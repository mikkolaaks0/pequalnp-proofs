import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4096

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![0,1]]
  | (some c,false) => (![![![1,0],![0,1]],![![1,0],![-1,1]],![![0,0],![-1,1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![1,0],![0,1]]
  | (some c,true) => (![![![1,0],![0,1]],![![1,0],![0,1]],![![1,0],![0,1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![1,0,-1,-1],![0,1,0,0],![0,0,1,0],![0,0,0,1]]
  | (some c,false) => (![![![0,-1,-1,-1],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,1,1],![0,0,1,0],![0,0,-1,0]],![![1,0,0,0],![0,1,0,0],![0,0,2,1],![0,0,-1,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]
  | (some c,true) => (![![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]],![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem OG.S2c6f8d6acfa1c757d161233a0bf0781a : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,1] ![1,0,0] ∧
  fit 4 B ![1,1,1] ![1,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
    (w.length ≤ 2 ∨ ((none,true) ∈ w)) → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![0,0,0,1],![0,0,0,0]],![![1,1,0,1],![0,0,0,0]],![![1,0,0,1],![1,0,1,1]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![1,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,0],![0,0]],![![1,-1],![0,0]],![![0,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,0],![0,0]],![![1,0],![0,0]],![![1,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![-1,0],![-1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![1,0,0,0], ![0,0,1,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,0,0,0],![0,0,0,0]],![![1,1,0,-1],![0,0,0,0]],![![1,0,1,-1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![-1,-1,0,0],![0,0,0,0]],![![0,0,1,1],![0,0,0,0]],![![0,0,1,1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![-1,0],![-1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · intro w few len count
    match w with
    | [] => decide +kernel
    | [a] =>
      clear few len count
      revert a
      decide +kernel
    | [a,b] =>
      clear len count
      revert a b
      decide +kernel
    | [a,b,c] =>
      clear len
      revert a b c
      decide +kernel
    | _ :: _ :: _ :: _ :: _ => simp at len
