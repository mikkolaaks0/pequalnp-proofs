import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 10200000

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 3 → Fin 3 → ℤ :=
  match e with
  | (none,false) => ![![0,0,0],![0,1,0],![0,0,1]]
  | (some c,false) => (![![![1,0,0],![1,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![0,1,0],![1,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c
  | (none,true) => ![![1,0,0],![0,1,0],![0,0,1]]
  | (some c,true) => (![![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 3 → Fin 3 → ℤ :=
  match e with
  | (none,false) => ![![1,0,0],![1,1,0],![0,0,1]]
  | (some c,false) => (![![![1,0,0],![1,1,0],![0,0,1]],![![0,0,0],![0,1,0],![1,0,1]],![![-1,0,0],![0,1,0],![1,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c
  | (none,true) => ![![1,0,0],![0,1,0],![0,0,1]]
  | (some c,true) => (![![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c

theorem OG.S451dfcc8b0f0815fd38a158942bd6f59 : ¬ (let I := Fin 3
  let V := I → ℤ
  let M := I → I → ℤ
  let L := Option (Fin 3) × Bool
  let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
  ¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M), ((fit A ![2,1,1] ![0,1,0] ∧
    fit B ![0,1,1] ![0,0,0] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → (w.length ≤ 2 ∨ ((∃ e ∈ w, e.2 = true) ∧ ∃ e ∈ w, e.2 = false)) → ∀ c : Fin 3,
      ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ (¬ (x = 0)))) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0,0], ![1,0,0],
    ![![![1,0,0],![0,0,0],![0,0,0]],![![-2,1,-1],![2,-1,1],![0,0,0]],![![4,-2,0],![-4,2,0],![1,1,0]]], ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨![1,0,0], ![1,0,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,1,0],![0,0,0]],![![1,0,0],![0,0,0]],![![0,0,1],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![![1,0,0],![0,0,0]],![![1,0,0],![0,0,0]],![![1,0,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![-1,0],![-1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,-1,0], ![1,0,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0],![0,0,0]],![![-1,-1,1],![0,0,0]],![![-2,-1,1],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![![0,0,0],![0,0,0]],![![1,0,0],![0,0,0]],![![1,0,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![0,0],![-1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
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
  · intro hx
    have hz := congrFun hx 0
    exact (by decide : (1:ℤ) ≠ 0) hz
