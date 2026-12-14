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
  | (none,false) => ![![1,0,0],![-1,0,2],![0,0,1]]
  | (some c,false) => (![![![1,0,0],![2,3,2],![0,0,1]],![![0,-1,2],![0,1,0],![1,1,-1]],![![1,0,0],![-1,0,2],![0,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c
  | (none,true) => ![![1,0,0],![0,1,0],![0,0,1]]
  | (some c,true) => (![![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 3 → Fin 3 → ℤ :=
  match e with
  | (none,false) => ![![1,0,0],![-1,0,-1],![0,0,1]]
  | (some c,false) => (![![![1,0,0],![-1,0,-1],![0,0,1]],![![0,-1,-1],![0,1,0],![1,1,2]],![![1,0,0],![1,2,-1],![0,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c
  | (none,true) => ![![1,0,0],![0,1,0],![0,0,1]]
  | (some c,true) => (![![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]],![![1,0,0],![0,1,0],![0,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c

theorem OG.Sd932c9d006e8c7b9c4a36c7f209f4802 : ¬ (let I := Fin 3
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
(∃ A : L → M, fit A ![2,1,0] ![2,0,0]) →
  ¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),
  fit A ![2,1,0] ![2,0,0] ∧
  fit B ![0,1,2] ![0,0,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∃ e ∈ (w.take 1 ++ w.drop 2), e.1 = none)) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  · refine ⟨0,0,0,?_,?_⟩
    · simp
    · intro c
      exact ⟨0,0,0, by simp⟩
  refine ⟨leftStep, rightStep, ![1,0,0], ![1,0,0],
    ![![![1,2,0],![1,2,0],![2,0,0]],![![1,1,-1],![1,1,-1],![2,2,2]],![![2,2,1],![1,1,0],![0,0,0]]], ?_, ?_, ?_⟩
  · refine ⟨![0,1,0], ![1,1,-2], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,1,0],![0,0,0]],![![-1,1,1],![0,0,0]],![![0,0,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![![3,3,0],![0,0,0]],![![1,1,-2],![0,0,0]],![![0,0,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![-1,0],![-1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,1,0], ![1,1,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0],![0,0,0]],![![-1,1,1],![0,0,0]],![![0,1,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![![0,0,0],![0,0,0]],![![1,1,1],![0,0,0]],![![2,2,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![0,0],![-1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · intro w few test
    match w with
    | [] => decide +kernel
    | [a] =>
      clear few test
      revert a
      decide +kernel
    | [a,b] =>
      clear test
      revert a b
      decide +kernel
    | [a,b,c] =>
      revert a b c
      decide +kernel
    | _ :: _ :: _ :: _ :: _ => simp at test
