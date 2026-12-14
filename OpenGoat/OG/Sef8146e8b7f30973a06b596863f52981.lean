import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![4,4]]
  | (some c,false) => (![![![-3,0],![6,4]],![![0,0],![4,20]],![![0,0],![4,4]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![8,-8],![0,8]]
  | (some c,true) => (![![![5,-8],![2,8]],![![8,-8],![16,8]],![![8,-8],![0,8]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![756,-504,0,0],![144,-96,0,0],![108,-72,0,0],![-144,96,0,0]]
  | (some c,false) => (![![![756,-504,0,0],![144,-144,0,72],![108,-72,0,0],![-144,96,0,0]],![![324,-504,0,72],![144,-96,0,0],![108,-72,0,0],![-144,96,0,0]],![![756,-504,-882,0],![144,-96,-168,0],![108,-72,-54,72],![-144,96,168,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![756,-504,0,0],![144,-96,0,0],![108,-72,0,0],![-360,384,72,72]]
  | (some c,true) => (![![![756,-504,0,0],![144,-144,0,72],![108,-72,0,0],![-360,240,72,288]],![![756,-1080,-144,-72],![144,-96,0,0],![108,-72,0,0],![-360,384,72,72]],![![756,-504,-882,0],![144,-96,-168,0],![108,-72,-54,72],![-360,384,240,72]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem OG.Sef8146e8b7f30973a06b596863f52981 : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,0] ![1,0,0] ∧
  fit 4 B ![1,1,2] ![1,0,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![0,1,0,1],![0,1,0,1]],![![4,-18,28,12],![4,-9,0,12]],![![12,54,-188,12],![0,27,12,36]]], ?_, ?_, ?_⟩
  · refine ⟨![8,-4], ![1,-1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-3,2],![0,0]],![![0,16],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,0],![0,0]],![![0,1],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![0,0],![1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,0,0,12], ![-18,24,6,6], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,4,0,0],![0,0,0,0]],![![-24,0,0,0],![0,0,0,0]],![![0,0,12,0],![63,12,9,-12]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,-12,0,18],![0,0,0,0]],![![18,0,0,-3],![0,0,0,0]],![![0,0,6,6],![0,0,-14,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![1,0],![1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · intro w hw len
    match w with
    | [] => decide +kernel
    | [a] =>
      clear len hw
      revert a
      decide +kernel
    | [a,b] =>
      clear len
      revert a b
      decide +kernel
    | _ :: _ :: _ :: _ => simp at len
