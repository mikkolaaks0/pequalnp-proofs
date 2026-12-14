import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![126,126]]
  | (some c,false) => (![![![-168,84],![-84,231]],![![42,0],![84,126]],![![0,0],![126,126]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![504,-504],![0,252]]
  | (some c,true) => (![![![1512,-1008],![-504,504]],![![546,-504],![-42,252]],![![504,-504],![0,252]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![-324,540,0,0],![-1440,2400,0,0],![144,-240,0,0],![-48,80,0,0]]
  | (some c,false) => (![![![-252,540,0,720],![-1440,2400,0,0],![144,-240,0,0],![-48,80,0,0]],![![-324,540,0,0],![-1344,2360,0,720],![144,-240,0,0],![-48,80,0,0]],![![-324,540,3240,0],![-1440,2400,14400,0],![144,-240,-720,720],![-48,80,480,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![-324,540,0,0],![-1440,2400,0,0],![144,-240,0,0],![48,40,720,720]]
  | (some c,true) => (![![![-252,540,0,720],![-1440,2400,0,0],![144,-240,0,0],![-48,40,720,-240]],![![-324,540,0,0],![-1344,2360,0,720],![144,-240,0,0],![96,20,720,1080]],![![-324,540,3240,0],![-1440,2400,14400,0],![144,-240,-720,720],![48,40,1200,720]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem OG.Sc2c5ebd1c5b5ece88311b7cfb8aec4da : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,0] ![1,1,0] ∧
  fit 4 B ![1,1,2] ![1,1,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![-28,6,6,18],![8,-3,0,36]],![![160,-51,-240,90],![-320,66,0,180]],![![4,-6,-51,9],![-8,3,9,-9]]], ?_, ?_, ?_⟩
  · refine ⟨![84,-21], ![6,-6], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-12,-15],![0,0]],![![7,-7],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![14,-7],![0,0]],![![6,0],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![1,0],![0,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,0,0,4], ![24,-10,180,180], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-3,0,0,0],![0,0,0,0]],![![0,8,0,0],![0,0,0,0]],![![0,0,4,0],![27,120,-12,4]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![-24,0,0,-240],![0,0,0,0]],![![12,-5,0,90],![0,0,0,0]],![![0,0,180,180],![0,0,120,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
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
