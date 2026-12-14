import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![90,90]]
  | (some c,false) => (![![![-60,-12],![30,78]],![![60,120],![60,30]],![![0,0],![90,90]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![-180,-90],![0,45]]
  | (some c,true) => (![![![-90,-72],![15,48]],![![-120,30],![-30,-15]],![![-180,-90],![0,45]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![-13500,-4800,0,0],![20250,7200,0,0],![-5400,-1920,0,0],![-2250,-800,0,0]]
  | (some c,false) => (![![![-17550,-3840,0,1800],![20250,7200,0,0],![-5400,-1920,0,0],![-2250,-800,0,0]],![![-13500,-4800,0,0],![20250,9600,0,1800],![-5400,-1920,0,0],![-2250,-800,0,0]],![![-13500,-4800,-36000,0],![20250,7200,54000,0],![-5400,-1920,-12600,1800],![-2250,-800,-6000,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![-13500,-4800,0,0],![20250,7200,0,0],![-5400,-1920,0,0],![-5625,-1600,1800,1800]]
  | (some c,true) => (![![![-13500,-2880,-2160,-360],![20250,7200,0,0],![-5400,-1920,0,0],![-5625,-1600,1800,1800]],![![-13500,-4800,0,0],![20250,9600,0,1800],![-5400,-1920,0,0],![-5625,-800,1800,2400]],![![-13500,-4800,-36000,0],![20250,7200,54000,0],![-5400,-1920,-12600,1800],![-5625,-1600,-4200,1800]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem OG.S77b20c96396dfcb6a320f48576c02c83 : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 4 B ![1,1,2] ![0,1,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![-1,-8,-40,18],![6,8,0,36]],![![15,-16,-120,18],![30,24,0,36]],![![15,-24,-155,30],![30,24,30,-36]]], ?_, ?_, ?_⟩
  · refine ⟨![-30,-15], ![6,3], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![12,12],![0,0]],![![10,-5],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![-5,-1],![0,0]],![![6,12],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![1,0],![0,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,0,0,5], ![-675,-160,360,360], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-6,0,0,0],![0,0,0,0]],![![0,15,0,0],![0,0,0,0]],![![0,0,5,0],![30,-45,12,5]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![675,-160,0,-300],![0,0,0,0]],![![0,160,0,120],![0,0,0,0]],![![0,0,360,360],![0,0,-1200,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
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
