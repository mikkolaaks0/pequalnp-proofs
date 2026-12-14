import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![2016,2016]]
  | (some c,false) => (![![![84,126],![168,-756]],![![1512,756],![-1008,504]],![![0,0],![2016,2016]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![432,108],![0,1512]]
  | (some c,true) => (![![![354,-9],![-1092,-126]],![![2592,1188],![-6048,-1512]],![![432,108],![0,1512]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![-11760,80262,0,0],![-110880,756756,0,0],![-16800,114660,0,0],![-70560,481572,0,0]]
  | (some c,false) => (![![![-11760,80262,0,0],![-110880,-206388,0,226800],![-16800,114660,0,0],![-70560,481572,0,0]],![![-82320,-401310,0,226800],![-110880,756756,0,0],![-16800,114660,0,0],![-70560,481572,0,0]],![![-11760,80262,-249480,0],![-110880,756756,-2352240,0],![-16800,114660,-129600,226800],![-70560,481572,-1496880,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![-11760,80262,0,0],![-110880,756756,0,0],![-16800,114660,0,0],![-35280,1203930,226800,226800]]
  | (some c,true) => (![![![-11760,80262,0,0],![-110880,-206388,0,226800],![-16800,114660,0,0],![-35280,481572,226800,396900]],![![-11760,1043406,453600,680400],![-110880,756756,0,0],![-16800,114660,0,0],![-35280,1203930,226800,226800]],![![-11760,80262,-249480,0],![-110880,756756,-2352240,0],![-16800,114660,-129600,226800],![-35280,1203930,-1270080,226800]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem OG.Sc84bf400778f28a9d38fa0a6f3ea727d : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 4 B ![1,1,2] ![1,0,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![4620,-7070,30492,7700],![6930,-385,0,-550]],![![-420,-70,-2772,420],![-150,35,0,-30]],![![420,70,-756,420],![630,-35,420,-150]]], ?_, ?_, ?_⟩
  · refine ⟨![27,-126], ![16,4], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-14,308],![0,0]],![![63,-126],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![-6,-9],![0,0]],![![24,12],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![1,0],![1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,0,0,42], ![840,17199,5400,5400], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,56,0,0],![0,0,0,0]],![![84,0,0,0],![0,0,0,0]],![![0,0,42,0],![7,66,10,42]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,-17199,0,4050],![0,0,0,0]],![![-840,-5733,0,2700],![0,0,0,0]],![![0,0,5400,5400],![0,0,-35640,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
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
