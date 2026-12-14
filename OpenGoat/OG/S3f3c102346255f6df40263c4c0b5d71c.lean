import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![0,0]]
  | (some c,false) => (![![![1,0],![1,0]],![![0,0],![1,-1]],![![0,0],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![-3,1],![0,0]]
  | (some c,true) => (![![![-2,1],![1,0]],![![-3,1],![1,-1]],![![-3,1],![1,-1]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![0,1,-1,1],![-1,1,1,0],![-1,0,1,0],![1,-1,0,0]]
  | (some c,false) => (![![![0,1,-1,1],![-1,1,1,0],![-1,0,1,0],![1,-1,0,0]],![![0,2,-2,0],![-1,0,2,1],![-1,0,1,0],![1,-1,0,0]],![![0,0,-1,0],![-1,1,1,0],![-1,1,1,1],![1,-1,0,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]]
  | (some c,true) => (![![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]],![![0,2,-3,-2],![-1,0,2,1],![-1,0,1,0],![1,-1,1,2]],![![0,0,-1,0],![-1,1,1,0],![-1,0,1,0],![1,0,0,1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

/- The kept blank acts by the zero matrix. This part of the proof
   works for inputs of any length, with any number of blanks. -/
private theorem afterBlank (x : Fin 2 → ℤ) (w : List (Option (Fin 3) × Bool))
    (h : (none,false) ∈ w) :
    w.foldl (fun t e i => ∑ j, leftStep e i j * t j) x = 0 := by
  let step := fun (t : Fin 2 → ℤ) (e : Option (Fin 3) × Bool) (i : Fin 2) =>
    ∑ j, leftStep e i j * t j
  have stop : ∀ i j, leftStep (none,false) i j = 0 := by decide +kernel
  have dead (t : Fin 2 → ℤ) : step t (none,false) = 0 := by
    funext i
    simp [step, stop]
  have zero (e : Option (Fin 3) × Bool) : step 0 e = 0 := by
    funext i
    simp [step]
  have tail (l : List (Option (Fin 3) × Bool)) : l.foldl step 0 = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, zero, ih]
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp h
  change (p ++ (none,false) :: q).foldl step x = 0
  rw [List.foldl_append, List.foldl_cons, dead, tail]

theorem OG.S3f3c102346255f6df40263c4c0b5d71c : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,1] ![1,1,0] ∧
  fit 4 B ![1,1,1] ![1,1,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
    (w.length ≤ 2 ∨ ((none,false) ∈ w)) → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![1,0,1,2],![0,0,0,0]],![![1,1,0,1],![-1,-1,0,-1]],![![1,0,2,2],![-1,0,-2,-2]]], ?_, ?_, ?_⟩
  · refine ⟨![1,0], ![-3,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![1,1],![0,0]],![![0,1],![0,0]],![![0,1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![1,0],![0,0]],![![1,-1],![0,0]],![![1,-1],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![0,0],![0,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![-1,0,0,1], ![0,1,0,1], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,0,0,0],![0,0,0,0]],![![-1,1,0,0],![0,0,0,0]],![![-1,0,1,0],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![0,0,0,1],![0,0,0,0]],![![0,-1,1,1],![0,0,0,0]],![![0,1,0,1],![0,0,0,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![0,0],![1,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · intro w hw _length test
    rcases test with len | blank
    · match w with
      | [] => decide +kernel
      | [a] =>
        clear len hw _length
        revert a
        decide +kernel
      | [a,b] =>
        clear len _length
        revert a b
        decide +kernel
      | _ :: _ :: _ :: _ => simp at len
    · intro c
      have dead := afterBlank ![1,0] w blank
      apply iff_of_false
      · simp [dead]
      · intro hh
        have hm := hh (none,false) blank
        simp at hm
