import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

/- The forward reader retains a single coordinate on an unflagged
   letter. On the other side the flagged step is the identity. Starting
   with the all-ones vector, the first unflagged letter c leaves e_c.
   This distinguishes the triples with at most one surviving letter.
   Two adjacent distinct surviving colours annihilate the forward state. -/
namespace KeepOne

abbrev I := Fin 3
abbrev M := I → I → ℤ
abbrev L := Option I × Bool

def unitAt (c i : I) : ℤ := if i = c then 1 else 0
def leftStep (e : L) (i j : I) : ℤ :=
  (match e.1 with
   | none => 0
   | some c => unitAt c i * unitAt c j) + if e.2 then 1 else 0

def z : I := 0
def rightStep (e : L) (i j : I) : ℤ :=
  unitAt i j - if e.2 then 0 else (1 - unitAt (e.1.getD z) i) * unitAt z j

def readout (c i j : I) : ℤ := unitAt c i * unitAt c j
def ones : I → ℤ := fun _ => 1

end KeepOne

open KeepOne

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000

theorem OG.Sbc9f3d868faeff8759fa257724080ee6 : ¬ (let I := Fin 3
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
¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),(
  fit A ![2,1,1] ![2,0,0] ∧
  fit B ![0,1,1] ![0,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → (w.length ≤ 2 ∨ (w.filter fun e => e.2 == false).length ≤ 1) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ ¬ x = 0) := by
  intro noPair
  apply noPair
  refine ⟨leftStep, rightStep, ones, ones, readout, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨ones,ones,?_,?_⟩
    · decide +kernel
    · intro c
      refine ⟨![unitAt c, fun _ => 0], ![unitAt c, fun _ => 0], ![0,0], ?_⟩
      revert c
      decide +kernel
  · refine ⟨(fun i => 1 - unitAt z i),unitAt z,?_,?_⟩
    · decide +kernel
    · intro c
      refine ⟨![fun i => unitAt c i - unitAt z i, fun _ => 0],
          ![unitAt z, fun _ => 0], ![if c = z then 0 else -1,0], ?_⟩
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
  · intro h
    exact (by decide : (1:ℤ) ≠ 0) (congrFun h 0)
