import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![1200,1200]]
  | (some c,false) => (![![![-160,-480],![400,-1200]],![![1800,1125],![1800,1575]],![![0,0],![1200,1200]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![1200,600],![0,600]]
  | (some c,true) => (![![![2000,600],![4000,600]],![![750,600],![-150,600]],![![1200,600],![0,600]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![6345000,2961000,0,0],![380700,177660,0,0],![-1988100,-927780,0,0],![-6556500,-3059700,0,0]]
  | (some c,false) => (![![![7004880,3434760,0,304560],![380700,177660,0,0],![-1988100,-927780,0,0],![-6556500,-3059700,0,0]],![![6345000,2961000,0,0],![437805,370125,0,304560],![-1988100,-927780,0,0],![-6556500,-3059700,0,0]],![![6345000,2961000,972000,0],![380700,177660,58320,0],![-1988100,-927780,0,304560],![-6556500,-3059700,-1004400,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![6345000,2961000,0,0],![380700,177660,0,0],![-1988100,-927780,0,0],![-6429600,-3207750,304560,304560]]
  | (some c,true) => (![![![7004880,3434760,0,304560],![380700,177660,0,0],![-1988100,-927780,0,0],![-6594570,-3326190,304560,228420]],![![6345000,2961000,0,0],![437805,370125,0,304560],![-1988100,-927780,0,0],![-6619950,-3849300,304560,-710640]],![![6345000,2961000,972000,0],![380700,177660,58320,0],![-1988100,-927780,0,304560],![-6429600,-3207750,-699840,304560]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem OG.Sc46edb6126ece5de2b22d24485fd8164 : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,0] ![0,0,0] ∧
  fit 4 B ![1,1,2] ![1,1,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![235,940,-30,282],![-235,-940,0,-282]],![![-705,48175,-540,2115],![-282,-31725,0,-2115]],![![-235,5640,-4500,1410],![-94,-5640,1410,-846]]], ?_, ?_, ?_⟩
  · refine ⟨![40,-40], ![30,15], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![32,160],![0,0]],![![-75,-25],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![-5,-15],![0,0]],![![-24,-15],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![1,0],![1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,0,0,30], ![4230,-4935,10152,10152], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-120,0,0,0],![0,0,0,0]],![![0,-9,0,0],![0,0,0,0]],![![0,0,30,0],![-750,-45,235,775]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![-5499,-3948,0,-2538],![0,0,0,0]],![![-6345,-21385,0,-33840],![0,0,0,0]],![![0,0,10152,10152],![0,0,-1296,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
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
