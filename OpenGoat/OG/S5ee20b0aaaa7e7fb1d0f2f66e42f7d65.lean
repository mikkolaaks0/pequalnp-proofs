import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,0],![27,27]]
  | (some c,false) => (![![![-378,0],![54,27]],![![30,-70],![30,20]],![![0,0],![27,27]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![-108,-252],![0,-36]]
  | (some c,true) => (![![![-486,-252],![27,-36]],![![-48,-252],![6,-36]],![![-108,-252],![0,-36]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![-32760,12012,0,0],![2751840,-1009008,0,0],![2981160,-1093092,0,0],![-114660,42042,0,0]]
  | (some c,false) => (![![![-835380,-30030,0,504504],![2751840,-1009008,0,0],![2981160,-1093092,0,0],![-114660,42042,0,0]],![![-32760,12012,0,0],![1681680,-952952,0,504504],![2981160,-1093092,0,0],![-114660,42042,0,0]],![![-32760,12012,5544,0],![2751840,-1009008,-465696,0],![2981160,-1093092,0,504504],![-114660,42042,19404,0]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![-32760,12012,0,0],![2751840,-1009008,0,0],![2981160,-1093092,0,0],![-515970,77077,504504,504504]]
  | (some c,true) => (![![![-835380,-30030,0,504504],![2751840,-1009008,0,0],![2981160,-1093092,0,0],![2293200,224224,504504,-1261260]],![![-32760,12012,0,0],![1681680,-952952,0,504504],![2981160,-1093092,0,0],![-248430,63063,504504,378378]],![![-32760,12012,5544,0],![2751840,-1009008,-465696,0],![2981160,-1093092,0,504504],![-515970,77077,523908,504504]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem OG.S5ee20b0aaaa7e7fb1d0f2f66e42f7d65 : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 4 B ![1,1,2] ![1,1,1] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨leftStep, rightStep, ![1,0], ![0,0,0,1],
    ![![![1092,26,3,312],![5460,-26,0,-2184]],![![3276,52,63,312],![22932,182,0,-2184]],![![1092,182,-121,364],![7644,-182,364,2912]]], ?_, ?_, ?_⟩
  · refine ⟨![-36,-9], ![3,7], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-126,9],![0,0]],![![10,1],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![![3,0],![0,0]],![![3,-7],![0,0]],![![0,0],![0,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c,
        (![![0,0],![1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
      revert c
      decide +kernel
  · refine ⟨![0,0,0,7], ![-57330,5005,72072,72072], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![-2,0,0,0],![0,0,0,0]],![![0,-28,0,0],![0,0,0,0]],![![0,0,7,0],![2,-168,-182,7]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
        (![![![401310,21021,0,-252252],![0,0,0,0]],![![38220,-2002,0,-18018],![0,0,0,0]],![![0,0,72072,72072],![0,0,2772,0]]] : Fin 3 → Fin 2 → Fin 4 → ℤ) c,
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
