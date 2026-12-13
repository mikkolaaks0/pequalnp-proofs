import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

theorem OG.S752edada5f49fb0a9bb875b3a7bb372f : ¬ (let C := Fin 4
let V := Fin 5 → ℤ
let e : V := fun i => if i = 0 then 1 else 0
let f : C → C := ![0,1,2,3]
let g : C → C := ![0,1,0,0]
let h : C → C := ![0,0,2,0]
let j : C → C := ![0,0,0,3]
let dot := fun (p x : V) => ∑ i : Fin 5, p i * x i
let scan := fun (a b : C → C) (v : C → V) (w : List C) =>
  w.foldl (fun x l i => x i - (if i = Fin.succ (b l) then dot (v (a l)) x else 0)) e
¬ ∃ (u v : C → V) (B : Fin 5 → V) (P Q : Fin 3 → V),
  ∀ w : List C, w.count 0 ≤ 1 → w.length ≤ 2 → ∀ t : Fin 3,
    let x := scan f g u w
    let y := scan h j v w
    let common := ∑ i : Fin 5, x i * dot (B i) y
    (common + dot (P t) x * dot (Q t) y ≠ 0 ↔ ∀ l ∈ w, l = t.succ)) := by
  intro exclusion
  apply exclusion
  -- On reachable states x = (1,a,b,0,0), y = (1,c,0,0,d), the three
  -- scores are (a-1)(1-d), c+d-1, and (a+b-1)(c-1).
  refine ⟨![![-1,1,0,0,0], ![-1,0,1,0,0], ![-1,1,0,0,0], ![0,0,-1,0,0]],
    ![![-1,1,0,0,1], ![0,0,0,0,0], ![0,0,0,0,0], ![0,0,0,0,0]],
    fun _ _ => 0,
    ![![-1,1,0,0,0], ![1,0,0,0,0], ![-1,1,1,0,0]],
    ![![1,0,0,0,-1], ![-1,1,0,0,1], ![-1,1,0,0,0]], ?_⟩
  intro w _ hw
  match w with
  | [] => decide +kernel
  | [a] =>
    clear hw
    revert a
    decide +kernel
  | [a,b] =>
    clear hw
    revert a b
    decide +kernel
  | _ :: _ :: _ :: _ => simp at hw
