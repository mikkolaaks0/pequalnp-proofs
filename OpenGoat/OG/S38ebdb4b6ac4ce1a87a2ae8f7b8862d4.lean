import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

-- Matrices are listed by rows. In coordinates (x,X,Y) and (E,u,i)
-- the scores are (x+X)E, x(E-u)+Yu and xi.
private def left74 (e : Option (Fin 3) × Bool) : Fin 3 → Fin 3 → ℤ :=
  match e with
  | (none,false)   => ![![0,0,0], ![0,0,0], ![0,0,1]]
  | (none,true)    => ![![1,1,0], ![0,0,0], ![0,0,1]]
  | (some c,false) => ![![![0,0,0], ![1,1,0], ![0,0,1]],
                          ![![0,0,1], ![0,0,-1], ![1,1,1]],
                          ![![1,0,0], ![0,0,0], ![0,0,1]]] c
  | (some c,true)  => ![![![1,1,0], ![1,1,0], ![0,0,1]],
                          ![![1,1,1], ![0,0,-1], ![0,0,1]],
                          ![![2,1,0], ![0,0,0], ![0,0,1]]] c

theorem OG.S38ebdb4b6ac4ce1a87a2ae8f7b8862d4 : ¬ (let I := Fin 3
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
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
¬ ∃ (A : L → M) (D : M) (u v a b : V) (t : ℤ) (x y : V) (P Q : I → Fin 2 → V),
  let B : L → M := fun (e : L) (i j : I) => D i j + (if e.1 = some 2 then a i * b j else 0) +
      (if e.2 = true then (u i + (if e.1 = some 2 then t * a i else 0)) * v j else 0)
  (∀ i : Fin 3, (∑ k : Fin 2, P 2 k i * out Q 2 (run B y [(some 0,false),(some 0,false)]) k) = 0) ∧
  (run A x [(none,false)] = 0) ∧ (∀ i : Fin 3, (∑ k : Fin 2, P 2 k i * out Q 2 (run B y [(some 0,false),(none,true)]) k) = 0) ∧
  fit A ![2,2,1] ![2,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  apply exclusion
  refine ⟨left74, ![![0,1,0],![-2,2,0],![-3,2,1]],
    ![0,1,0], ![0,1,0], ![-1,-1,0], ![-2,2,0], -1, ![1,0,0], ![1,2,1],
    ![![![1,1,0],![0,0,0]], ![![1,0,0],![0,0,1]], ![![1,0,0],![0,0,0]]],
    ![![![1,0,0],![0,0,0]], ![![1,-1,0],![0,1,0]], ![![0,0,1],![0,0,0]]],
    ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · funext i
    revert i
    decide +kernel
  · decide +kernel
  · refine ⟨![1,0,0], ![1,1,0], ?_, ?_⟩
    · decide +kernel
    · intro c
      refine ⟨(![![![0,1,0],![0,0,0]], ![![0,0,1],![1,-1,0]],
        ![![1,0,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![![1,1,0],![0,0,0]], ![![1,1,0],![0,0,1]],
        ![![1,0,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
        (![![0,0],![-1,0],![0,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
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
