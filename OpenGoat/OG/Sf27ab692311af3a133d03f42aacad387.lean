import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

import Mathlib.Algebra.BigOperators.Fin

/- A single certificate for a family of scans in opposite directions.
   On the left only the first colour needs an edit. On the right each
   colour needs one. Unused slots and all flag coefficients are zero. -/
namespace OneEdit

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ
abbrev W (n : ℕ) := Fin n → ℤ

def fit := fun (n : ℕ) (A : L → Mat n) (r p : Fin 3 → ℕ) =>
  ∃ u v : W n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → W n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
def run {n : ℕ} (A : L → Mat n) (x : W n) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem pad {n : ℕ} {A : L → Mat n} (r p : K → ℕ)
    (u v : W n) (a b : K → W n)
    (free : ∀ i j, A (none,true) i j = A (none,false) i j + u i * v j)
    (step : ∀ c i j, A (some c,false) i j = A (none,false) i j + a c i * b c j ∧
                     A (some c,true) i j = A (some c,false) i j + u i * v j)
    (slots : ∀ c, 0 < r c ∨ ∀ i, a c i = 0) : fit n A r p := by
  refine ⟨u,v,free,?_⟩
  intro c
  refine ⟨![a c,0], ![b c,0], fun _ => 0, ?_⟩
  intro i j
  constructor
  · rw [Fin.sum_univ_two]
    have z : ((![a c,0] : Fin 2 → W n) 1) i = 0 := rfl
    rw [z, zero_mul, ite_self, add_zero]
    change A (some c,false) i j = A (none,false) i j +
      (if 0 < r c then a c i * b c j else 0)
    by_cases h : 0 < r c
    · rw [ite_eq_left h]
      exact (step c i j).1
    · rw [ite_eq_right h, (step c i j).1, (slots c).resolve_left h i, zero_mul]
  · simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero]
    exact (step c i j).2

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
private def leftStep (e : Option (Fin 3) × Bool) : Fin 2 → Fin 2 → ℤ :=
  match e with
  | (none,false) => ![![0,1],![1,0]]
  | (some c,false) => (![![![0,-2],![1,0]],![![0,1],![1,0]],![![0,1],![1,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c
  | (none,true) => ![![2,1],![1,0]]
  | (some c,true) => (![![![2,-2],![1,0]],![![2,1],![1,0]],![![2,1],![1,0]]] : Fin 3 → Fin 2 → Fin 2 → ℤ) c

private def rightStep (e : Option (Fin 3) × Bool) : Fin 4 → Fin 4 → ℤ :=
  match e with
  | (none,false) => ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![3,1,0,-4]]
  | (some c,false) => (![![![1,0,0,0],![0,0,0,0],![0,0,0,0],![3,1,0,-4]],![![0,0,0,0],![0,1,0,0],![0,0,0,0],![3,1,0,-4]],![![0,0,0,0],![0,0,0,0],![0,0,1,0],![3,1,0,-4]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c
  | (none,true) => ![![1,0,1,-1],![2,0,2,-2],![1,0,1,-1],![0,1,-3,-1]]
  | (some c,true) => (![![![2,0,1,-1],![2,0,2,-2],![1,0,1,-1],![0,1,-3,-1]],![![1,0,1,-1],![2,1,2,-2],![1,0,1,-1],![0,1,-3,-1]],![![1,0,1,-1],![2,0,2,-2],![1,0,2,-1],![0,1,-3,-1]]] : Fin 3 → Fin 4 → Fin 4 → ℤ) c

theorem universal :
    ∃ (A : L → Mat 2) (B : L → Mat 4) (x : W 2) (y : W 4) (C : K → Fin 2 → W 4),
      (∀ r p : K → ℕ, 0 < r 0 → fit 2 A r p) ∧
      (∀ s t : K → ℕ, (∀ c, 0 < s c) → fit 4 B s t) ∧
      ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 →
        ∀ k : K, ((∑ i, ∑ j, C k i j * run A x w i * run B y w.reverse j) ≠ 0 ↔
          ∀ e ∈ w, e.2 = true ∨ e.1 = some k) := by
  refine ⟨leftStep, rightStep, ![1,0], ![1,1,1,1],
    ![![![-2,0,0,0],![1,0,0,0]],![![0,1,0,0],![0,1,0,1]],![![0,0,1,0],![0,0,1,0]]], ?_, ?_, ?_⟩
  · intro r p h
    apply pad r p ![2,0] ![1,0] ![![1,0],![0,0],![0,0]] ![![0,-3],![0,0],![0,0]]
    · decide +kernel
    · decide +kernel
    · intro c
      by_cases e : c = 0
      · left; rw [e]; exact h
      · right
        revert c
        decide +kernel
  · intro s t h
    apply pad s t ![1,2,1,-3] ![1,0,1,-1]
      ![![1,0,0,0],![0,1,0,0],![0,0,1,0]]
      ![![1,0,0,0],![0,1,0,0],![0,0,1,0]]
    · decide +kernel
    · decide +kernel
    · exact fun c => Or.inl (h c)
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

end OneEdit

theorem OG.Sf27ab692311af3a133d03f42aacad387 : ¬ (let V := fun n : ℕ => Fin n → ℤ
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
  fit 4 B ![1,1,2] ![1,0,1] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro exclusion
  obtain ⟨A,B,x,y,C,hA,hB,ok⟩ := OneEdit.universal
  exact exclusion ⟨A,B,x,y,C,hA ![1,1,0] ![1,0,0] (by decide),
    hB ![1,1,2] ![1,0,1] (by decide),ok⟩
