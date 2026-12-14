import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases

/-!
# One pair of integer readers for all forward cuts

The update on the left uses just one term for colour 0 and none for
the other colours. The right uses one term per colour. All the deletion
coefficients h vanish. Thus the same matrices work unchanged for all
larger rank budgets, independently of the cuts.
-/
namespace ForwardUniversal

abbrev K := Fin 3
abbrev Bit := Fin 2
abbrev L := Option K × Bool
abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Fin n → Vec n

def fit (n : ℕ) (A : L → Mat n) (r p : K → ℕ) : Prop :=
  ∃ u v : Vec n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Bit → Vec n) (h : Bit → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j +
      (∑ k : Bit, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Bit, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Bit, if k.val < p c then h k * b k j else 0)

def run {n : ℕ} (A : L → Mat n) (x : Vec n) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

private def letter {n : ℕ} (T : Mat n) (u v : Vec n) (a b : K → Vec n) : L → Mat n
  | (none,false) => T
  | (none,true) => fun i j => T i j + u i * v j
  | (some c,false) => fun i j => T i j + a c i * b c j
  | (some c,true) => fun i j => T i j + a c i * b c j + u i * v j

private theorem fitted {n : ℕ} (T : Mat n) (u v : Vec n) (a b : K → Vec n)
    (r p : K → ℕ) (h : ∀ c, r c = 0 → ∀ i, a c i = 0) :
    fit n (letter T u v a b) r p := by
  refine ⟨u,v,fun _ _ => rfl,fun c => ⟨![a c,0],![b c,0],0,?_⟩⟩
  intro i j
  by_cases z : r c = 0
  · simp [letter,Fin.sum_univ_two,z,h c z]
  · have pos := Nat.pos_of_ne_zero z
    simp [letter,Fin.sum_univ_two,pos]

private def A : L → Mat 2 :=
  letter ![![1,1],![0,0]] ![3,1] ![1,1]
    ![![-1,1],0,0] ![![1,1],0,0]

private def B : L → Mat 4 :=
  letter ![![2,-2,-2,0],![2,-2,-2,0],![-3,3,3,0],![1,1,1,0]]
    ![3,4,-4,-3] ![0,2,-2,0]
    ![![1,0,0,-1],![0,1,0,-1],![0,0,1,-1]]
    ![![0,2,2,0],![0,1,0,0],![0,0,-2,0]]

private def C : K → Fin 2 → Vec 4 :=
  ![![0,![1,1,1,1]],![![-1,1,0,0],![0,1,1,1]],![![3,0,2,0],![0,2,2,2]]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
/-- Fixed witnesses, valid for every choice of cuts. -/
theorem two :
    ∃ (A : L → Mat 2) (B : L → Mat 4) (x : Vec 2) (y : Vec 4) (C : K → Fin 2 → Vec 4),
      (∀ r p : K → ℕ, 0 < r 0 → fit 2 A r p) ∧
      (∀ r p : K → ℕ, (∀ c, 0 < r c) → fit 4 B r p) ∧
      ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 →
        ∀ k : K, ((∑ i, ∑ j, C k i j * run A x w i * run B y w j) ≠ 0 ↔
          ∀ e ∈ w, e.2 = true ∨ e.1 = some k) := by
  refine ⟨A,B,![0,1],![1,2,-1,1],C,?_,?_,?_⟩
  · intro r p hr
    apply fitted
    intro c z i
    fin_cases c
    · exact (Nat.ne_of_gt hr z).elim
    · rfl
    · rfl
  · intro r p hr
    apply fitted
    exact fun c z => (Nat.ne_of_gt (hr c) z).elim
  · intro w hw hl
    match w with
    | [] => clear hw hl; decide +kernel
    | [a] => clear hw hl; revert a; decide +kernel
    | [a,b] => clear hl; revert a b; decide +kernel
    | _ :: _ :: _ :: _ => simp at hl

end ForwardUniversal
