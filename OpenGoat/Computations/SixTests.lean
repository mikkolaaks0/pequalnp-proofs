import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Six tests against an arbitrary second reader

The first reader has two integer coordinates. The second may have
any state type, with arbitrary transitions in either direction.
The score need only be linear in the first reader's final state
when the other state is fixed. Two colours on the second reader
use the same transition as an ordinary blank. The first reader's
blank switch is an outer product.

Only the words ii, jj, iD, jD, iU and jU enter the contradiction.
Here D is the kept blank and U the deleted blank.
-/

namespace SixTests

abbrev K := Fin 3
abbrev I := Fin 2
abbrev V := I → ℤ
abbrev M := I → I → ℤ
abbrev L := Option (Fin 3) × Bool

def run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x

abbrev F (c : K) : L := (some c,false)
abbrev D : L := (none,false)
abbrev U : L := (none,true)
def dot (v z : V) := ∑ i, v i * z i

private lemma jump (A : L → M) (l : Option K) (v u : V)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (z : V) :
    run A z [(l,true)] = run A z [(l,false)] + (fun i => dot v z * u i) := by
  funext i
  simp only [run,List.foldl_cons,List.foldl_nil,h,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,dot,Pi.add_apply]
  rw [mul_comm (∑ j, v j*z j)]

private theorem injective (l r x y : V) (lx : dot l x ≠ 0) (rx : dot r x = 0)
    (ry : dot r y ≠ 0) (z : V) (lz : dot l z = 0)
    (rz : dot r z = 0) : z = 0 := by
  simp only [dot,Fin.sum_univ_two] at *
  have det : l 0*r 1 - l 1*r 0 ≠ 0 := by
    intro e
    apply mul_ne_zero lx ry
    linear_combination (x 0*y 1-x 1*y 0)*e + (l 0*y 0+l 1*y 1)*rx
  funext k
  change z k = 0
  apply (mul_eq_zero.mp (show (l 0*r 1 - l 1*r 0) * z k = 0 from ?_)).resolve_left det
  fin_cases k
  · change (l 0*r 1 - l 1*r 0) * z 0 = 0
    linear_combination r 1*lz - l 1*rz
  · change (l 0*r 1 - l 1*r 0) * z 1 = 0
    linear_combination l 0*rz - r 0*lz

def side {S : Type*} (B : L → S → S) (y : S) (rev : Bool) (w : List L) :=
  (if rev then w.reverse else w).foldl (fun t l => B l t) y

def tests (i j : K) : List (List L) :=
  [[F i,F i],[F j,F j],[F i,D],[F j,D],[F i,U],[F j,U]]

def correct {S : Type*} (A : L → M) (B : L → S → S) (x : V) (y : S)
    (q : K → S → V) (rev : Bool) (i j : K) :=
  ∀ w ∈ tests i j, ∀ k : K,
    (dot (q k (side B y rev w)) (run A x w) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some k)

theorem no_pair {S : Type*} (A : L → M) (B : L → S → S) (x : V) (y : S)
    (q : K → S → V) (rev : Bool) (i j : K) (ne : i ≠ j)
    (ok : correct A B x y q rev i j)
    (bi : B (F i) = B D) (bj : B (F j) = B D)
    (u v : V) (hu : ∀ a b, A U a b = A D a b + u a * v b) : False := by
  let base := side B y rev [D,D]
  let flag := side B y rev [D,U]
  let l := q i base
  let r := q j base
  have two (c : K) (mem : c = i ∨ c = j) (bc : B (F c) = B D) (k : K) :
      dot (q k base) (run A x [F c,F c]) ≠ 0 ↔ c = k := by
    have e : base = side B y rev [F c,F c] := by cases rev <;> simp [base,side,bc]
    rw [e, ok [F c,F c] (by rcases mem with rfl | rfl <;> simp [tests])]
    simp [F]
  have first : dot l (run A x [F i,F i]) ≠ 0 := (two i (Or.inl rfl) bi i).mpr rfl
  have other : dot r (run A x [F i,F i]) = 0 := by
    by_contra ht
    exact ne ((two i (Or.inl rfl) bi j).mp ht)
  have last : dot r (run A x [F j,F j]) ≠ 0 := (two j (Or.inr rfl) bj j).mpr rfl
  have erased (c : K) (mem : c = i ∨ c = j) (bc : B (F c) = B D) : run A x [F c,D] = 0 := by
    have off (k : K) : dot (q k base) (run A x [F c,D]) = 0 := by
      have e : base = side B y rev [F c,D] := by cases rev <;> simp [base,side,bc]
      rw [e]
      by_contra hn
      have f := (ok [F c,D] (by rcases mem with rfl | rfl <;> simp [tests]) k).mp hn D (by simp)
      simp at f
    exact injective l r _ _ first other last _ (off i) (off j)
  have hit (c : K) (mem : c = i ∨ c = j) (bc : B (F c) = B D) (k : K) :
      dot v (run A x [F c]) * dot (q k flag) u ≠ 0 ↔ c = k := by
    have e : flag = side B y rev [F c,U] := by cases rev <;> simp [flag,side,bc]
    have a : run A x [F c,U] = (fun t => dot v (run A x [F c]) * u t) := by
      have g := jump A none v u hu (run A x [F c])
      change run A x [F c,U] = run A x [F c,D] + _ at g
      rw [g, erased c mem bc, zero_add]
    have id : dot (q k flag) (run A x [F c,U]) =
        dot v (run A x [F c]) * dot (q k flag) u := by
      rw [a]
      simp only [dot,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [← id, e, ok [F c,U] (by rcases mem with rfl | rfl <;> simp [tests])]
    simp [F,U]
  have si := (mul_ne_zero_iff.mp ((hit i (Or.inl rfl) bi i).mpr rfl)).1
  have sj := (mul_ne_zero_iff.mp ((hit j (Or.inr rfl) bj j).mpr rfl)).2
  exact ne ((hit i (Or.inl rfl) bi j).mp (mul_ne_zero si sj))

end SixTests
