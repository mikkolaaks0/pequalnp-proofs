import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

/- A diagnostic for OpenGoat a10b98f70ca6.

   The seven height rows and the two pair totals do admit a solution.
   Even the individual triangle height constraints are satisfiable.
   Thus an argument based just on this projection cannot prove the
   desired contradiction. The five-triangle sum constraints at each
   edge are additional information. Vertices below are numbered 0 to 6. -/
namespace DivisorExample
open Finset
abbrev V := Fin 7
abbrev Pair := ℤ × ℤ
def H (e : Pair) : ℤ := e.1 + e.2
def K (e : Pair) : ℤ := 4/e.1 - 32/e.2
def D (e : Pair) : ℤ := 2/e.1 - 64/e.2

def single : V → Pair :=
  ![(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(-2,2)]
def edge : V → V → Pair :=
  ![![(0,0),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1)],
    ![(1,-1),(0,0),(-2,-16),(4,-4),(4,-4),(1,8),(1,8)],
    ![(1,-1),(-2,-16),(0,0),(4,-4),(4,-4),(1,8),(1,8)],
    ![(1,-1),(4,-4),(4,-4),(0,0),(-4,16),(2,-8),(-4,-2)],
    ![(1,-1),(4,-4),(4,-4),(-4,16),(0,0),(-4,-2),(-4,-2)],
    ![(1,-1),(1,8),(1,8),(2,-8),(-4,-2),(0,0),(-4,-2)],
    ![(1,-1),(1,8),(1,8),(-4,-2),(-4,-2),(-4,-2),(0,0)]]

def upper (p : V → V → Pair) (f : Pair → ℤ) :=
  ∑ i : V, ∑ j : V, if i < j then f (p i j) else 0

def zs : List ℤ := [1,-1,2,-2,4,-4,8,-8]
def height (p : V → V → Pair) (s : V → Pair) (i j k : V) :=
  H (p i j)+H (p i k)+H (p j k) - H (s i) - H (s j) - H (s k)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1500000 in
theorem feasible :
    ∃ (s : V → Pair) (p : V → V → Pair),
    (∀ i, ((s i).1 = 1 ∨ (s i).1 = -2) ∧ (s i).2 ∣ 64 ∧
        (9:ℤ) ∣ 4*(s i).1 + (s i).2 - 3) ∧
    (∀ i j, i ≠ j → p i j = p j i ∧ (p i j).1 ∣ 4 ∧ (p i j).2 ∣ 32 ∧
        (9:ℤ) ∣ 7*(p i j).1 + (p i j).2 - 6) ∧
    (∀ i, (∑ j ∈ univ.erase i, H (p i j)) = 3*H (s i) + ∑ j, H (s j)) ∧
    upper p Prod.fst = 3*(∑ i, (s i).1) + (∑ i, H (s i)) - 6 ∧
    upper p K = 3*(∑ i, D (s i)) - 774 ∧
    (∀ i j k, i < j → j < k →
      ∃ z w : ℤ, z ∣ 8 ∧ w ∣ 16 ∧ z+w = height p s i j k) := by
  refine ⟨single,edge,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  have t : ∀ i j k : V, i < j → j < k →
      ∃ z ∈ zs, z ∣ 8 ∧ height edge single i j k - z ∣ 16 := by decide +kernel
  intro i j k ij jk
  obtain ⟨z,_,hz,hw⟩ := t i j k ij jk
  exact ⟨z,_,hz,hw,by omega⟩

end DivisorExample
