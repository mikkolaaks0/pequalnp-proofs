import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Two colours have the blank transition in the second reader.
   On two-letter unflagged inputs its state is constant. The scores
   of the two monochromatic words give independent tests in dimension
   two. Consequently each word ending in the ordinary blank puts the
   first reader at zero. Switching the final blank can now reach at
   most one direction. Two different colours need two directions. -/
namespace BlankPlane

private abbrev K := Fin 3
private abbrev I := Fin 2
private abbrev V := I → ℤ
private abbrev M := I → I → ℤ
private abbrev L := Option (Fin 3) × Bool

private def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private def run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x


private abbrev F (c : K) : L := (some c,false)
private abbrev D : L := (none,false)
private abbrev U : L := (none,true)
private def dot (v z : V) := ∑ i, v i * z i

private lemma jump (A : L → M) (l : Option K) (v u : V)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (z : V) :
    run A z [(l,true)] = run A z [(l,false)] + (fun i => dot v z * u i) := by
  funext i
  simp only [run,List.foldl_cons,List.foldl_nil,h,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,dot,Pi.add_apply]
  rw [mul_comm (∑ j, v j*z j)]


private theorem eq_blank {A : L → M} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1


private def form (q : M) (x y : V) := ∑ i, ∑ j, q i j * x i * y j
private def row (q : M) (y : V) : V := fun i => ∑ j, q i j * y j
private def tr (q : M) : M := fun i j => q j i

private theorem factor (q : M) (x y : V) :
    form q x y = dot (row q y) x := by
  simp only [form, dot, row, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem transpose (q : M) (x y : V) : form (tr q) y x = form q x y := by
  unfold form tr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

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

private def test (A B : L → M) (x y : V) (q : K → M) : Prop :=
  ∀ w : List L, w.length = 2 → (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : K,
    (form (q c) (run A x w) (run B y w) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

private theorem exchange (A B : L → M) (x y : V) (q : K → M) (ok : test A B x y q) :
    test B A y x (fun c => tr (q c)) := by
  intro w len hw c
  rw [transpose]
  exact ok w len hw c
private theorem separate (A B : L → M) (x y : V) (q : K → M)
    (ok : test A B x y q) (i j : K) (ne : i ≠ j)
    (bi : B (F i) = B D) (bj : B (F j) = B D)
    (u v : V) (hu : ∀ a b, A U a b = A D a b + u a * v b) : False := by
  let base := run B y [D,D]
  let flag := run B y [D,U]
  let l := row (q i) base
  let r := row (q j) base
  have two (c : K) (bc : B (F c) = B D) (k : K) :
      dot (row (q k) base) (run A x [F c,F c]) ≠ 0 ↔ c = k := by
    have e : base = run B y [F c,F c] := by simp only [base,run,List.foldl_cons,List.foldl_nil,bc]
    rw [← factor, e, ok _ rfl (by simp [F])]
    simp [F]
  have first : dot l (run A x [F i,F i]) ≠ 0 := (two i bi i).mpr rfl
  have other : dot r (run A x [F i,F i]) = 0 := by
    by_contra ht
    exact ne ((two i bi j).mp ht)
  have last : dot r (run A x [F j,F j]) ≠ 0 := (two j bj j).mpr rfl
  have erased (c : K) (bc : B (F c) = B D) : run A x [F c,D] = 0 := by
    have off (k : K) : dot (row (q k) base) (run A x [F c,D]) = 0 := by
      have e : base = run B y [F c,D] := by simp only [base,run,List.foldl_cons,List.foldl_nil,bc]
      rw [← factor, e]
      by_contra hn
      have f := (ok _ rfl (by simp [F,D]) k).mp hn D (by simp)
      simp at f
    exact injective l r _ _ first other last _ (off i) (off j)
  have hit (c : K) (bc : B (F c) = B D) (k : K) :
      dot v (run A x [F c]) * dot (row (q k) flag) u ≠ 0 ↔ c = k := by
    have e : flag = run B y [F c,U] := by simp only [flag,run,List.foldl_cons,List.foldl_nil,bc]
    have a : run A x [F c,U] = (fun t => dot v (run A x [F c]) * u t) := by
      have g := jump A none v u hu (run A x [F c])
      change run A x [F c,U] = run A x [F c,D] + _ at g
      rw [g, erased c bc, zero_add]
    have id : dot (row (q k) flag) (run A x [F c,U]) =
        dot v (run A x [F c]) * dot (row (q k) flag) u := by
      rw [a]
      simp only [dot,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [← id, ← factor, e, ok _ rfl (by simp [F,U])]
    simp [F,U]
  have si := (mul_ne_zero_iff.mp ((hit i bi i).mpr rfl)).1
  have sj := (mul_ne_zero_iff.mp ((hit j bj j).mpr rfl)).2
  exact ne ((hit i bi j).mp (mul_ne_zero si sj))

end BlankPlane

open BlankPlane

theorem OG.Sab6bbaacb3519043b8eb3ce0af6be536 : let I := Fin 2
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let z := ([622,842,500,722,320,632,862,520,732,330,641,920,530,742,333,644,932,540,760,411,652,0,543,771,422,661,111,551,811,432,664,211,610,822,441,710,222,621,841,444,721,311,631,861,511,731,322,640,882,522,741,332,643,922,532,752,410,651,962,542,762,421,660,110,550,810,431,663,210,600,821,440,700,221,620,832,443,720,310,630,852,510,730,321,633,872,521,740,331,642,921,531,751,400,650,942,541,761,420,654,100,544,772,430,662,200,552,820,433,666,220,611,831,442,711,300] : List ℕ).getD 102 0
let d := fun c : Fin 3 => (z / 10^c.val) % 10
let tab := fun (l : List ℕ) (c : Fin 3) => l.getD (d c) 0
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),
  fit A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro input vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,q,ha,hb,t⟩
  have good : test A B x y q := fun w _ hw c => t w hw c
  obtain ⟨u,v,sw,_⟩ := hb
  exact separate B A y x (fun c => tr (q c)) (exchange A B x y q good) 1 2 (by decide)
    (eq_blank ha 1 (by unfold table digit layout; decide +kernel)) (eq_blank ha 2 (by unfold table digit layout; decide +kernel)) u v sw
