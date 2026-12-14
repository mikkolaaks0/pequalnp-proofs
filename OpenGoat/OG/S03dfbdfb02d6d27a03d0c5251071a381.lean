import Mathlib.Data.Fin.VecNotation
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
private abbrev W := Fin 4 → ℤ
private abbrev N := Fin 4 → Fin 4 → ℤ
private abbrev Score := I → Fin 4 → ℤ
private abbrev L := Option (Fin 3) × Bool

private def fit := fun (A : L → N) (r p : Fin 3 → ℕ) =>
  ∃ u v : W, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → W) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private def run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x

private def runB (B : L → N) (y : W) (w : List L) :=
  w.foldl (fun t e i => ∑ j, B e i j * t j) y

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

private theorem eq_blank {A : L → N} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1

private def form (q : Score) (x : V) (y : W) := ∑ i, ∑ j, q i j * x i * y j
private def row (q : Score) (y : W) : V := fun i => ∑ j, q i j * y j

private theorem factor (q : Score) (x : V) (y : W) :
    form q x y = dot (row q y) x := by
  simp only [form, dot, row, Finset.sum_mul]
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

private def test (A : L → M) (B : L → N) (x : V) (y : W) (q : K → Score) : Prop :=
  ∀ w : List L, w.length = 2 → (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : K,
    (form (q c) (run A x w) (runB B y w) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

private theorem separate (A : L → M) (B : L → N) (x : V) (y : W) (q : K → Score)
    (ok : test A B x y q) (i j : K) (ne : i ≠ j)
    (bi : B (F i) = B D) (bj : B (F j) = B D)
    (u v : V) (hu : ∀ a b, A U a b = A D a b + u a * v b) : False := by
  let base := runB B y [D,D]
  let flag := runB B y [D,U]
  let l := row (q i) base
  let r := row (q j) base
  have two (c : K) (bc : B (F c) = B D) (k : K) :
      dot (row (q k) base) (run A x [F c,F c]) ≠ 0 ↔ c = k := by
    have e : base = runB B y [F c,F c] := by simp only [base,runB,List.foldl_cons,List.foldl_nil,bc]
    rw [← factor, e, ok _ rfl (by simp [F])]
    simp [F]
  have first : dot l (run A x [F i,F i]) ≠ 0 := (two i bi i).mpr rfl
  have other : dot r (run A x [F i,F i]) = 0 := by
    by_contra ht
    exact ne ((two i bi j).mp ht)
  have last : dot r (run A x [F j,F j]) ≠ 0 := (two j bj j).mpr rfl
  have erased (c : K) (bc : B (F c) = B D) : run A x [F c,D] = 0 := by
    have off (k : K) : dot (row (q k) base) (run A x [F c,D]) = 0 := by
      have e : base = runB B y [F c,D] := by simp only [base,runB,List.foldl_cons,List.foldl_nil,bc]
      rw [← factor, e]
      by_contra hn
      have f := (ok _ rfl (by simp [F,D]) k).mp hn D (by simp)
      simp at f
    exact injective l r _ _ first other last _ (off i) (off j)
  have hit (c : K) (bc : B (F c) = B D) (k : K) :
      dot v (run A x [F c]) * dot (row (q k) flag) u ≠ 0 ↔ c = k := by
    have e : flag = runB B y [F c,U] := by simp only [flag,runB,List.foldl_cons,List.foldl_nil,bc]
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

theorem OG.S03dfbdfb02d6d27a03d0c5251071a381 : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 61 + 63) % 220) 0
let d := fun c : Fin 3 => (z / 10^c.val) % 10
let tab := fun (l : List ℕ) (c : Fin 3) => l.getD (d c) 0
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
  fit 2 A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit 4 B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,C,hA,hB,valid⟩
  have good : test A B x y C := fun w _ hw c => valid w hw c
  obtain ⟨u,v,sw,_⟩ := hA
  exact separate A B x y C good 0 1 (by decide)
    (eq_blank hB 0 (by unfold table digit layout; decide +kernel))
    (eq_blank hB 1 (by unfold table digit layout; decide +kernel)) u v sw
