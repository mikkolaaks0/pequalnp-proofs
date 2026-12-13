import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Basic

/- A reader that treats two distinct colours like an ordinary blank
   leaves all discrimination to its partner. On the empty prefix and
   on a one-letter prefix, the partner's blank switch would then need
   a nonzero diagonal and a zero off-diagonal entry. Its rank-one
   factorization rules this out. No output dependence is needed. -/
namespace BlankPair

private abbrev I := Fin 3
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

private def out := fun (P : M) (x : V) (c : I) => ∑ i, P c i * x i

private def test (A B : L → M) (x y : V) (P Q : M) : Prop :=
  ∀ w : List L, w.length ≤ 2 → (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

private abbrev F (c : I) : L := (some c,false)
private abbrev D : L := (none,false)
private abbrev U : L := (none,true)
private def dot (v z : V) := ∑ i, v i * z i

private lemma jump (A : L → M) (l : Option I) (v u : V)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (z : V) :
    run A z [(l,true)] = run A z [(l,false)] + (fun i => dot v z * u i) := by
  funext i
  simp only [run,List.foldl_cons,List.foldl_nil,h,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,dot,Pi.add_apply]
  rw [mul_comm (∑ j, v j*z j)]

private lemma jump_out (A : L → M) (l : Option I) (v u : V)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (P : M) (z : V) (i : I) :
    out P (run A z [(l,true)]) i =
    out P (run A z [(l,false)]) i + dot v z * out P u i := by
  rw [jump A l v u h]
  simp only [out,Pi.add_apply,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _


private theorem eq_blank {A : L → M} {r p : I → ℕ} (f : fit A r p)
    (c : I) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1

private theorem separate (A B : L → M) (x y : V) (P Q : M)
    (ok : test A B x y P Q) (i j : I) (ne : i ≠ j)
    (bi : B (F i) = B D) (bj : B (F j) = B D)
    (u v : V) (hu : ∀ a b, A U a b = A D a b + u a * v b) : False := by
  have b1 := (mul_ne_zero_iff.mp ((ok [F j] (by simp) (by simp [F]) j).mpr (by simp [F]))).2
  have b2 (k : I) := (mul_ne_zero_iff.mp
    ((ok [F k,F k] (by simp) (by simp [F]) k).mpr (by simp [F]))).2
  have b3 := (mul_ne_zero_iff.mp
    ((ok [F j,U] (by simp) (by simp [F,U]) j).mpr (by simp [F,U]))).2
  have kill (w : List L) (len : w.length ≤ 2)
      (hw : (w.filter fun e => e.1.isNone).length ≤ 1) (c : I)
      (bad : ¬ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)
      (live : out Q (run B y w) c ≠ 0) : out P (run A x w) c = 0 := by
    by_contra n
    exact bad ((ok w len hw c).mp (mul_ne_zero n live))
  have a := kill [D] (by simp) (by simp [D]) j (by simp [D])
    (by simpa only [run,List.foldl_cons,List.foldl_nil,bj] using b1)
  have f := kill [F i,D] (by simp) (by simp [F,D]) i (by simp [D])
    (by simpa only [run,List.foldl_cons,List.foldl_nil,bi] using b2 i)
  have g := kill [F i,D] (by simp) (by simp [F,D]) j (by simp [D])
    (by simpa only [run,List.foldl_cons,List.foldl_nil,bi,bj] using b2 j)
  have h := kill [F i,U] (by simp) (by simp [F,U]) j (by simp [F,U,ne])
    (by simpa only [run,List.foldl_cons,List.foldl_nil,bi,bj] using b3)
  have live := (mul_ne_zero_iff.mp ((ok [U] (by simp) (by simp [U]) j).mpr (by simp [U]))).1
  have live' := (mul_ne_zero_iff.mp
    ((ok [F i,U] (by simp) (by simp [F,U]) i).mpr (by simp [F,U]))).1
  have t := jump_out A none v u hu P x j
  have r := jump_out A none v u hu P (run A x [F i]) i
  have s := jump_out A none v u hu P (run A x [F i]) j
  change out P (run A x [U]) j = out P (run A x [D]) j + _ at t
  change out P (run A x [F i,U]) i = out P (run A x [F i,D]) i + _ at r
  change out P (run A x [F i,U]) j = out P (run A x [F i,D]) j + _ at s
  rw [t,a,zero_add] at live
  rw [r,f,zero_add] at live'
  rw [h,g,zero_add] at s
  exact mul_ne_zero (mul_ne_zero_iff.mp live').1 (mul_ne_zero_iff.mp live).2 s.symm

private theorem exchange (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q) :
    test B A y x Q P := by
  intro w len hw c
  rw [mul_comm]
  exact ok w len hw c

private def eye : M := fun i j => if i = j then 1 else 0

private theorem project (z : V) (c : I) : out eye z c = z c := by
  simp [out, eye]

end BlankPair

open BlankPair

theorem OG.S1d27b88bf4b22d0f78ef7b6ac2bf69de : let I := Fin 3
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
¬ ∃ (A B : L → M),
  fit A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    (run A (fun _ => 1) w c * run B (fun _ => 1) w c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro input vec mat letters layout digit table fits reading
  rintro ⟨A,B,ha,hb,t⟩
  let e : V := fun _ => 1
  have good : test A B e e eye eye := by
    intro w _ hw c
    rw [project,project]
    exact t w hw c
  obtain ⟨u,v,sw,_⟩ := hb
  exact separate B A e e eye eye (exchange A B e e eye eye good) 1 2 (by decide)
    (eq_blank ha 1 (by unfold table digit layout; decide +kernel)) (eq_blank ha 2 (by unfold table digit layout; decide +kernel)) u v sw
