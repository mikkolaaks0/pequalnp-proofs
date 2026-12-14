import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ReverseTwoColours

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

def act {n : ℕ} (T : Mat n) (x : Vec n) : Vec n :=
  fun i => ∑ j, T i j * x j

def score {n : ℕ} (C : Fin 2 → Fin n → ℤ) (x : Vec 2) (y : Vec n) :=
  ∑ i, ∑ j, C i j * x i * y j

lemma rank_change {n : ℕ} (R T : Mat n) (u v : Vec n)
    (e : ∀ i j, T i j = R i j + u i*v j)
    (C : Fin 2 → Fin n → ℤ) (z : Vec 2) (y : Vec n) :
    score C z (act T y) = score C z (act R y) + score C z u * (∑ j, v j*y j) := by
  have update (i : Fin n) : act T y i = act R y i + u i * (∑ j, v j*y j) := by
    simp only [act,e,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [score,update,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

end ReverseTwoColours
open ReverseTwoColours

/-- On the fixed pair of colours 0 and 1, the left endpoint is unchanged by
deletions. Changing the first flag therefore changes the score by a fixed
colour-dependent factor times a scalar depending on the second flag. -/
theorem OG.Sb918e1016ba72b3be1d0a2231ba369fd : let V := fun n : ℕ => Fin n → ℤ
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
  fit 2 A ![1,1,1] ![1,1,1] ∧
  fit 4 B ![1,1,1] ![0,0,0] ∧
  (∀ c : Fin 3, ∀ i j : Fin 2, A (some c,true) i j = A (some c,false) i j) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length = 0 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M Letters fit run
  rintro ⟨A,B,x,y,C,_,⟨u,v,_,hc⟩,equal,ok⟩
  have same (i : Fin 3) (f : Bool) : A (some i,f) = A (some i,false) := by
    cases f with
    | false => rfl
    | true => exact funext fun j => funext (equal i j)
  let a := act (A (some 1,false)) (act (A (some 0,false)) x)
  let z (g : Bool) := act (B (some 1,g)) y
  let W (f g : Bool) (k : Fin 3) := score (C k) a (act (B (some 0,f)) (z g))
  have spec (f g : Bool) (k : Fin 3) : W f g k ≠ 0 ↔
      (f = true ∨ (0 : Fin 3) = k) ∧ (g = true ∨ (1 : Fin 3) = k) := by
    have e : score (C k) (act (A (some 1,g)) (act (A (some 0,f)) x))
        (act (B (some 0,f)) (z g)) ≠ 0 ↔
        (f = true ∨ (0 : Fin 3) = k) ∧ (g = true ∨ (1 : Fin 3) = k) :=
      (ok [(some 0,f),(some 1,g)] (by simp) (by simp) k).trans (by simp)
    rw [same 1 g,same 0 f] at e
    exact e
  obtain ⟨b,c,h,entry⟩ := hc 0
  let d : Vec 4 := fun i => u i +
    ∑ k : Fin 2, if 0 ≤ k.val ∧ k.val < 1 then h k * b k i else 0
  let r : Vec 4 := fun j => v j +
    ∑ k : Fin 2, if k.val < 0 then h k * c k j else 0
  have step (i j : Fin 4) :
      B (some 0,true) i j = B (some 0,false) i j + d i * r j := (entry i j).2
  have delta (g : Bool) (k : Fin 3) :
      W true g k = W false g k + score (C k) a d * (∑ j, r j * z g j) :=
    rank_change _ _ d r step (C k) a (z g)
  have miss (f g : Bool) (k : Fin 3)
      (bad : ¬ ((f = true ∨ (0 : Fin 3) = k) ∧ (g = true ∨ (1 : Fin 3) = k))) :
      W f g k = 0 := by
    by_contra nz
    exact bad ((spec f g k).mp nz)
  have live := (spec true false 1).mpr (by decide)
  rw [delta,miss false false 1 (by decide),zero_add] at live
  have scalar := (mul_ne_zero_iff.mp live).2
  have dead := miss true false 2 (by decide)
  rw [delta,miss false false 2 (by decide),zero_add] at dead
  have vanishes := (mul_eq_zero.mp dead).resolve_right scalar
  apply (spec true true 2).mpr (by decide)
  rw [delta,miss false true 2 (by decide),vanishes,zero_mul,zero_add]
