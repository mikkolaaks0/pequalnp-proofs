import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace TwoScans

private abbrev W := Fin 5 → ℤ
private def X (a : ℤ) : W := ![1,a,0,0,0]
private def Y (c d : ℤ) : W := ![1,c,0,0,d]
private def dot (p x : W) := ∑ i : Fin 5, p i * x i
private def score (B : Fin 5 → W) (p q : W) (a c d : ℤ) :=
  (∑ i : Fin 5, X a i * dot (B i) (Y c d)) + dot p (X a) * dot q (Y c d)

private theorem shape (B : Fin 5 → W) (p q : W) (a c d : ℤ) :
    score B p q a c d = (B 0 0 + B 0 1*c + B 0 4*d) +
      a * (B 1 0 + B 1 1*c + B 1 4*d) + (p 0 + p 1*a)*(q 0 + q 1*c + q 4*d) := by
  simp [score,dot,Fin.sum_univ_succ,X,Y]
  ring

private theorem expand (B : Fin 5 → W) (p q : W) :
    ∃ r s t u : ℤ, ∀ a c, score B p q a c 0 = r + s*a + t*c + u*(a*c) := by
  exact ⟨B 0 0 + p 0*q 0, B 1 0 + p 1*q 0, B 0 1 + p 0*q 1,
    B 1 1 + p 1*q 1, fun a c => by rw [shape]; ring⟩

private def upd (k : Fin 4) (p x : W) : W :=
  fun i => x i - if i = k.succ then dot p x else 0
private def base (u : Fin 4 → W) (i : Fin 4) := -(u i 0)
private def slope (u : Fin 4 → W) (i : Fin 4) := 1 - u i 1

private theorem updX (u : Fin 4 → W) (i : Fin 4) (a : ℤ) :
    upd 0 (u i) (X a) = X (base u i + slope u i*a) := by
  funext k
  fin_cases k <;> simp [upd,X,base,slope,dot,Fin.sum_univ_succ]
  ring

private theorem updY (u : Fin 4 → W) (i : Fin 4) (c : ℤ) :
    upd 0 (u i) (Y c 0) = Y (base u i + slope u i*c) 0 := by
  funext k
  fin_cases k <;> simp [upd,Y,base,slope,dot,Fin.sum_univ_succ]
  ring




private theorem same_zero (F : Fin 3 → ℤ → ℤ → ℤ)
    (bil : ∀ t, ∃ p q r s : ℤ, ∀ a c, F t a c = p + q*a + r*c + s*(a*c))
    (a0 c0 a1 c1 a2 c2 : ℤ) (z : ∀ t, F t a0 c0 = 0)
    (one : ∀ t, F t a1 c1 ≠ 0 ↔ (1 : Fin 4) = t.succ)
    (two : ∀ t, F t a2 c2 ≠ 0 ↔ (2 : Fin 4) = t.succ)
    (e : F 2 0 0 ≠ 0) (a c : ℤ) (h : ∀ t, F t a c = 0) :
    a = a0 ∧ c = c0 := by
  choose p q r s eq using bil
  let L (t : Fin 3) (x y w : ℤ) := q t * x + r t * y + s t * w
  have val (t : Fin 3) (x y : ℤ) :
      L t (x-a0) (y-c0) (x*y-a0*c0) = F t x y := by
    have ht := z t
    rw [eq] at ht
    rw [eq]
    dsimp only [L]
    linear_combination -ht
  let D := q 0 * (r 1 * s 2 - s 1 * r 2) - r 0 * (q 1 * s 2 - s 1 * q 2) +
    s 0 * (q 1 * r 2 - r 1 * q 2)
  -- Expand the determinant of the three score columns in two ways.
  have prod (x y w u v k i j l : ℤ) :
      D * (x * (v*l-k*j) - u * (y*l-w*j) + i * (y*k-w*v)) =
      L 0 x y w * (L 1 u v k * L 2 i j l - L 1 i j l * L 2 u v k) -
      L 0 u v k * (L 1 x y w * L 2 i j l - L 1 i j l * L 2 x y w) +
      L 0 i j l * (L 1 x y w * L 2 u v k - L 1 u v k * L 2 x y w) := by
    dsimp only [D, L]
    ring
  have nz : D ≠ 0 := by
    have hd := prod (a1-a0) (c1-c0) (a1*c1-a0*c0)
      (a2-a0) (c2-c0) (a2*c2-a0*c0) (0-a0) (0-c0) (0*0-a0*c0)
    have f10 : F 1 a1 c1 = 0 := by
      by_contra hn
      exact (by decide : (1 : Fin 4) ≠ (1 : Fin 3).succ) ((one 1).mp hn)
    have f20 : F 2 a1 c1 = 0 := by
      by_contra hn
      exact (by decide : (1 : Fin 4) ≠ (2 : Fin 3).succ) ((one 2).mp hn)
    have f21 : F 2 a2 c2 = 0 := by
      by_contra hn
      exact (by decide : (2 : Fin 4) ≠ (2 : Fin 3).succ) ((two 2).mp hn)
    intro he
    simp only [val] at hd
    simp only [f10, f20, f21, he, zero_mul, mul_zero, sub_zero, add_zero] at hd
    exact (mul_ne_zero ((one 0).mpr (by decide)) (mul_ne_zero ((two 1).mpr (by decide)) e)) hd.symm
  have zero (t : Fin 3) := (val t a c).trans (h t)
  dsimp only [L] at zero
  constructor
  · suffices hx : D * (a-a0) = 0 from sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left nz)
    dsimp only [D]
    linear_combination (r 1*s 2-s 1*r 2) * zero 0 +
      (s 0*r 2-r 0*s 2) * zero 1 + (r 0*s 1-s 0*r 1) * zero 2
  · suffices hy : D * (c-c0) = 0 from sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left nz)
    dsimp only [D]
    linear_combination (s 1*q 2-q 1*s 2) * zero 0 +
      (q 0*s 2-s 0*q 2) * zero 1 + (s 0*q 1-q 0*s 1) * zero 2

-- When all directions coincide, each reader evolves in one scalar.
-- The rejected mixed words all give the same point in the two scalars.
-- Each scalar can then separate at most one colour from the blank.
private theorem separate (A L C M : Fin 4 → ℤ)
    (u : ∀ i j, i ≠ j → A j + L j * A i = A 0)
    (v : ∀ i j, i ≠ j → C j + M j * C i = C 0)
    (live : ∀ t : Fin 3, A t.succ = A 0 → C t.succ ≠ C 0) : False := by
  have lock (B D : Fin 4 → ℤ) (p : ∀ i j, i ≠ j → B j + D j * B i = B 0)
      (j i : Fin 4) (hj : j ≠ 0) (hne : i ≠ j) (h : B j ≠ B 0) : B i = B 0 := by
    have e := p 0 j hj.symm
    have nz : D j ≠ 0 := by
      intro z
      rw [z,zero_mul,add_zero] at e
      exact h e
    have m : D j * (B i - B 0) = 0 := by linear_combination p i j hne - e
    exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left nz)
  by_cases a : A 1 = A 0
  · have c := live 0 a
    have c2 := lock C M v 1 2 (by decide) (by decide) c
    have c3 := lock C M v 1 3 (by decide) (by decide) c
    have a2 : A 2 ≠ A 0 := fun h => live 1 h c2
    exact live 2 (lock A L u 2 3 (by decide) (by decide) a2) c3
  · have a2 := lock A L u 1 2 (by decide) (by decide) a
    have a3 := lock A L u 1 3 (by decide) (by decide) a
    exact live 2 a3 (lock C M v 2 3 (by decide) (by decide) (live 1 a2))


end TwoScans

open TwoScans

-- Restriction to words of length at most two already gives a contradiction.
theorem OG.S4a70d3f75e7233edfdc98599ca7efd47 : let C := Fin 4
let V := Fin 5 → ℤ
let e : V := fun i => if i = 0 then 1 else 0
let f : C → C := ![0,1,2,3]
let g : C → C := ![0,0,0,0]
let h : C → C := ![0,1,2,3]
let j : C → C := ![0,0,0,0]
let dot := fun (p x : V) => ∑ i : Fin 5, p i * x i
let scan := fun (a b : C → C) (v : C → V) (w : List C) =>
  w.foldl (fun x l i => x i - (if i = Fin.succ (b l) then dot (v (a l)) x else 0)) e
¬ ∃ (u v : C → V) (B : Fin 5 → V) (P Q : Fin 3 → V),
  ∀ w : List C, w.count 0 ≤ 1 → ∀ t : Fin 3,
    let x := scan f g u w
    let y := scan h j v w.reverse
    let common := ∑ i : Fin 5, x i * dot (B i) y
    (common + dot (P t) x * dot (Q t) y ≠ 0 ↔ ∀ l ∈ w, l = t.succ) := by
  intro col vec init f g h j scalar scan
  rintro ⟨u,v,B,P,Q,ok⟩
  let F (t : Fin 3) := score B (P t) (Q t)
  let result (t : Fin 3) (x y : W) :=
    (∑ i : Fin 5, x i * TwoScans.dot (B i) y) + TwoScans.dot (P t) x * TwoScans.dot (Q t) y
  have check (w : List (Fin 4)) (hw : w.count 0 ≤ 1) (_len : w.length ≤ 2) (t : Fin 3) :
      result t (scan f g u w) (scan h j v w.reverse) ≠ 0 ↔ ∀ l ∈ w, l = t.succ := ok w hw t
  have x0 : init = X 0 := by funext i; fin_cases i <;> rfl
  have y0 : init = Y 0 0 := by funext i; fin_cases i <;> rfl
  have readx (i : Fin 4) (a : ℤ) :
      upd (g i) (u (f i)) (X a) = X (base u i + slope u i*a) := by
    have hg : g i = 0 := by fin_cases i <;> rfl
    have hf : f i = i := by fin_cases i <;> rfl
    rw [hg,hf,updX]
  have ready (i : Fin 4) (c : ℤ) :
      upd (j i) (v (h i)) (Y c 0) = Y (base v i + slope v i*c) 0 := by
    have hj : j i = 0 := by fin_cases i <;> rfl
    have hh : h i = i := by fin_cases i <;> rfl
    rw [hj,hh,updY]
  have sx (i : Fin 4) : scan f g u [i] = X (base u i) := by
    change upd (g i) (u (f i)) init = _
    rw [x0,readx,mul_zero,add_zero]
  have sy (i : Fin 4) : scan h j v [i] = Y (base v i) 0 := by
    change upd (j i) (v (h i)) init = _
    rw [y0,ready i,mul_zero,add_zero]
  have singleton (i : Fin 4) (t : Fin 3) :
      F t (base u i) (base v i) 0 ≠ 0 ↔ i = t.succ := by
    have r := check [i] (by fin_cases i <;> decide) (by simp) t
    rw [List.reverse_singleton,sx,sy i] at r
    simp only [List.mem_singleton,forall_eq] at r
    exact r
  have bad (i k : Fin 4) (ne : i ≠ k) (t : Fin 3) :
      result t (X (base u k + slope u k*base u i))
        (upd (j i) (v (h i)) (scan h j v [k])) = 0 := by
    have hw : [i,k].count 0 ≤ 1 := by
      exact (by decide : ∀ i k : Fin 4, i ≠ k → [i,k].count 0 ≤ 1) i k ne
    have r := check [i,k] hw (by simp) t
    change result t (upd (g k) (u (f k)) (scan f g u [i]))
        (upd (j i) (v (h i)) (scan h j v [k])) ≠ 0 ↔ _ at r
    rw [sx,readx] at r
    by_contra hn
    have q := r.mp hn
    exact ne ((q i (by simp)).trans (q k (by simp)).symm)
  have e : F 2 0 0 0 ≠ 0 := by
    have r := (check [] (by decide) (by decide) 2).mpr (by simp)
    change result 2 init init ≠ 0 at r
    change result 2 (X 0) (Y 0 0) ≠ 0
    rw [← x0,← y0]
    exact r
  have zero (t : Fin 3) : F t (base u 0) (base v 0) 0 = 0 := by
    by_contra hn
    exact (Fin.succ_ne_zero t) (((singleton 0 t).mp hn).symm)
  have unique := same_zero (fun t a c => F t a c 0) (fun t => expand _ _ _)
    _ _ _ _ _ _ zero (singleton 1) (singleton 2) e
  have both (i k : Fin 4) (ne : i ≠ k) :
      base u k + slope u k * base u i = base u 0 ∧
      base v i + slope v i * base v k = base v 0 := by
    apply unique
    intro t
    have r := bad i k ne t
    rw [sy k,ready i] at r
    exact r
  apply separate (base u) (slope u) (base v) (slope v)
    (fun i k ne => (both i k ne).1) (fun i k ne => (both k i ne.symm).2)
  intro t ha hc
  have nz := (singleton t.succ t).mpr rfl
  rw [ha,hc,zero] at nz
  exact nz rfl
