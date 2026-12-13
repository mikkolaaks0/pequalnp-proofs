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

private theorem upd3 (v : Fin 4 → W) (c : ℤ) :
    upd 3 (v 0) (Y c 0) = Y c (base v 0 + (slope v 0 - 1)*c) := by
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

private theorem exclude_reader (F : Fin 3 → ℤ → ℤ → ℤ → ℤ) (A L C M : Fin 4 → ℤ)
    (bil : ∀ t, ∃ p q r s : ℤ, ∀ a c, F t a c 0 = p + q*a + r*c + s*(a*c))
    (interp : ∀ u c _d : ℤ, u * F 2 (A 0) c (u-c) = c * F 2 (A 0) u 0 + (u-c) * F 2 (A 0) 0 u)
    (e : F 2 0 0 0 ≠ 0) (z : ∀ t, F t (A 0) (C 0) 0 = 0)
    (one : ∀ t, F t (A 1) (C 1) 0 ≠ 0 ↔ (1 : Fin 4) = t.succ)
    (two : ∀ t, F t (A 2) (C 2) 0 ≠ 0 ↔ (2 : Fin 4) = t.succ)
    (three : F 2 (A 3) 0 (C 0) ≠ 0)
    (mixed : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → i ≠ j → ∀ t, F t (A j + L j * A i) (C j + M j * C i) 0 = 0)
    (back : ∀ j : Fin 4, j ≠ 3 → ∀ t, F t (A 3 + L 3 * A j) (C j) (C 0 + (M 0 - 1) * C j) = 0) : False := by
  have unique := same_zero (fun t a c => F t a c 0) bil
    (A 0) (C 0) (A 1) (C 1) (A 2) (C 2) z one two e
  have pair (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j) :
      A j + L j * A i = A 0 ∧ C i + M i * C j = C 0 :=
    ⟨(unique _ _ (mixed i j hi hj hij)).1, (unique _ _ (mixed j i hj hi hij.symm)).2⟩
  have lock {x y v m : ℤ} (ne : x ≠ v) (u : x + m*v = v) (w : x + m*y = v) :
      y = v := by
    have mn : m ≠ 0 := by
      intro hm
      exact ne (by simpa only [hm, zero_mul, add_zero] using u)
    have prod : m * (y-v) = 0 := by linear_combination w - u
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left mn)
  have h1 (ha : A 1 = A 0) : C 1 ≠ C 0 := by
    intro hc
    apply (one 0).mpr (by decide)
    rw [ha, hc, z]
  have h2 (ha : A 2 = A 0) : C 2 ≠ C 0 := by
    intro hc
    apply (two 1).mpr (by decide)
    rw [ha, hc, z]
  have deriveConflict (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hi0 : i ≠ 0)
      (hj0 : j ≠ 0) (hij : i ≠ j) (ai : A i ≠ A 0) (nj : A j = A 0 → C j ≠ C 0) :
      False := by
    have h0i := pair 0 i (by decide) hi hi0.symm
    have h0j := pair 0 j (by decide) hj hj0.symm
    have hji := pair j i hj hi hij.symm
    have hjz := pair j 0 hj (by decide) hj0
    have aj := lock ai h0i.1 hji.1
    have cj := nj aj
    have ci := lock cj hjz.2 hji.2
    have m0 : M 0 = 0 := by
      have prod : M 0 * (C j - C i) = 0 := by linear_combination h0j.2 - h0i.2
      rw [ci] at prod
      exact (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr cj)
    have bi := back i hi
    have di : C 0 + (M 0 - 1) * C i = 0 := by rw [m0, ci]; ring
    rw [di, ci] at bi
    have b0 := back 0 (by decide)
    have dz : C 0 + (M 0 - 1) * C 0 = 0 := by rw [m0]; ring
    rw [dz] at b0
    have pi := (unique _ _ bi).1
    have p0 := (unique _ _ b0).1
    have prod : L 3 * (A i - A 0) = 0 := by linear_combination pi - p0
    have l3 := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr ai)
    have a3 : A 3 = A 0 := by simpa only [l3,zero_mul,add_zero] using p0
    have bj := back j hj 2
    have dj : C 0 + (M 0 - 1) * C j = C 0 - C j := by rw [m0]; ring
    rw [dj, l3, zero_mul, add_zero, a3] at bj
    have eq := interp (C 0) (C j) 0
    rw [bj, z 2, mul_zero, mul_zero, zero_add] at eq
    apply three
    rw [a3]
    exact (mul_eq_zero.mp eq.symm).resolve_left (sub_ne_zero.mpr cj.symm)
  by_cases a1 : A 1 = A 0
  · have c2 := lock (h1 a1) (pair 1 0 (by decide) (by decide) (by decide)).2
      (pair 1 2 (by decide) (by decide) (by decide)).2
    exact deriveConflict 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a2 => h2 a2 c2) h1
  · exact deriveConflict 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) a1 h2

end TwoScans

open TwoScans

theorem OG.Sa70f2a84ff5d9a3165de848a9d462906 : let C := Fin 4
let V := Fin 5 → ℤ
let e : V := fun i => if i = 0 then 1 else 0
let f : C → C := ![0,1,2,3]
let g : C → C := ![0,0,0,0]
let h : C → C := ![0,1,2,0]
let j : C → C := ![0,0,0,3]
let dot := fun (p x : V) => ∑ i : Fin 5, p i * x i
let scan := fun (a b : C → C) (v : C → V) (w : List C) =>
  w.foldl (fun x l i => x i - (if i = Fin.succ (b l) then dot (v (a l)) x else 0)) e
¬ ∃ (u v : C → V) (B : Fin 5 → V) (P Q : Fin 3 → V),
  ∀ w : List C, w.count 0 ≤ 1 → w.length ≤ 2 → ∀ t : Fin 3,
    let x := scan f g u w
    let y := scan h j v w
    let common := ∑ i : Fin 5, x i * dot (B i) y
    (common + dot (P t) x * dot (Q t) y ≠ 0 ↔ ∀ l ∈ w, l = t.succ) := by
  intro col vec init f g h j scalar scan
  rintro ⟨u,v,B,P,Q,ok⟩
  let F (t : Fin 3) := score B (P t) (Q t)
  let result (t : Fin 3) (x y : W) :=
    (∑ i : Fin 5, x i * TwoScans.dot (B i) y) + TwoScans.dot (P t) x * TwoScans.dot (Q t) y
  have check (w : List (Fin 4)) (hw : w.count 0 ≤ 1) (len : w.length ≤ 2) (t : Fin 3) :
      result t (scan f g u w) (scan h j v w) ≠ 0 ↔ ∀ l ∈ w, l = t.succ := ok w hw len t
  have x0 : init = X 0 := by funext i; fin_cases i <;> rfl
  have y0 : init = Y 0 0 := by funext i; fin_cases i <;> rfl
  have readx (i : Fin 4) (a : ℤ) :
      upd (g i) (u (f i)) (X a) = X (base u i + slope u i*a) := by
    have hg : g i = 0 := by fin_cases i <;> rfl
    have hf : f i = i := by fin_cases i <;> rfl
    rw [hg,hf,updX]
  have ready (i : Fin 4) (hi : i ≠ 3) (c : ℤ) :
      upd (j i) (v (h i)) (Y c 0) = Y (base v i + slope v i*c) 0 := by
    have hj : j i = 0 := by fin_cases i <;> first | rfl | exact (hi rfl).elim
    have hh : h i = i := by fin_cases i <;> first | rfl | exact (hi rfl).elim
    rw [hj,hh,updY]
  have sx (i : Fin 4) : scan f g u [i] = X (base u i) := by
    change upd (g i) (u (f i)) init = _
    rw [x0,readx,mul_zero,add_zero]
  have sy (i : Fin 4) (hi : i ≠ 3) : scan h j v [i] = Y (base v i) 0 := by
    change upd (j i) (v (h i)) init = _
    rw [y0,ready i hi,mul_zero,add_zero]
  have singleton (i : Fin 4) (hi : i ≠ 3) (t : Fin 3) :
      F t (base u i) (base v i) 0 ≠ 0 ↔ i = t.succ := by
    have r := check [i] (by fin_cases i <;> decide) (by simp) t
    rw [sx,sy i hi] at r
    simp only [List.mem_singleton,forall_eq] at r
    exact r
  have bad (i k : Fin 4) (ne : i ≠ k) (t : Fin 3) :
      result t (X (base u k + slope u k*base u i))
        (upd (j k) (v (h k)) (scan h j v [i])) = 0 := by
    have hw : [i,k].count 0 ≤ 1 := by
      exact (by decide : ∀ i k : Fin 4, i ≠ k → [i,k].count 0 ≤ 1) i k ne
    have r := check [i,k] hw (by simp) t
    change result t (upd (g k) (u (f k)) (scan f g u [i]))
        (upd (j k) (v (h k)) (scan h j v [i])) ≠ 0 ↔ _ at r
    rw [sx,readx] at r
    by_contra hn
    have q := r.mp hn
    exact ne ((q i (by simp)).trans (q k (by simp)).symm)
  refine exclude_reader F (base u) (slope u) (base v) (slope v)
    (fun t => expand _ _ _) ?_ ?_ ?_ (singleton 1 (by decide)) (singleton 2 (by decide)) ?_ ?_ ?_
  · intro l c _
    simp only [F, shape]
    ring
  · have r := (check [] (by decide) (by decide) 2).mpr (by simp)
    change result 2 init init ≠ 0 at r
    exact (show result 2 (X 0) (Y 0 0) ≠ 0 from by rw [← x0,← y0]; exact r)
  · intro t
    by_contra hn
    exact (Fin.succ_ne_zero t) (((singleton 0 (by decide) t).mp hn).symm)
  · have r := (check [3] (by decide) (by decide) 2).mpr (by simp)
    rw [sx] at r
    change result 2 (X (base u 3)) (upd 3 (v 0) init) ≠ 0 at r
    rw [y0,upd3,mul_zero,add_zero] at r
    exact r
  · intro i k hi hk ne t
    have r := bad i k ne t
    rw [sy i hi,ready k hk] at r
    exact r
  · intro k hk t
    have r := bad k 3 hk t
    rw [sy k hk] at r
    change result t _ (upd 3 (v 0) (Y _ 0)) = 0 at r
    rw [upd3] at r
    exact r
