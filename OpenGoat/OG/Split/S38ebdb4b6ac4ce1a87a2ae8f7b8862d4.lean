import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.LinearCombination

namespace Layout74

private abbrev I := Fin 3
private abbrev V := I → ℤ
private abbrev M := I → I → ℤ
private abbrev L := Option I × Bool
private abbrev Forms := I → Fin 2 → V

private def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
private def run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
private def out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i

private abbrev red : L := (some 0,false)
private abbrev blue : L := (some 1,false)
private abbrev blank : L := (none,false)
private abbrev flag : L := (none,true)
private def reader (D : M) (u v a b : V) (t : ℤ) (e : L) (i j : I) :=
  D i j + (if e.1 = some 2 then a i * b j else 0) +
      (if e.2 = true then (u i + (if e.1 = some 2 then t * a i else 0)) * v j else 0)

private def score (P Q : Forms) (c : I) (x y : V) := ∑ k : Fin 2, out P c x k * out Q c y k
private def test (A B : L → M) (x y : V) (P Q : Forms) :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : I,
    (score P Q c (run A x w) (run B y w) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)
private def step (H : M) (z : V) : V := fun i => ∑ j, H i j * z j



private def pairing (f x : V) : ℤ := ∑ i, f i * x i

private def vol (x y z : V) : ℤ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) -
  y 0 * (x 1 * z 2 - x 2 * z 1) +
  z 0 * (x 1 * y 2 - x 2 * y 1)

private theorem cramer (f x y z w : V) :
    vol x y z * pairing f w =
      vol w y z * pairing f x + vol x w z * pairing f y + vol x y w * pairing f z := by
  simp only [vol, pairing, Fin.sum_univ_three]
  ring

private theorem mix_det (f g h x y z : V)
    (fx : pairing f x ≠ 0) (gy : pairing g y ≠ 0) (hz : pairing h z ≠ 0)
    (fy : pairing f y = 0) (fz : pairing f z = 0) (gz : pairing g z = 0) :
    vol x y z ≠ 0 := by
  let w : V := ![g 1*h 2-g 2*h 1, g 2*h 0-g 0*h 2, g 0*h 1-g 1*h 0]
  have e : vol w y z = pairing g y * pairing h z - pairing g z * pairing h y := by
    simp [vol,w,pairing,Fin.sum_univ_three]
    ring
  have nz : vol w y z ≠ 0 := by
    rw [e,gz,zero_mul,sub_zero]
    exact mul_ne_zero gy hz
  intro he
  have a := cramer f x y z w
  simp only [fy,fz,he,mul_zero,zero_mul,add_zero] at a
  exact mul_ne_zero nz fx a.symm

private theorem one_dim (f g h : V) (y W E : V)
    (fy : pairing f y ≠ 0) (fw : pairing f W = 0) (fe : pairing f E = 0)
    (gw : pairing g W ≠ 0) (ge : pairing g E = 0) (he : pairing h E ≠ 0)
    (r : V) (rw' : pairing r W = 0) (re : pairing r E = 0) (z : V) :
    pairing r z * pairing f y = pairing r y * pairing f z := by
  have det := mix_det f g h y W E fy gw he fw fe ge
  have fr := cramer f y W E z
  have rr := cramer r y W E z
  simp only [fw,fe,mul_zero,add_zero] at fr
  simp only [rw',re,mul_zero,add_zero] at rr
  apply mul_left_cancel₀ det
  linear_combination pairing f y * rr - pairing r y * fr

private def lrow (P Q : Forms) (c : I) (y : V) : V :=
  fun i => ∑ k, P c k i * out Q c y k
private def rrow (P Q : Forms) (c : I) (x : V) : V :=
  fun i => ∑ k, out P c x k * Q c k i

private theorem lscore (P Q : Forms) (c : I) (x y : V) :
    pairing (lrow P Q c y) x = score P Q c x y := by
  simp only [pairing,lrow,score,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold out
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_right_comm _ _ _)

private theorem rscore (P Q : Forms) (c : I) (x y : V) :
    pairing (rrow P Q c x) y = score P Q c x y := by
  simp only [pairing,rrow,score,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  exact (Finset.mul_sum _ _ _).symm

private theorem combine (g u v : V) (m : ℤ) :
    pairing g (fun i => u i + v i * m) = pairing g u + pairing g v * m := by
  simp only [pairing, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

private theorem ordinary (D : M) (u v a b : V) (t : ℤ) (z : V) (l : Option I) (h : l ≠ some 2) :
    run (reader D u v a b t) z [(l,false)] = step D z := by
  funext i
  simp [run,reader,h,step]

private theorem flagged (D : M) (u v a b : V) (t : ℤ) (z : V) (l : Option I) (h : l ≠ some 2) :
    run (reader D u v a b t) z [(l,true)] = fun i => step D z i + u i * pairing v z := by
  funext i
  simp [run,reader,h,step,pairing,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]


-- Two right states can be separated without dividing any integers.
-- If every response to a blank also vanished at the flagged right
-- state, the two nonzero diagonal entries would come from one product.
private theorem separate_states (A : L → M) (D : M) (u v a b : V) (t : ℤ)
    (x y : V) (P Q : Forms) (fits : fit A ![2,2,1] ![2,0,0])
    (ok : test A (reader D u v a b t) x y P Q) :
    let B := reader D u v a b t
    let E := run B y [red,red]
    let W := run B y [red,flag]
    (∃ g : V, pairing g E = 0 ∧ pairing g W ≠ 0) ∧
    (run A x [red,blank] ≠ 0 ∨ run A x [blue,blank] ≠ 0) := by
  let B := reader D u v a b t
  let E := run B y [red,red]
  let W := run B y [red,flag]
  let X := run A x [red]
  let Y := run A x [blue]
  let H := fun z => run A z [blank]
  let T := fun z => run A z [flag]
  have r : B red = D := by funext i j; simp [B,reader,red]
  have l : B blue = D := by funext i j; simp [B,reader,blue]
  have s : B blank = D := by funext i j; simp [B,reader,blank]
  have m0 : score P Q 0 (T X) W ≠ 0 :=
    (ok [red,flag] (by decide) (by decide) 0).mpr (by simp [red,flag])
  have m1 : score P Q 1 (T Y) W ≠ 0 := by
    have e : run B y [blue,flag] = W := by
      simp only [W,run,List.foldl_cons,List.foldl_nil,l,r]
    rw [← e]
    exact (ok [blue,flag] (by decide) (by decide) 1).mpr (by simp [blue,flag])
  have cross : score P Q 1 (T X) W = 0 := by
    by_contra hn
    have no := (ok [red,flag] (by decide) (by decide) 1).mp hn red (by simp)
    simp at no
  have vanish (c : I) (z : V) (hz : z = X ∨ z = Y) : score P Q c (H z) E = 0 := by
    by_contra hn
    rcases hz with rfl|rfl
    · have h : run B y [red,blank] = E := by
        simp only [E,run,List.foldl_cons,List.foldl_nil,s,r]
      rw [← h] at hn
      have no := (ok [red,blank] (by decide) (by decide) c).mp hn blank (by simp)
      simp at no
    · have h : run B y [blue,blank] = E := by
        simp only [E,run,List.foldl_cons,List.foldl_nil,s,r,l]
      rw [← h] at hn
      have no := (ok [blue,blank] (by decide) (by decide) c).mp hn blank (by simp)
      simp at no
  obtain ⟨p,q,pq,_⟩ := fits
  have jump (c : I) (z : V) : score P Q c (T z) W =
      score P Q c (H z) W + score P Q c p W * pairing q z := by
    have h : T z = fun i => H z i + p i * pairing q z := by
      funext i
      simp only [T,H,flag,blank,run,List.foldl_cons,List.foldl_nil,pq,pairing,
        add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [← lscore,h,combine]
  have detect : ∃ (c : I) (z : V), (z = X ∨ z = Y) ∧ score P Q c (H z) W ≠ 0 := by
    by_contra hn
    have u0 (c : I) : score P Q c (H X) W = 0 := by
      by_contra h
      exact hn ⟨c,X,.inl rfl,h⟩
    have u1 : score P Q 1 (H Y) W = 0 := by
      by_contra h
      exact hn ⟨1,Y,.inr rfl,h⟩
    rw [jump,u0,zero_add] at cross m0
    rw [jump,u1,zero_add] at m1
    exact mul_ne_zero (mul_ne_zero_iff.mp m1).1 (mul_ne_zero_iff.mp m0).2 cross
  obtain ⟨c,z,hz,h⟩ := detect
  refine ⟨⟨rrow P Q c (H z), by rw [rscore]; exact vanish c z hz,
    by rw [rscore]; exact h⟩, ?_⟩
  have nonzero : H z ≠ 0 := by
    intro he
    apply h
    rw [← lscore,he]
    simp [pairing]
  rcases hz with h'|h'
  · rw [h'] at nonzero
    exact .inl nonzero
  · rw [h'] at nonzero
    exact .inr nonzero


-- The three tests on the left have a triangular matrix on X, Y, Z.
-- Cramer's rule then excludes any nonzero vector missed by all three.
private theorem kill_triangular (f g h X Y Z W : V)
    (fx : pairing f X ≠ 0) (gy : pairing g Y ≠ 0) (hz : pairing h Z ≠ 0)
    (fy : pairing f Y = 0) (fz : pairing f Z = 0) (gz : pairing g Z = 0)
    (fw : pairing f W = 0) (gw : pairing g W = 0) (hw : pairing h W = 0) :
    W = 0 := by
  have det := mix_det f g h X Y Z fx gy hz fy fz gz
  have vx : vol W Y Z = 0 := by
    have r := cramer f X Y Z W
    rw [fw,fy,fz,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at r
    exact (mul_eq_zero.mp r.symm).resolve_right fx
  have vy : vol X W Z = 0 := by
    have r := cramer g X Y Z W
    rw [gw,vx,gz,mul_zero,zero_mul,mul_zero,zero_add,add_zero] at r
    exact (mul_eq_zero.mp r.symm).resolve_right gy
  have vz : vol X Y W = 0 := by
    have r := cramer h X Y Z W
    rw [hw,vx,vy,mul_zero,zero_mul,zero_mul,zero_add,zero_add] at r
    exact (mul_eq_zero.mp r.symm).resolve_right hz
  have van (p : V) : pairing p W = 0 := by
    have r := cramer p X Y Z W
    simp only [vx,vy,vz,zero_mul,add_zero] at r
    exact (mul_eq_zero.mp r).resolve_left det
  funext i
  simpa [pairing] using van (fun j => if i = j then 1 else 0)

-- After a coloured deletion, a blank must kill the whole left state.
-- On the right, red, blue and blank induce D. For green's output the
-- right flag is invisible, so two deletions supply the third pivot.
private theorem kill_flag (A : L → M) (D : M) (u v a b : V) (t : ℤ)
    (x y : V) (P Q : Forms) (ok : test A (reader D u v a b t) x y P Q)
    (zero : ∀ z, score P Q 2 z u = 0) (k : I) :
    run A x [(some k,true),blank] = 0 := by
  let e : L := (some k,true)
  let B := reader D u v a b t
  let s := run B y [e]
  let R (c : I) := lrow P Q c (step D s)
  let state (l : L) := run A x [e,l]
  have ordinaryTest (l : Option I) (hl : l ≠ some 2) (c : I) :
      pairing (R c) (state (l,false)) ≠ 0 ↔ l = some c := by
    have valid : ([e,(l,false)].filter fun d => d.1.isNone).length ≤ 1 := by
      cases l <;> simp [e]
    have r := ok [e,(l,false)] valid (by simp) c
    change score P Q c (state (l,false)) (run (reader D u v a b t) s [(l,false)]) ≠ 0 ↔ _ at r
    rw [ordinary D u v a b t s l hl] at r
    unfold R
    rw [lscore]
    simpa [e] using r
  have green : pairing (R 2) (state flag) ≠ 0 := by
    have r := (ok [e,flag] (by simp [e,flag]) (by simp) 2).mpr (by simp [e,flag])
    change score P Q 2 (state flag) (run (reader D u v a b t) s [(none,true)]) ≠ 0 at r
    have zu : pairing (rrow P Q 2 (state flag)) u = 0 := by rw [rscore,zero]
    rw [flagged D u v a b t s none (by decide), ← rscore, combine, zu, zero_mul,
      add_zero,rscore] at r
    unfold R
    rw [lscore]
    exact r
  have miss (l : Option I) (hl : l ≠ some 2) (c : I) (hc : l ≠ some c) :
      pairing (R c) (state (l,false)) = 0 := by
    by_contra hn
    exact hc ((ordinaryTest l hl c).mp hn)
  exact kill_triangular (R 2) (R 0) (R 1) (state flag) (state red) (state blue)
    (state blank) green
    ((ordinaryTest (some 0) (by decide) 0).mpr rfl)
    ((ordinaryTest (some 1) (by decide) 1).mpr rfl)
    (miss (some 0) (by decide) 2 (by decide))
    (miss (some 1) (by decide) 2 (by decide))
    (miss (some 1) (by decide) 0 (by decide))
    (miss none (by decide) 2 (by decide))
    (miss none (by decide) 0 (by decide))
    (miss none (by decide) 1 (by decide))

-- The third output has a two-dimensional right kernel. Use the empty
-- input as a pivot to express it as a product of two integer forms.
private theorem factor (A : L → M) (D : M) (u v a b : V) (t : ℤ)
    (x y : V) (P Q : Forms) (fits : fit A ![2,2,1] ![2,0,0])
    (ok : test A (reader D u v a b t) x y P Q)
    (e0 : ∀ i, lrow P Q 2 (run (reader D u v a b t) y [red,red]) i = 0)
    (w0 : ∀ i, lrow P Q 2 (run (reader D u v a b t) y [red,flag]) i = 0) :
    let B := reader D u v a b t
    let E := run B y [red,red]
    ∃ p q : V, pairing q E = 0 ∧ pairing q u = 0 ∧
      pairing p (run A x [red]) = 0 ∧ pairing p (run A x [blue]) = 0 ∧
      (∀ k : I, run A x [(some k,true),blank] = 0) ∧
      (run A x [red,blank] ≠ 0 ∨ run A x [blue,blank] ≠ 0) ∧
      (∀ l r, score P Q 2 l r ≠ 0 ↔ pairing p l * pairing q r ≠ 0) := by
  let B := reader D u v a b t
  let d := run B y [red]
  let E := run B y [red,red]
  let W := run B y [red,flag]
  let p := lrow P Q 2 y
  let q := rrow P Q 2 x
  have vanish (r : V) (e : ∀ i, lrow P Q 2 r i = 0) (z : V) :
      pairing (rrow P Q 2 z) r = 0 := by
    rw [rscore,← lscore]
    simp [pairing,e]
  have e (z : V) : pairing (rrow P Q 2 z) E = 0 := vanish _ e0 z
  have w (z : V) : pairing (rrow P Q 2 z) W = 0 := vanish _ w0 z
  obtain ⟨⟨g,ge,gw⟩,nonzero⟩ := separate_states A D u v a b t x y P Q fits ok
  have base : score P Q 2 x y ≠ 0 := (ok [] (by decide) (by decide) 2).mpr (by simp)
  have fy : pairing q y ≠ 0 := by rw [show pairing q y = _ from rscore P Q 2 x y]; exact base
  let h := rrow P Q 0 (run A x [red,red])
  have he : pairing h E ≠ 0 := by
    dsimp only [h]
    rw [rscore]
    exact (ok [red,red] (by decide) (by decide) 0).mpr (by simp [red])
  have prod (l r : V) : score P Q 2 l r ≠ 0 ↔ pairing p l * pairing q r ≠ 0 := by
    have r0 := one_dim q g h y W E fy (w x) (e x) gw ge he (rrow P Q 2 l) (w l) (e l) r
    rw [rscore P Q 2 l r,rscore P Q 2 l y] at r0
    dsimp only [p]
    rw [lscore,← r0,mul_ne_zero_iff,and_iff_left fy]
  have eD : E = step D d := ordinary D u v a b t d (some 0) (by decide)
  have wD : W = fun i => E i + u i * pairing v d := by
    rw [eD]
    exact flagged D u v a b t d none (by decide)
  have nz : pairing v d ≠ 0 := by
    intro hz
    apply gw
    change pairing g W = 0
    rw [wD,combine,hz,mul_zero,add_zero]
    exact ge
  have annihilates (z : V) : pairing (rrow P Q 2 z) u = 0 := by
    have m := w z
    rw [wD,combine,e,zero_add] at m
    exact (mul_eq_zero.mp m).resolve_right nz
  have killed := kill_flag A D u v a b t x y P Q ok
    (fun z => by rw [← rscore]; exact annihilates z)
  have qd : pairing q (step D y) ≠ 0 := by
    have good := (ok [flag] (by decide) (by decide) 2).mpr (by simp [flag])
    have m := (mul_ne_zero_iff.mp ((prod _ _).mp good)).2
    change pairing q (run (reader D u v a b t) y [(none,true)]) ≠ 0 at m
    rw [flagged D u v a b t y none (by decide),combine,
      show pairing q u = 0 from annihilates x,zero_mul,add_zero] at m
    exact m
  have drop (c : I) (hc : c ≠ 2) : pairing p (run A x [(some c,false)]) = 0 := by
    by_contra hn
    have qr : pairing q (run (reader D u v a b t) y [(some c,false)]) ≠ 0 := by
      rw [ordinary D u v a b t y (some c) (by simpa using hc)]
      exact qd
    have no := (ok [(some c,false)] (by simp) (by simp) 2).mp
      ((prod _ _).mpr (mul_ne_zero hn qr)) (some c,false) (by simp)
    exact hc (Option.some.inj (no.resolve_left (by simp)))
  exact ⟨p,q,e x,annihilates x,drop 0 (by decide),drop 1 (by decide),killed,nonzero,prod⟩


-- The two ordinary colours have the same right state. Their selectors
-- separate the two left states, and a third row detects the start.
private theorem basis74 (A : L → M) (D : M) (u v a b : V) (t : ℤ)
    (x y : V) (P Q : Forms) (ok : test A (reader D u v a b t) x y P Q)
    (p : V) (px : pairing p x ≠ 0) (p0 : pairing p (run A x [red]) = 0)
    (p1 : pairing p (run A x [blue]) = 0) :
    vol x (run A x [red]) (run A x [blue]) ≠ 0 := by
  have hit (i : I) (hi : i ≠ 2) (c : I) :
      pairing (lrow P Q c (step D y)) (run A x [(some i,false)]) ≠ 0 ↔ i = c := by
    have h : some i ≠ some (2 : I) := fun e => hi (Option.some.inj e)
    have r := ok [(some i,false)] (by simp) (by simp) c
    rw [ordinary D u v a b t y (some i) h] at r
    rw [lscore]
    simpa using r
  refine mix_det p (lrow P Q 0 (step D y)) (lrow P Q 1 (step D y))
    x (run A x [red]) (run A x [blue]) px ((hit 0 (by decide) 0).mpr rfl)
    ((hit 1 (by decide) 1).mpr rfl) p0 p1 ?_
  by_contra hn
  exact (by decide : (1 : I) ≠ 0) ((hit 1 (by decide) 0).mp hn)

end Layout74

open Layout74

-- The two remaining tests now require just one product for the third
-- colour. The split records whether the left blank kills the red state.
theorem OG.Split.S38ebdb4b6ac4ce1a87a2ae8f7b8862d4 :
    (let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
¬ ∃ (A : L → M) (D : M) (u v a b : V) (t : ℤ) (x y : V) (P Q : I → Fin 2 → V) (p q : V),
  let B : L → M := fun (e : L) (i j : I) => D i j + (if e.1 = some 2 then a i * b j else 0) +
      (if e.2 = true then (u i + (if e.1 = some 2 then t * a i else 0)) * v j else 0)
  let R : L := (some 0,false)
  let S : L := (some 1,false)
  let N : L := (none,false)
  let X := run A x [R]
  let Y := run A x [S]
  let m := fun f z : V => ∑ i, f i * z i
  (run A x [R,N] = 0 ∧ run A x [S,N] ≠ 0) ∧
  x 0 * (X 1*Y 2-X 2*Y 1) - X 0 * (x 1*Y 2-x 2*Y 1) + Y 0 * (x 1*X 2-x 2*X 1) ≠ 0 ∧
  m q (run B y [R,R]) = 0 ∧ m q u = 0 ∧ m p X = 0 ∧ m p Y = 0 ∧
  run A x [N] = 0 ∧ (∀ k : I, run A x [(some k,true),N] = 0) ∧
  fit A ![2,2,1] ![2,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    let l := run A x w
    let r := run B y w
    ((if c = 2 then m p l * m q r else ∑ k : Fin 2, out P c l k * out Q c r k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
    (let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
¬ ∃ (A : L → M) (D : M) (u v a b : V) (t : ℤ) (x y : V) (P Q : I → Fin 2 → V) (p q : V),
  let B : L → M := fun (e : L) (i j : I) => D i j + (if e.1 = some 2 then a i * b j else 0) +
      (if e.2 = true then (u i + (if e.1 = some 2 then t * a i else 0)) * v j else 0)
  let R : L := (some 0,false)
  let S : L := (some 1,false)
  let N : L := (none,false)
  let X := run A x [R]
  let Y := run A x [S]
  let m := fun f z : V => ∑ i, f i * z i
  (run A x [R,N] ≠ 0) ∧
  x 0 * (X 1*Y 2-X 2*Y 1) - X 0 * (x 1*Y 2-x 2*Y 1) + Y 0 * (x 1*X 2-x 2*X 1) ≠ 0 ∧
  m q (run B y [R,R]) = 0 ∧ m q u = 0 ∧ m p X = 0 ∧ m p Y = 0 ∧
  run A x [N] = 0 ∧ (∀ k : I, run A x [(some k,true),N] = 0) ∧
  fit A ![2,2,1] ![2,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    let l := run A x w
    let r := run B y w
    ((if c = 2 then m p l * m q r else ∑ k : Fin 2, out P c l k * out Q c r k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
    (let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
¬ ∃ (A : L → M) (D : M) (u v a b : V) (t : ℤ) (x y : V) (P Q : I → Fin 2 → V),
  let B : L → M := fun (e : L) (i j : I) => D i j + (if e.1 = some 2 then a i * b j else 0) +
      (if e.2 = true then (u i + (if e.1 = some 2 then t * a i else 0)) * v j else 0)
  (∀ i : Fin 3, (∑ k : Fin 2, P 2 k i * out Q 2 (run B y [(some 0,false),(some 0,false)]) k) = 0) ∧
  (run A x [(none,false)] = 0) ∧ (∀ i : Fin 3, (∑ k : Fin 2, P 2 k i * out Q 2 (run B y [(some 0,false),(none,true)]) k) = 0) ∧
  fit A ![2,2,1] ![2,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro zeroCase liveCase idx vec mat letters fits reading output
  rintro ⟨A,D,u,v,a,b,t,x,y,P,Q,h⟩
  let B := reader D u v a b t
  obtain ⟨e0,hx,w0,ha,valid⟩ := h
  have ok : test A B x y P Q := valid
  obtain ⟨p,q,qe,qu,px,py,killed,nz,prod⟩ :=
    factor A D u v a b t x y P Q ha ok e0 w0
  have pv := (mul_ne_zero_iff.mp ((prod x y).mp
    ((ok [] (by decide) (by decide) 2).mpr (by simp)))).1
  have det := basis74 A D u v a b t x y P Q ok p pv px py
  have reduced (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (len : w.length ≤ 2) (c : I) :
      (if c = 2 then pairing p (run A x w) * pairing q (run B y w)
       else score P Q c (run A x w) (run B y w)) ≠ 0 ↔
       ∀ e ∈ w, e.2 = true ∨ e.1 = some c := by
    split
    · next eq =>
        subst c
        exact (prod _ _).symm.trans (ok w hw len 2)
    · exact ok w hw len c
  by_cases z : run A x [red,blank] = 0
  · have sy := nz.resolve_left (not_not.mpr z)
    exact zeroCase ⟨A,D,u,v,a,b,t,x,y,P,Q,p,q,⟨z,sy⟩,det,qe,qu,px,py,hx,killed,ha,reduced⟩
  · exact liveCase ⟨A,D,u,v,a,b,t,x,y,P,Q,p,q,z,det,qe,qu,px,py,hx,killed,ha,reduced⟩
