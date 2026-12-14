import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/- The second coordinate of the right scan stabilizes after 1.
   Compare the tests 1 and 10 to isolate the blank direction.
   A second comparison at 2 and 20 gives two distinct roots of
   an affine function, and 22 forces the left scan to stabilize. -/
namespace ShortScans

abbrev K := Fin 3
abbrev I := Fin 5
abbrev V := I → ℤ

theorem affine_zero (a b c d : ℤ) (ne : d ≠ c) (hc : a - b*c = 0)
    (hd : a - b*d = 0) : a = 0 ∧ b = 0 := by
  have e : b * (d - c) = 0 := by linear_combination hc - hd
  have z := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)
  exact ⟨by simpa [z] using hc,z⟩

def val (F : K → I → V) (t : K) (i : I) (y : ℤ) := F t i 0 - F t i 1 * y

theorem algebra (F : K → I → V) (a b c d w m n e : ℤ)
    (empty : ∀ t, val F t 0 0 ≠ 0)
    (blank : ∀ t, val F t 0 c - a * val F t 1 c = 0)
    (one : ∀ t, val F t 0 c - b * val F t 2 c ≠ 0 ↔ t = 0)
    (one0 : ∀ t, val F t 0 c - b * val F t 2 c - w * val F t 1 c = 0)
    (two : ∀ t, val F t 0 d - a * val F t 3 d ≠ 0 ↔ t = 1)
    (two0 : ∀ t, val F t 0 c - a * val F t 3 c - m * val F t 1 c = 0)
    (two2 : ∀ t, val F t 0 e - (a + m) * val F t 3 e ≠ 0 ↔ t = 1)
    (thirteen : val F 0 0 c - b * val F 0 2 c - w * val F 0 4 c = 0)
    (thirteen3 : val F 0 0 c - b * val F 0 2 c - (w + w*n) * val F 0 4 c = 0) :
    c ≠ 0 ∧ d ≠ c ∧ m = 0 ∧ n = 0 := by
  have pos := (one 0).mpr rfl
  have nw : w ≠ 0 := by
    intro z
    exact pos (by simpa [z] using one0 0)
  have f1 (t : K) (nt : t ≠ 0) : val F t 1 c = 0 := by
    have r : val F t 0 c - b * val F t 2 c = 0 := by
      by_contra hn
      exact nt ((one t).mp hn)
    have p : w * val F t 1 c = 0 := by linear_combination r - one0 t
    exact (mul_eq_zero.mp p).resolve_left nw
  have f0 (t : K) (nt : t ≠ 0) : val F t 0 c = 0 := by
    simpa only [f1 t nt,mul_zero,sub_zero] using blank t
  have nc : c ≠ 0 := by
    intro z
    exact empty 1 (by simpa [z] using f0 1 (by decide))
  have f3 (t : K) (nt : t ≠ 0) : val F t 0 c - a * val F t 3 c = 0 := by
    simpa only [f1 t nt,mul_zero,sub_zero] using two0 t
  have nd : d ≠ c := by
    intro z
    exact (two 1).mpr rfl (by rw [z]; exact f3 1 (by decide))
  have ne : e ≠ c := by
    intro eq
    have z := f0 1 (by decide)
    have h := f3 1 (by decide)
    have na : a ≠ 0 := by
      intro za
      have l : val F 2 0 d - a * val F 2 3 d = 0 := by
        by_contra hn
        exact (by decide : (2 : K) ≠ 1) ((two 2).mp hn)
      have hd : val F 2 0 d = 0 := by simpa [za] using l
      have pair := affine_zero _ _ _ _ nd (f0 2 (by decide)) hd
      exact empty 2 (by simp [val,pair.1])
    rw [z,zero_sub,neg_eq_zero] at h
    have ht := (mul_eq_zero.mp h).resolve_left na
    exact (two2 1).mpr rfl (by rw [eq,z,ht,mul_zero,sub_zero])
  have hm : m = 0 := by
    have l : val F 2 0 d - a * val F 2 3 d = 0 := by
      by_contra hn
      exact (by decide : (2 : K) ≠ 1) ((two 2).mp hn)
    have r : val F 2 0 e - (a + m) * val F 2 3 e = 0 := by
      by_contra hn
      exact (by decide : (2 : K) ≠ 1) ((two2 2).mp hn)
    let p : ℤ := F 2 0 0 - a * F 2 3 0
    let q : ℤ := F 2 0 1 - a * F 2 3 1
    have hd : p - q*d = 0 := by
      unfold p q
      simp only [val] at l
      linear_combination l
    have hc : p - q*c = 0 := by
      have t := f3 2 (by decide)
      unfold p q
      simp only [val] at t
      linear_combination t
    obtain ⟨ep,eq⟩ := affine_zero p q c d nd hc hd
    have he : val F 2 0 e - a * val F 2 3 e = 0 := by
      unfold p at ep
      unfold q at eq
      unfold val
      linear_combination ep - e * eq
    have m0 : m * val F 2 3 e = 0 := by linear_combination he - r
    have h2 : val F 2 3 e ≠ 0 := by
      intro z
      have hz : val F 2 0 e = 0 := by simpa [z] using he
      have pair := affine_zero _ _ _ _ ne (f0 2 (by decide)) hz
      exact empty 2 (by simp [val,pair.1])
    exact (mul_eq_zero.mp m0).resolve_right h2
  have hn : n = 0 := by
    have z : w * val F 0 4 c ≠ 0 := by
      intro h
      exact pos (by simpa [h] using thirteen)
    have u : w * val F 0 4 c * n = 0 := by linear_combination thirteen - thirteen3
    exact (mul_eq_zero.mp u).resolve_left z
  exact ⟨nc,nd,hm,hn⟩

abbrev C := Fin 4
def e : V := fun i => if i = 0 then 1 else 0
def f : C → C := ![0,1,0,0]
def g : C → C := ![0,1,2,3]
def h : C → C := ![0,0,2,0]
def j : C → C := ![0,0,0,3]
def dot := fun (p x : V) => ∑ i : Fin 5, p i * x i
def scan := fun (a b : C → C) (v : C → V) (w : List C) =>
  w.foldl (fun x l i => x i - (if i = Fin.succ (b l) then dot (v (a l)) x else 0)) e

def pair (x y : V) (F : K → I → V) (t : K) := ∑ i, x i * dot (F t i) y

def point (p q r s : ℤ) : V := ![1,-p,-q,-r,-s]
theorem start : e = point 0 0 0 0 := by
  funext i
  fin_cases i <;> simp [e,point]

theorem dot_point (a : V) (p q r s : ℤ) :
    dot a (point p q r s) = a 0 - a 1*p - a 2*q - a 3*r - a 4*s := by
  simp [dot,point,Fin.sum_univ_succ]
  ring

theorem pair_point (p q r s z : ℤ) (F : K → I → V) (t : K) :
    pair (point p q r s) (point z 0 0 0) F t =
      val F t 0 z - p * val F t 1 z - q * val F t 2 z - r * val F t 3 z - s * val F t 4 z := by
  simp only [pair,dot_point]
  simp [Fin.sum_univ_succ,val,point]
  ring

def step (a b : C → C) (v : C → V) (x : V) (l : C) : V :=
  fun i => x i - (if i = Fin.succ (b l) then dot (v (a l)) x else 0)

def changeBy (v : V) (p q r s : ℤ) := v 0 - v 1*p - v 2*q - v 3*r - v 4*s

theorem left0 (v : C → V) (p q r s : ℤ) :
    step f g v (point p q r s) 0 = point (p + changeBy (v 0) p q r s) q r s := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [f,g,point,changeBy]
  ring

theorem left1 (v : C → V) (p q r s : ℤ) :
    step f g v (point p q r s) 1 = point p (q + changeBy (v 1) p q r s) r s := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [f,g,point,changeBy]
  ring

theorem left2 (v : C → V) (p q r s : ℤ) :
    step f g v (point p q r s) 2 = point p q (r + changeBy (v 0) p q r s) s := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [f,g,point,changeBy]
  ring

theorem left3 (v : C → V) (p q r s : ℤ) :
    step f g v (point p q r s) 3 = point p q r (s + changeBy (v 0) p q r s) := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [f,g,point,changeBy]
  ring

theorem right0 (v : C → V) (p q r s : ℤ) :
    step h j v (point p q r s) 0 = point (p + changeBy (v 0) p q r s) q r s := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [h,j,point,changeBy]
  ring

theorem right1 (v : C → V) (p q r s : ℤ) :
    step h j v (point p q r s) 1 = point (p + changeBy (v 0) p q r s) q r s := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [h,j,point,changeBy]
  ring

theorem right2 (v : C → V) (p q r s : ℤ) :
    step h j v (point p q r s) 2 = point (p + changeBy (v 2) p q r s) q r s := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [h,j,point,changeBy]
  ring

theorem right3 (v : C → V) (p q r s : ℤ) :
    step h j v (point p q r s) 3 = point p q r (s + changeBy (v 0) p q r s) := by
  funext l
  fin_cases l <;> simp only [step,dot_point] <;> simp [h,j,point,changeBy]
  ring

def read (a b : C → C) (v : C → V) (w : List C) := w.foldl (step a b v) e
def obs (u v : C → V) (F : K → I → V) (w : List C) (t : K) :=
  pair (read f g u w) (read h j v w) F t

theorem solve (u v : C → V) (F : K → I → V)
    (h0 : (1 - v 0 1) * v 0 0 = 0)
    (ok : ∀ w : List C, w ∈ [[],[0],[1],[1,0],[2],[2,0],[2,2],[1,3],[1,3,3]] →
      w.count 0 ≤ 1 → w.length ≤ 3 → ∀ t : K, obs u v F w t ≠ 0 ↔ ∀ l ∈ w, l = t.succ) :
    v 0 1 = 1 ∧ v 0 0 ≠ 0 ∧ v 2 0 ≠ v 0 0 ∧
      dot (u 0) (read f g u [2]) = 0 ∧ dot (u 0) (read f g u [3]) = 0 := by
  let a := u 0 0
  let b := u 1 0
  let c := v 0 0
  let d := v 2 0
  let w := a - u 0 2 * b
  let m := a - u 0 3 * a
  let n := 1 - u 0 4
  let z := d + (d - v 2 1 * d)
  have st : v 0 0 - v 0 1 * v 0 0 = 0 := by linear_combination h0
  have one_iff (t : K) : (1 : C) = t.succ ↔ t = 0 := by fin_cases t <;> decide
  have two_iff (t : K) : (2 : C) = t.succ ↔ t = 1 := by fin_cases t <;> decide
  have zero_neq (t : K) : (0 : C) ≠ t.succ := by fin_cases t <;> decide
  have empty (t : K) : val F t 0 0 ≠ 0 := by
    have e := ok [] (by decide) (by decide) (by decide) t
    simpa [obs,read,start,pair_point] using e
  have blank (t : K) : val F t 0 c - a * val F t 1 c = 0 := by
    have e := ok [0] (by decide) (by decide) (by decide) t
    simpa [obs,read,start,left0,right0,changeBy,pair_point,zero_neq,a,c] using e
  have one (t : K) : val F t 0 c - b * val F t 2 c ≠ 0 ↔ t = 0 := by
    have e := ok [1] (by decide) (by decide) (by decide) t
    simpa [obs,read,start,left1,right1,changeBy,pair_point,one_iff,b,c] using e
  have one0 (t : K) : val F t 0 c - b * val F t 2 c - w * val F t 1 c = 0 := by
    have e := ok [1,0] (by decide) (by decide) (by decide) t
    have l : val F t 0 c - w * val F t 1 c - b * val F t 2 c = 0 := by
      simpa [obs,read,start,left0,left1,right0,right1,changeBy,pair_point,zero_neq,
        st,w,a,b,c] using e
    linear_combination l
  have nc : c ≠ 0 := by
    intro zz
    have p := (one 0).mpr rfl
    have nw : w ≠ 0 := by
      intro q
      exact p (by simpa [q] using one0 0)
    have l : val F 1 0 c - b * val F 1 2 c = 0 := by
      by_contra hn
      exact (by decide : (1 : K) ≠ 0) ((one 1).mp hn)
    have k : w * val F 1 1 c = 0 := by linear_combination l - one0 1
    have q := (mul_eq_zero.mp k).resolve_left nw
    have g : val F 1 0 c = 0 := by simpa [q] using blank 1
    exact empty 1 (by simpa [zz] using g)
  have first : v 0 1 = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right nc)).symm
  have two (t : K) : val F t 0 d - a * val F t 3 d ≠ 0 ↔ t = 1 := by
    have e := ok [2] (by decide) (by decide) (by decide) t
    simpa [obs,read,start,left2,right2,changeBy,pair_point,two_iff,a,d] using e
  have two0 (t : K) : val F t 0 c - a * val F t 3 c - m * val F t 1 c = 0 := by
    have e := ok [2,0] (by decide) (by decide) (by decide) t
    have q : v 2 0 + (v 0 0 - v 2 0) = v 0 0 := by ring
    have l : val F t 0 c - m * val F t 1 c - a * val F t 3 c = 0 := by
      simpa [obs,read,start,left2,right2,left0,right0,changeBy,pair_point,zero_neq,
        first,q,a,c,m] using e
    linear_combination l
  have two2 (t : K) : val F t 0 z - (a + m) * val F t 3 z ≠ 0 ↔ t = 1 := by
    have e := ok [2,2] (by decide) (by decide) (by decide) t
    simpa [obs,read,start,left2,right2,changeBy,pair_point,two_iff,a,m,z,d] using e
  have thirteen : val F 0 0 c - b * val F 0 2 c - w * val F 0 4 c = 0 := by
    have e := ok [1,3] (by decide) (by decide) (by decide) 0
    simpa [obs,read,start,left1,right1,left3,right3,changeBy,pair_point,st,w,a,b,c] using e
  have thirteen3 : val F 0 0 c - b * val F 0 2 c - (w + w*n) * val F 0 4 c = 0 := by
    have e := ok [1,3,3] (by decide) (by decide) (by decide) 0
    have l : val F 0 0 c - b * val F 0 2 c -
        (w + (w - u 0 4 * w)) * val F 0 4 c = 0 := by
      simpa [obs,read,start,left1,right1,left3,right3,changeBy,pair_point,st,w,a,b,c] using e
    unfold n
    linear_combination l
  obtain ⟨_,nd,hm,hn⟩ := algebra F a b c d w m n z empty blank one one0 two two0 two2 thirteen thirteen3
  refine ⟨first,nc,nd,?_,?_⟩
  · simpa [read,start,left2,changeBy,dot_point,m,a] using hm
  · have l : u 0 0 - u 0 4 * u 0 0 = 0 := by
      unfold n at hn
      linear_combination u 0 0 * hn
    simpa [read,start,left3,changeBy,dot_point] using l

end ShortScans

theorem OG.S07abafe7bcc7a4fd5ce3ad2ea3da34e2 : let C := Fin 4
let V := Fin 5 → ℤ
let e : V := fun i => if i = 0 then 1 else 0
let f : C → C := ![0,1,0,0]
let g : C → C := ![0,1,2,3]
let h : C → C := ![0,0,2,0]
let j : C → C := ![0,0,0,3]
let dot := fun (p x : V) => ∑ i : Fin 5, p i * x i
let scan := fun (a b : C → C) (v : C → V) (w : List C) =>
  w.foldl (fun x l i => x i - (if i = Fin.succ (b l) then dot (v (a l)) x else 0)) e
∀ (u v : C → V) (F : Fin 3 → Fin 5 → V),
(1 - v 0 1) * v 0 0 = 0 → (  ∀ w : List C, w ∈ [[],[0],[1],[1,0],[2],[2,0],[2,2],[1,3],[1,3,3]] → w.count 0 ≤ 1 → w.length ≤ 3 → ∀ t : Fin 3,
    let x := scan f g u w
    let y := scan h j v w
    ((∑ i : Fin 5, x i * dot (F t i) y) ≠ 0 ↔ ∀ l ∈ w, l = t.succ)) → v 0 1 = 1 ∧ v 0 0 ≠ 0 ∧ v 2 0 ≠ v 0 0 ∧
  dot (u 0) (scan f g u [2]) = 0 ∧ dot (u 0) (scan f g u [3]) = 0 := by
  intro letters vec initial f g h j dot scan u v F h0 ok
  exact ShortScans.solve u v F h0 ok
