import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/- A two-letter obstruction for a forward two-dimensional reader
   paired with a reverse reader. No bound on the reverse dimension
   is needed in the linear algebra below.

   False colour 0 and a false blank give the same reverse state.
   They give independent forward states since the first score
   distinguishes them and the forward blank is nonzero.
   Appending colour 1 or 2 kills both words. Independence then
   kills the same reverse term paired with an arbitrary first
   forward state. Switching the blank to true leaves just a
   rank-one update, which cannot supply the two diagonal scores. -/

namespace ReverseObstruction

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

def act {n : ℕ} (T : Mat n) (x : Vec n) : Vec n :=
  fun i => ∑ j, T i j * x j

def score {n : ℕ} (C : Fin 2 → Fin n → ℤ) (x : Vec 2) (y : Vec n) :=
  ∑ i, ∑ j, C i j * x i * y j

def linear (f : Vec 2 → ℤ) :=
  ∀ (a b : ℤ) (x y : Vec 2), f (a • x + b • y) = a * f x + b * f y

lemma score_linear {n : ℕ} (C : Fin 2 → Fin n → ℤ) (y : Vec n) :
    linear (fun x => score C x y) := by
  intro a b x z
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma act_linear {n : ℕ} (C : Fin 2 → Fin n → ℤ) (y : Vec n) (Q : Mat 2) :
    linear (fun x => score C (act Q x) y) := by
  intro a b x z
  have eq : act Q (a • x + b • z) = a • act Q x + b • act Q z := by
    funext i
    simp only [act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [eq]
  exact score_linear C y a b _ _

lemma span_two (p q : Vec 2) (f g : Vec 2 → ℤ) (hf : linear f) (hg : linear g)
    (fp : f p ≠ 0) (fq : f q = 0) (nq : q ≠ 0)
    (gp : g p = 0) (gq : g q = 0) (z : Vec 2) : g z = 0 := by
  let D := p 0*q 1 - p 1*q 0
  have nz : D ≠ 0 := by
    intro he
    have pair : p 0*q 1 = p 1*q 0 := sub_eq_zero.mp he
    apply nq
    funext i
    have e : q i • p + (0:ℤ) • q = p i • q + (0:ℤ) • q := by
      simp only [zero_smul,add_zero]
      funext j
      fin_cases i <;> fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul] <;>
        first | ring1 | exact (mul_comm _ _).trans pair | exact (mul_comm _ _).trans pair.symm
    have a := congrArg f e
    rw [hf,hf,fq] at a
    have h : q i * f p = 0 := by simpa using a
    exact (mul_eq_zero.mp h).resolve_right fp
  have comb : D • z + (0:ℤ) • q =
      (z 0*q 1-z 1*q 0) • p + (p 0*z 1-p 1*z 0) • q := by
    funext i
    fin_cases i <;> simp [D] <;> ring
  have h := congrArg g comb
  rw [hg,hg,gp,gq] at h
  have t : D * g z = 0 := by simpa using h
  exact (mul_eq_zero.mp t).resolve_left nz

lemma rank_change {n : ℕ} (R T : Mat n) (u v : Vec n)
    (e : ∀ i j, T i j = R i j + u i*v j)
    (C : Fin 2 → Fin n → ℤ) (z : Vec 2) (y : Vec n) :
    score C z (act T y) = score C z (act R y) + score C z u * (∑ j, v j*y j) := by
  have update (i : Fin n) : act T y i = act R y i + u i * (∑ j, v j*y j) := by
    simp only [act,e,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [score,update,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]


-- The proof only needs the four false/true label matrices featured
-- here. It applies unchanged to all layouts with first rank zero on
-- colours 1 and 2, and second rank zero on colour 0.
abbrev L := Option (Fin 3) × Bool
abbrev blank : L := (none,false)
abbrev good : L := (none,true)
def col (i : Fin 3) : L := (some i,false)

def run {n : ℕ} (A : L → Mat n) (x : Vec n) (w : List L) :=
  w.foldl (fun t l => act (A l) t) x

lemma impossible {n : ℕ} (A : L → Mat 2) (B : L → Mat n)
    (x : Vec 2) (y : Vec n) (C : Fin 3 → Fin 2 → Fin n → ℤ)
    (u v : Vec n) (update : ∀ i j, B good i j = B blank i j + u i*v j)
    (one : A (col 1) = A blank) (two : A (col 2) = A blank)
    (zero : B (col 0) = B blank)
    (valid : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
      (score (C c) (run A x w) (run B y w.reverse) ≠ 0 ↔
         ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) : False := by
  let Q := A blank
  let R := B blank
  let p := act (A (col 0)) x
  let q := act Q x
  let t := act (A good) x
  let z := act Q t
  let f := fun w => score (C 0) w (act R y)
  have fp : f p ≠ 0 := by
    have h := (valid [col 0] (by decide) 0).mpr (by simp [col])
    change score (C 0) p (act (B (col 0)) y) ≠ 0 at h
    rw [zero] at h
    exact h
  have fq : f q = 0 := by
    by_contra he
    have bad := (valid [blank] (by decide) 0).mp he
    simp [blank] at bad
  have nq : q ≠ 0 := by
    intro he
    have h := (valid [col 1] (by decide) 1).mpr (by simp [col])
    change score (C 1) (act (A (col 1)) x) (act (B (col 1)) y) ≠ 0 at h
    rw [one] at h
    change score (C 1) q _ ≠ 0 at h
    apply h
    rw [he]
    simp [score]
  let w := fun b => act (B (col b)) y
  let r := fun b => ∑ j, v j * w b j
  have table (c b : Fin 3) (hc : 0 ≠ c) (ab : A (col b) = Q) :
      (score (C c) z u * r b ≠ 0 ↔ b = c) := by
    let g := fun a => score (C c) (act Q a) (act R (w b))
    have gp : g p = 0 := by
      have hh := valid [col 0, col b] (by simp [col]) c
      change (score (C c) (act (A (col b)) p) (act (B (col 0)) (w b)) ≠ 0 ↔ _) at hh
      rw [ab,zero] at hh
      by_contra he
      have bad := hh.mp he
      simp [col,hc] at bad
    have gq : g q = 0 := by
      have hh := valid [blank, col b] (by simp [col,blank]) c
      change (score (C c) (act (A (col b)) q) (act R (w b)) ≠ 0 ↔ _) at hh
      rw [ab] at hh
      by_contra he
      have bad := hh.mp he
      simp [col,blank] at bad
    have vanished : score (C c) z (act R (w b)) = 0 :=
      span_two p q f g (score_linear _ _) (act_linear _ _ _) fp fq nq gp gq t
    have hh := valid [good,col b] (by simp [col,good]) c
    change (score (C c) (act (A (col b)) t) (act (B good) (w b)) ≠ 0 ↔ _) at hh
    rw [ab,rank_change R (B good) u v update (C c) z (w b),vanished,zero_add] at hh
    simpa [good,col,r] using hh
  have pos := (table 1 1 (by decide) one).mpr rfl
  have pos' := (table 2 2 (by decide) two).mpr rfl
  have n1 : score (C 1) z u ≠ 0 := left_ne_zero_of_mul pos
  have n2 : r 2 ≠ 0 := right_ne_zero_of_mul pos'
  exact (by decide : (2 : Fin 3) ≠ 1) ((table 1 2 (by decide) two).mp (mul_ne_zero n1 n2))

end ReverseObstruction

open ReverseObstruction in
set_option maxHeartbeats 1500000 in
theorem OG.S75fd926b8dd376ec10c4abc5957cbc67 : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 87 + 63) % 220) 0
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
¬ ∃ (A : L → M 2) (B : L → M 3) (x : V 2) (y : V 3) (C : Fin 3 → Fin 2 → Fin 3 → ℤ),
  fit 2 A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit 3 B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 3, C c i j * run 2 A x w i * run 3 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro V M Letters z d tab fit run
  rintro ⟨A,B,x,y,C,hA,hB,valid⟩
  obtain ⟨_,_,_,ha⟩ := hA
  obtain ⟨u,v,upd,hb⟩ := hB
  have code : z = 981 := by unfold z; decide +kernel
  have aeq (b : Fin 3) (r : tab [2,2,2,1,1,1,1,0,0,0] b = 0) :
      A (col b) = A blank := by
    obtain ⟨a,t,h,hcol⟩ := ha b
    funext i j
    simpa [r,col,blank] using (hcol i j).1
  have beq : B (col 0) = B blank := by
    obtain ⟨a,t,h,hcol⟩ := hb 0
    have r : tab [0,0,0,1,1,1,1,2,2,2] 0 = 0 := by unfold tab d; rw [code]; decide
    funext i j
    simpa [r,col,blank] using (hcol i j).1
  exact impossible A B x y C u v upd (aeq 1 (by unfold tab d; rw [code]; decide))
    (aeq 2 (by unfold tab d; rw [code]; decide)) beq valid
