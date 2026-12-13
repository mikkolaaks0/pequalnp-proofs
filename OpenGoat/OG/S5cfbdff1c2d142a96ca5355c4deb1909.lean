import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/- An ordinary blank and colour two agree on the left. The
   ordinary blank and colour zero agree on the right. Testing
   the middle colour then contradicts a single outer-product
   update. Words of length at most two suffice. -/
namespace ShortWords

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

abbrev V := Vec 2
abbrev M := Mat 2
abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev D : L := (none,false)
abbrev F (i : K) : L := (some i,false)

theorem scoreR (C : M) (x : V) : linear (fun y => score C x y) := by
  intro a b y z
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem actR (C : M) (x : V) (Q : M) :
    linear (fun y => score C x (act Q y)) := by
  intro a b y z
  have eq : act Q (a • y + b • z) = a • act Q y + b • act Q z := by
    funext i
    simp only [act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [eq]
  exact scoreR C x _ _ _ _

abbrev Reader := L → M

/- Directions in the integral plane, characterized by their
   vanishing linear forms. -/

def Step (P T : M) := ∃ u v : V, ∀ i j, T i j = P i j + u i*v j

def run (A : Reader) (x : V) (w : List L) :=
  w.foldl (fun t l => act (A l) t) x

def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private theorem eq_blank {A : L → M} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1

private theorem eq_single {A : L → M} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 1) : Step (A D) (A (F c)) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  refine ⟨a 0,b 0,fun i j => ?_⟩
  simpa [h,F,D,Fin.sum_univ_two] using (hb i j).1

/- Two colours agree with the ordinary blank on opposite sides. -/
theorem changeL (R T : M) (u v : V)
    (e : ∀ i j, T i j = R i j + u i*v j)
    (C : M) (x y : V) :
    score C (act T x) y = score C (act R x) y + score C u y * (∑ j, v j*x j) := by
  have update (i : Fin 2) : act T x i = act R x i + u i * (∑ j, v j*x j) := by
    simp only [act,e,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [score,update,mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem obstruction (f g h P T W : M) (x a b c d q t u v : V)
    (upd : ∀ i j, T i j = P i j + u i*v j)
    (pa : act P x = a)
    (f0 : score f a d ≠ 0) (fD : score f a b = 0) (f1 : score f c b = 0)
    (g1 : score g c b ≠ 0) (gD : score g a b = 0)
    (h2 : score h (act T x) q ≠ 0)
    (h0 : score h a d = 0) (hD : score h a b = 0) (h1 : score h c b = 0)
    (f00 : score f (act P a) t ≠ 0) (h00 : score h (act P a) t = 0)
    (f02 : score f (act T a) (act W d) = 0)
    (fD2 : score f (act T a) (act W b) = 0)
    (h02 : score h (act T a) (act W d) = 0)
    (hD2 : score h (act T a) (act W b) = 0)
    (y : V) (wq : act W y = q) : False := by
  have na : a ≠ 0 := by intro e; apply f0; rw [e]; simp [score]
  have nb : b ≠ 0 := by intro e; apply g1; rw [e]; simp [score]
  have fb := span_two c a _ _ (score_linear g b) (score_linear f b) g1 gD na f1 fD
  have hb := span_two c a _ _ (score_linear g b) (score_linear h b) g1 gD na h1 hD
  have ha := span_two d b _ _ (scoreR f a) (scoreR h a) f0 fD nb h0 hD q
  have hs := span_two t b _ _ (scoreR f (act P a)) (scoreR h (act P a))
    f00 (fb _) nb h00 (hb _) q
  have hz := span_two d b _ _ (scoreR f a) (actR h (act T a) W) f0 fD nb h02 hD2 y
  have fz := span_two d b _ _ (scoreR f a) (actR f (act T a) W) f0 fD nb f02 fD2 y
  change score h (act T a) (act W y) = 0 at hz
  change score f (act T a) (act W y) = 0 at fz
  rw [wq] at hz fz
  change score h a q = 0 at ha
  change score h (act P a) q = 0 at hs
  have h2orig := h2
  rw [changeL P T u v upd, pa, ha, zero_add] at h2
  rw [changeL P T u v upd, hs, zero_add] at hz
  have va := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero_iff.mp h2).1
  rw [changeL P T u v upd, va, mul_zero, add_zero] at fz
  have ft : score f (act P a) q ≠ 0 := by
    intro e
    have ne : score h (act T x) b = 0 := hb _
    have w := span_two q b _ _ (scoreR h (act T x)) (scoreR f (act P a))
      h2orig ne nb e (fb _) t
    exact f00 w
  exact ft fz

theorem opposite (A B : L → M) (x y : V) (C : K → M)
    (hA : A (F 2) = A D) (hB : B (F 0) = B D)
    (upd : ∃ u v : V, ∀ i j, A (F 1) i j = A D i j + u i * v j)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : K,
      (score (C c) (run A x w) (run B y w) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) : False := by
  obtain ⟨u,v,e⟩ := upd
  have yes (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (c : K) (hit : ∀ l ∈ w, l.2 = true ∨ l.1 = some c) :
      score (C c) (run A x w) (run B y w) ≠ 0 := (ok w hw hl c).mpr hit
  have no (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (hl : w.length ≤ 2) (c : K) (miss : ¬ ∀ l ∈ w, l.2 = true ∨ l.1 = some c) :
      score (C c) (run A x w) (run B y w) = 0 := by
    by_contra hn
    exact miss ((ok w hw hl c).mp hn)
  refine obstruction (C 2) (C 0) (C 1) (A D) (A (F 1)) (B (F 1)) x
    (act (A D) x) (act (B D) y) (act (A (F 0)) x) (act (B (F 2)) y)
    (act (B (F 1)) y) (act (B (F 2)) (act (B (F 2)) y)) u v e rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y rfl
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      yes [F 2] (by decide) (by decide) 2 (by simp [F])
  · exact no [D] (by decide) (by decide) 2 (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hB] using
      no [F 0] (by decide) (by decide) 2 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hB] using
      yes [F 0] (by decide) (by decide) 0 (by simp [F])
  · exact no [D] (by decide) (by decide) 0 (by simp [D])
  · exact yes [F 1] (by decide) (by decide) 1 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2] (by decide) (by decide) 1 (by simp [F])
  · exact no [D] (by decide) (by decide) 1 (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hB] using
      no [F 0] (by decide) (by decide) 1 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      yes [F 2,F 2] (by decide) (by decide) 2 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2,F 2] (by decide) (by decide) 1 (by simp [F])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2,F 1] (by decide) (by decide) 2 (by simp [F])
  · exact no [D,F 1] (by decide) (by decide) 2 (by simp [D])
  · simpa only [run,List.foldl_cons,List.foldl_nil,hA] using
      no [F 2,F 1] (by decide) (by decide) 1 (by simp [F])
  · exact no [D,F 1] (by decide) (by decide) 1 (by simp [D])

end ShortWords

open ShortWords

theorem OG.S5cfbdff1c2d142a96ca5355c4deb1909 : let I := Fin 2
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let z := ([622,842,500,722,320,632,862,520,732,330,641,920,530,742,333,644,932,540,760,411,652,0,543,771,422,661,111,551,811,432,664,211,610,822,441,710,222,621,841,444,721,311,631,861,511,731,322,640,882,522,741,332,643,922,532,752,410,651,962,542,762,421,660,110,550,810,431,663,210,600,821,440,700,221,620,832,443,720,310,630,852,510,730,321,633,872,521,740,331,642,921,531,751,400,650,942,541,761,420,654,100,544,772,430,662,200,552,820,433,666,220,611,831,442,711,300] : List ℕ).getD 92 0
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
  rintro ⟨A,B,x,y,C,hA,hB,valid⟩
  exact opposite A B x y C
    (eq_blank hA 2 (by unfold table digit layout; decide +kernel))
    (eq_blank hB 0 (by unfold table digit layout; decide +kernel))
    (eq_single hA 1 (by unfold table digit layout; decide +kernel))
    (fun w hw _ c => valid w hw c)
