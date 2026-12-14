import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic

/- Six suffixes suffice. Comparing a kept and deleted initial blank
   isolates the rank-one change in the reverse reader. This gives
   three tests on the forward state alone. The shared direction of
   two flag changes then forces two of the tests to vanish together.
   No rank or dimension bound on the state space is used. -/
namespace BlankProjection

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev V (α : Type) := α → ℤ
abbrev M (α : Type) := α → α → ℤ
variable {I J : Type} [Fintype I] [Fintype J]
abbrev F (i : K) : L := (some i, false)
abbrev G (i : K) : L := (some i, true)
abbrev D : L := (none, false)
abbrev U : L := (none, true)

def act (T : M I) (z : V I) : V I := fun i => ∑ j, T i j * z j
def dot (v z : V I) := ∑ i, v i * z i
def run (A : L → M I) (z : V I) (w : List L) :=
  w.foldl (fun t l => act (A l) t) z
def score (C : I → J → ℤ) (z : V I) (y : V J) := ∑ i, ∑ j, C i j * z i * y j
def shift (z u : V I) (t : ℤ) : V I := fun i => z i + t * u i

private theorem jump (R T : M I) (u v z : V I)
    (h : ∀ i j, R i j = T i j + u i * v j) :
    act R z = shift (act T z) u (dot v z) := by
  funext i
  simp only [act,shift,h,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,dot]
  rw [mul_comm (∑ j, v j * z j)]

private theorem act_shift (T : M I) (z u : V I) (t : ℤ) :
    act T (shift z u t) = shift (act T z) (act T u) t := by
  funext i
  simp only [act,shift,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

private theorem score_left (C : I → J → ℤ) (z u : V I) (y : V J) (t : ℤ) :
    score C (shift z u t) y = score C z y + t * score C u y := by
  simp only [score,shift,mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (C i j) t, mul_assoc]

private theorem score_right (C : I → J → ℤ) (z : V I) (y u : V J) (t : ℤ) :
    score C z (shift y u t) = score C z y + t * score C z u := by
  simp only [score,shift,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def good (w : List L) (c : K) := ∀ e ∈ w, e.2 = true ∨ e.1 = some c

def correct (A : L → M I) (B : L → M J) (x : V I) (y : V J) (C : K → I → J → ℤ) :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
    ∀ c : K, (score (C c) (run A x w) (run B y w.reverse) ≠ 0 ↔ good w c)

private theorem project (A : L → M I) (B : L → M J) (x : V I) (y : V J) (C : K → I → J → ℤ)
    (ha : act (A U) x = act (A D) x) (u v : V J) (hb : ∀ i j, B U i j = B D i j + u i * v j)
    (ok : correct A B x y C)
    (q : List L) (clean : (q.filter fun e => e.1.isNone) = []) (short : q.length ≤ 2)
    (r : K) (alive : good q r) (c : K) :
    score (C c) (run A (act (A D) x) q) u ≠ 0 ↔ good q c := by
  let z := run A (act (A D) x) q
  let t := run B y q.reverse
  have off (k : K) : score (C k) z (act (B D) t) = 0 := by
    have e := ok (D :: q) (by simp [D,clean]) (by simp only [List.length_cons]; omega) k
    simp only [List.reverse_cons,run,List.foldl_cons,List.foldl_append,List.foldl_nil] at e
    by_contra hn
    have h := e.mp hn D (by simp)
    simp at h
  have test (k : K) : dot v t * score (C k) z u ≠ 0 ↔ good q k := by
    have e := ok (U :: q) (by simp [U,clean]) (by simp only [List.length_cons]; omega) k
    simp only [List.reverse_cons,run,List.foldl_cons,List.foldl_append,List.foldl_nil,ha] at e
    change score (C k) z (act (B U) t) ≠ 0 ↔ good (U :: q) k at e
    rw [jump _ _ _ _ _ hb,score_right,off,zero_add] at e
    simpa [good,U] using e
  have hv := (mul_ne_zero_iff.mp ((test r).mpr alive)).1
  exact ⟨fun h => (test c).mp (mul_ne_zero hv h),
    fun h => (mul_ne_zero_iff.mp ((test c).mpr h)).2⟩

theorem obstruction (A : L → M I) (B : L → M J) (x : V I) (y : V J) (C : K → I → J → ℤ)
    (ha : act (A U) x = act (A D) x) (u v : V J) (hb : ∀ i j, B U i j = B D i j + u i * v j)
    (p : V I) (row : K → V I)
    (hc : ∀ i, i = 0 ∨ i = 1 → ∀ a b, A (G i) a b = A (F i) a b + p a * row i b)
    (ok : correct A B x y C) : False := by
  let s := act (A D) x
  let e (i : K) := act (A (F i)) s
  let w (i : K) := act (A (G i)) s
  let f (k : K) (z : V I) := score (C k) z u
  let g (k : K) (z : V I) := f k (act (A (F 0)) z)
  have w_eq (i : K) (hi : i = 0 ∨ i = 1) : w i = shift (e i) p (dot (row i) s) :=
    jump _ _ _ _ _ (hc i hi)
  have geq (k i : K) (hi : i = 0 ∨ i = 1) : g k (w i) = g k (e i) + dot (row i) s * g k p := by
    rw [w_eq i hi]
    unfold g f
    rw [act_shift,score_left]
  have test := project A B x y C ha u v hb ok
  have he : f 2 (e 0) = 0 := by
    by_contra hn
    have h := (test [F 0] (by rfl) (by decide) 0 (by simp [good,F]) 2).mp hn
    simp [good,F] at h
  have hw : f 2 (w 0) ≠ 0 :=
    (test [G 0] (by rfl) (by decide) 0 (by simp [good,G]) 2).mpr (by simp [good,G])
  rw [w_eq 0 (Or.inl rfl)] at hw
  change score (C 2) _ u ≠ 0 at hw
  rw [score_left,show score (C 2) (e 0) u = 0 from he,zero_add] at hw
  obtain ⟨ht,hp⟩ := mul_ne_zero_iff.mp hw
  have van (k : K) (hk : k ≠ 0) : g k (e 1) = 0 := by
    have zero : g k (e 0) = 0 := by
      by_contra hn
      have h := (test [F 0,F 0] (by rfl) (by decide) 0 (by simp [good,F]) k).mp hn
      exact hk (Option.some.inj ((h (F 0) (by simp)).resolve_left (by decide))).symm
    have vanish (i : K) : g k (w i) = 0 := by
      by_contra hn
      have h := (test [G i,F 0] (by rfl) (by simp) 0 (by simp [good,F,G]) k).mp hn
      exact hk (Option.some.inj ((h (F 0) (by simp)).resolve_left (by decide))).symm
    have h0 := geq k 0 (Or.inl rfl)
    rw [vanish,zero,zero_add] at h0
    have hg := (mul_eq_zero.mp h0.symm).resolve_left ht
    have h1 := geq k 1 (Or.inr rfl)
    rw [vanish,hg,mul_zero,add_zero] at h1
    exact h1.symm
  have final (k : K) (hk : k ≠ 0) :
      dot (row 0) (e 1) * score (C k) p u ≠ 0 ↔ (1 : K) = k := by
    have h := test [F 1,G 0] (by rfl) (by decide) 1 (by simp [good,F,G]) k
    change score (C k) (act (A (G 0)) (e 1)) u ≠ 0 ↔ _ at h
    rw [jump _ _ _ _ _ (hc 0 (Or.inl rfl)),score_left,
      show score (C k) (act (A (F 0)) (e 1)) u = 0 from van k hk,zero_add] at h
    simpa [good,F,G] using h
  have hd := (mul_ne_zero_iff.mp ((final 1 (by decide)).mpr rfl)).1
  exact (by decide : (1 : K) ≠ 2) ((final 2 (by decide)).mp (mul_ne_zero hd hp))

private theorem transpose_score (C : I → J → ℤ) (z : V I) (y : V J) :
    score (fun i j => C j i) y z = score C z y := by
  unfold score
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem swap (A : L → M I) (B : L → M J) (x : V I) (y : V J) (C : K → I → J → ℤ) (ok : correct A B x y C) :
    correct B A y x (fun k i j => C k j i) := by
  intro w hb hl c
  have h := ok w.reverse (by simpa [List.filter_reverse] using hb)
    (by simpa using hl) c
  rw [transpose_score]
  simpa [good] using h

end BlankProjection

open BlankProjection

theorem OG.Sb6088f627911d27332a2ba341e47a64d : let I := Fin 3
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
let step := fun (D : L → M) (z : V) (b : Bool) => run D z [(none,b)]
∀ (A B : L → M) (x y : V) (C : Fin 3 → M),
  A (none,true) ≠ A (none,false) → B (none,true) ≠ B (none,false) →
  fit A ![2,1,1] ![2,1,1] → fit B ![0,1,1] ![0,1,0] →
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
  step A x true ≠ step A x false → step B y true = step B y false → False := by
  intro I V M L fit run step B A y x C _ _ hB hA ok _ ha
  obtain ⟨p,q,_,colors⟩ := hA
  obtain ⟨u,v,hb,_⟩ := hB
  choose l r h eq using colors
  let row : Fin 3 → Fin 3 → ℤ := fun i b => q b +
    ∑ k : Fin 2, if k.val < ![0,1,0] i then h i k * r i k b else 0
  have shared : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      ∀ a b, A (G i) a b = A (F i) a b + p a * row i b := by
    intro i hi a b
    have same : (![0,1,0] : Fin 3 → ℕ) i = ![0,1,1] i := by
      rcases hi with rfl | rfl <;> rfl
    have hz (k : Fin 2) : ¬ (![0,1,0] i ≤ k.val ∧ k.val < ![0,1,1] i) :=
      fun z => (Nat.not_lt_of_ge (same ▸ z.1)) z.2
    simpa only [row, ite_eq_right (hz _), Finset.sum_const_zero,add_zero] using (eq i a b).2
  exact obstruction A B x y (fun k i j => C k j i) ha u v hb p row shared (swap B A y x C ok)
