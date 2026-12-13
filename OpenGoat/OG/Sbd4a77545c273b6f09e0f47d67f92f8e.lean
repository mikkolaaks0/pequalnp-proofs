import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- The verified refutation 6968874fbfec (brisk-cove-7305.mac) and the
   signed-family observation by 0xshuzo.team-j suggested looking for a
   coordinate-axis example. The concrete instance and its invariants
   below are checked directly. No earlier result is imported. -/
namespace LengthSeven

abbrev I := Fin 2
abbrev V := I → ℤ
abbrev M := I → V
abbrev L := Option (Fin 3) × Bool

def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : I → V) (h : I → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : I, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : I, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : I, if k.val < p c then h k * b k j else 0)

def base : V := ![1, 0]
def blank : L := (none, true)
def b : L := (some 1, false)
def k : L := (some 1, true)
def r : L := (some 0, false)
def p : List L := [k, blank, k]
def q : List L := [r, r, r]

def A : L → M
  | (some 0, _) => ![![2,0], ![0,1]]
  | (some 1, false) => ![![0,1], ![0,2]]
  | (some 1, true) => ![![0,1], ![2,0]]
  | (_, true) => ![![-1,1], ![0,0]]
  | (_, false) => 0

def B : L → M
  | (some 1, false) => ![![1,0], ![1,0]]
  | (some 1, true) => ![![0,-1], ![1,0]]
  | (some 2, _) => ![![1,-1], ![0,0]]
  | _ => ![![1,0], ![0,-1]]

def C : M := ![![-1,1], ![1,-1]]

def step (F : L → M) (l : L) (x : V) : V := fun i => ∑ j, F l i j * x j
def go (F : L → M) (x : V) (w : List L) : V := w.foldl (fun z l => step F l z) x
def val (x y : V) : ℤ := ∑ i, ∑ j, C i j * x i * y j
def score (w : List L) := val (go A base w) (go B base w)
def cnt (w : List L) := (w.filter fun l => l.1.isNone).length
def clean (w : List L) := ∀ l ∈ w, l.2 = true ∨ l.1 = some 0

theorem letters (l : L) :
    l = (none,false) ∨ l = (none,true) ∨ l = (some 0,false) ∨ l = (some 0,true) ∨
    l = (some 1,false) ∨ l = (some 1,true) ∨ l = (some 2,false) ∨ l = (some 2,true) := by
  rcases l with ⟨_ | c, t⟩
  · cases t <;> simp
  · fin_cases c <;> cases t <;> decide

theorem val_eq (x y : V) : val x y = (x 1 - x 0) * (y 0 - y 1) := by
  simp [val, Fin.sum_univ_two, C]
  ring

@[simp] theorem cons_go (F : L → M) (x : V) (l : L) (t : List L) :
    go F x (l :: t) = go F (step F l x) t := rfl
@[simp] theorem nil_go (F : L → M) (x : V) : go F x [] = x := rfl
theorem append_go (F : L → M) (x : V) (u v : List L) :
    go F x (u ++ v) = go F (go F x u) v := List.foldl_append

theorem fitsL : fit A ![2,1,0] ![0,0,0] := by
  refine ⟨![-1,0], ![1,-1], ?_, ?_⟩
  · decide
  intro c
  fin_cases c
  · exact ⟨![![1,0], ![0,1]], ![![2,0], ![0,1]], ![1,0], by decide⟩
  · exact ⟨![![1,2], 0], ![![0,1], 0], ![1,0], by decide⟩
  · exact ⟨0, 0, 0, by decide⟩

theorem fitsR : fit B ![0,1,2] ![0,1,2] := by
  refine ⟨![-1,0], ![0,0], ?_, ?_⟩
  · decide
  intro c
  fin_cases c
  · exact ⟨0, 0, 0, by decide⟩
  · exact ⟨![![0,1], 0], ![![1,1], 0], ![1,0], by decide⟩
  · exact ⟨![![-1,1], 0], ![![0,1], 0], ![0,0], by decide⟩

theorem target : score (p ++ b :: q) = -48 := by decide +kernel

-- A clean run stays on a nonzero coordinate axis in each register.
def axis (x : V) := (x 0 ≠ 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 ≠ 0)

lemma axis_ne {x : V} (hx : axis x) : x 0 ≠ x 1 := by
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩
  · rwa [b]
  · rw [a]
    exact Ne.symm b

lemma axis_step {x y : V} {l : L} (h : l.2 = true ∨ l.1 = some 0)
    (hx : axis x) (hy : axis y) : axis (step A l x) ∧ axis (step B l y) := by
  constructor
  · rcases hx with ⟨a, d⟩ | ⟨a, d⟩ <;>
      rcases letters l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [axis, step, A, Fin.sum_univ_two, a, d] at h ⊢
  · rcases hy with ⟨a, d⟩ | ⟨a, d⟩ <;>
      rcases letters l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [axis, step, B, Fin.sum_univ_two, a, d] at h ⊢

theorem clean_run (w : List L) (hw : clean w) (x y : V) (hx : axis x) (hy : axis y) :
    val (go A x w) (go B y w) ≠ 0 := by
  induction w generalizing x y with
  | nil =>
    rw [nil_go, nil_go, val_eq]
    exact mul_ne_zero (sub_ne_zero.mpr (axis_ne hx).symm) (sub_ne_zero.mpr (axis_ne hy))
  | cons l w ih =>
    obtain ⟨u,v⟩ := axis_step (hw l (by simp)) hx hy
    exact ih (fun a ha => hw a (by simp [ha])) _ _ u v

-- Without a blank the live registers use the same axis. Inserting a
-- blank can break this alignment, but cannot enable b immediately.
def aligned (x y : V) := (x 1 = 0 ∨ y 0 = 0) ∧ (x 0 = 0 ∨ y 1 = 0)

lemma align_move (l : L) {x y : V} (h : aligned x y) :
    let a := step A l x
    let d := step B l y
    (a 1 = 0 ∨ d 0 = 0) ∧ (l.1.isNone = false → aligned a d) := by
  rcases h with ⟨u|u,v|v⟩ <;>
    rcases letters l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [step, A, B, Fin.sum_univ_two, aligned, u, v]

lemma cnt_append (u v : List L) : cnt (u ++ v) = cnt u + cnt v := by
  simp only [cnt, List.filter_append, List.length_append]

lemma cnt_cons (l : L) (u : List L) :
    cnt (l :: u) = (if l.1.isNone then 1 else 0) + cnt u := by
  unfold cnt
  rw [List.filter_cons]
  split <;> simp [Nat.add_comm]

lemma align_run (w : List L) (h : cnt w = 0 ∨ w.length ≤ 1) :
    aligned (go A base w) (go B base w) := by
  induction w using List.reverseRecOn with
  | nil => simp [aligned, base]
  | append_singleton w l ih =>
    rw [append_go, append_go, cons_go, cons_go, nil_go, nil_go]
    cases w with
    | nil =>
      rcases letters l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step, A, B, Fin.sum_univ_two, aligned, base]
    | cons a t =>
      rw [cnt_append, cnt_cons l [], List.length_append] at h
      simp only [List.length_cons, List.length_nil] at h
      have hn : l.1.isNone = false := by
        cases hh : l.1.isNone
        · rfl
        · simp [hh] at h
      have hw : cnt (a :: t) = 0 := by omega
      exact (align_move l (ih (Or.inl hw))).2 hn

lemma disabled (w : List L) (h : cnt w = 0 ∨ w.length ≤ 2) :
    go A base w 1 = 0 ∨ go B base w 0 = 0 := by
  rcases h with h | h
  · exact (align_run w (Or.inl h)).1
  induction w using List.reverseRecOn with
  | nil => simp [base]
  | append_singleton w l =>
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [append_go, append_go, cons_go, cons_go, nil_go, nil_go]
    exact (align_move l (align_run w (Or.inr (by omega)))).1

lemma stop_b {x y : V} (h : x 1 = 0 ∨ y 0 = 0) :
    step A b x = 0 ∨ step B b y = 0 := by
  rcases h with h|h
  · left; funext i; fin_cases i <;> simp [step, A, b, Fin.sum_univ_two, h]
  · right; funext i; fin_cases i <;> simp [step, B, b, Fin.sum_univ_two, h]

lemma early (t : List L) (h : t.length < 3) :
    go A base (t ++ [b]) = 0 ∨ go B base (t ++ [b]) = 0 := by
  rw [append_go, append_go, cons_go, cons_go, nil_go, nil_go]
  exact stop_b (disabled t (Or.inr (by omega)))

-- The first blue test resets both ratios. For the next two letters
-- the two factors of the observation vanish in alternation.
def first (x y : V) := x 1 = 2 * x 0 ∧ y 1 = y 0
def second (x y : V) := x 1 = x 0 ∧ y 1 = -y 0
def dead (x y : V) := (x 0 = 0 ∧ x 1 = 0) ∨ (y 0 = 0 ∧ y 1 = 0)
def quiet (x y : V) := x 1 = x 0 ∨ y 1 = y 0

lemma blue (x y : V) : first (step A b x) (step B b y) := by
  simp [first, step, b, A, B, Fin.sum_univ_two]

lemma follow {x y : V} (h : first x y) (l : L) (hn : l.1.isNone = false) :
    let a := step A l x
    let d := step B l y
    first a d ∨ second a d ∨ dead a d := by
  rcases h with ⟨u,v⟩
  rcases letters l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [step, A, B, Fin.sum_univ_two, first, second, dead, u, v] at hn ⊢

lemma quiet_now {x y : V} (h : first x y ∨ second x y ∨ dead x y) : quiet x y := by
  rcases h with ⟨_,v⟩ | ⟨u,_⟩ | (⟨u,v⟩ | ⟨u,v⟩)
  · exact Or.inr v
  · exact Or.inl u
  · exact Or.inl (v.trans u.symm)
  · exact Or.inr (v.trans u.symm)

lemma quiet_after {x y : V} (h : first x y ∨ second x y ∨ dead x y)
    (l : L) (hn : l.1.isNone = false) : quiet (step A l x) (step B l y) := by
  rcases h with h | ⟨u,v⟩ | (⟨u,v⟩ | ⟨u,v⟩)
  · exact quiet_now (follow h l hn)
  all_goals
    rcases letters l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [step, A, B, Fin.sum_univ_two, quiet, u, v] at hn ⊢

theorem late (t : List L) (ht : t.length ≤ 2) (hn : cnt t = 0) (x y : V) :
    val (go A x (b :: t)) (go B y (b :: t)) = 0 := by
  suffices hh : quiet (go A x (b :: t)) (go B y (b :: t)) by
    rw [val_eq]
    rcases hh with h|h <;> rw [h] <;> simp
  have hb := blue x y
  cases t with
  | nil => exact Or.inr hb.2
  | cons l t =>
    rw [cnt_cons] at hn
    have hl : l.1.isNone = false := by
      cases h : l.1.isNone
      · rfl
      · simp [h] at hn
    have hu := follow hb l hl
    cases t with
    | nil => exact quiet_now hu
    | cons m t =>
      rw [cnt_cons] at hn
      have hm : m.1.isNone = false := by
        cases h : m.1.isNone
        · rfl
        · simp [h] at hn
      have ht' : t = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at ht
        omega
      subst t
      exact quiet_after hu m hm

lemma go_zero (F : L → M) (w : List L) : go F 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have h : step F l 0 = 0 := by funext i; simp [step]
    rw [cons_go, h, ih]

lemma extinguished {x y : V} (h : x = 0 ∨ y = 0) (t : List L) :
    val (go A x t) (go B y t) = 0 := by
  rw [val_eq]
  rcases h with rfl|rfl <;> simp [go_zero]

lemma bad_letter {l : L} (h : ¬ (l.2 = true ∨ l.1 = some 0)) :
    l = b ∨ ∀ x : V, step A l x = 0 := by
  rcases letters l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b] at h ⊢
  all_goals intro x; funext i; simp [step, A]

theorem short (w : List L) (hl : cnt w ≤ 1) (hw : ¬clean w) (hs : w.length ≤ 6) :
    score w = 0 := by
  unfold clean at hw
  obtain ⟨l,h⟩ := not_forall.mp hw
  obtain ⟨hm,hb⟩ := not_imp.mp h
  obtain ⟨u,t,rfl⟩ := List.append_of_mem hm
  unfold score
  rw [append_go, append_go]
  rcases bad_letter hb with rfl|hzero
  · by_cases h : cnt u = 0 ∨ u.length ≤ 2
    · exact extinguished (stop_b (disabled u h)) t
    · rw [cnt_append, cnt_cons] at hl
      rw [List.length_append, List.length_cons] at hs
      exact late t (by omega) (by omega) _ _
  · exact extinguished (Or.inl (hzero (go A base u))) t

lemma suffix_clean (t : List L) (h : cnt (p ++ b :: t) ≤ 1) : cnt t = 0 := by
  rw [cnt_append, cnt_cons] at h
  have hp : cnt p = 1 := by decide
  omega

end LengthSeven

open LengthSeven

theorem OG.Sbd4a77545c273b6f09e0f47d67f92f8e : ¬ (let I := Fin 2
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : I → V) (h : I → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : I, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : I, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : I, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e i => ∑ j, A e i j * z j) x
let legal := fun w : List L => (w.filter fun e => e.1.isNone).length ≤ 1
let ok := fun w : List L => ∀ e ∈ w, e.2 = true ∨ e.1 = some 0
∀ (A B : L → M) (x y : V) (C : M),
  fit A ![2,1,0] ![0,0,0] → fit B ![0,1,2] ![0,1,2] →
  let f := fun w : List L => ∑ i : I, ∑ j : I, C i j * run A x w i * run B y w j
  (∀ w, legal w → ok w → f w ≠ 0) →
  (∀ w, legal w → ¬ ok w → w.length ≤ 6 → f w = 0) →
  let e : L := (some 1,false)
  ∀ p q : List L, legal (p ++ e :: q) →
  p.length = 3 → q.length = 3 →
  (∀ t : List L, t.length < 3 → legal (t ++ e :: q) →
    run A x (t ++ [e]) = 0 ∨ run B y (t ++ [e]) = 0) →
  (∀ t : List L, t.length < 3 → legal (p ++ e :: t) →
    ∀ z r : V, (∑ i : I, ∑ j : I, C i j * run A z (e :: t) i * run B r (e :: t) j) = 0) →
  run A x [e] = 0 → f (p ++ e :: q) = 0) := by
  intro exclusion
  have hbase : axis base := by simp [axis, base]
  have result : score (p ++ b :: q) = 0 :=
    exclusion A B base base C fitsL fitsR
      (fun w _ hw => clean_run w hw _ _ hbase hbase)
      short p q (by decide) rfl rfl
      (fun t ht _ => early t ht)
      (fun t ht hl => late t (by omega) (suffix_clean t hl))
      (Or.resolve_right (early [] (by decide)) (by
        intro h
        have h0 := congrFun h 0
        simp [step, b, B, base, Fin.sum_univ_two] at h0))
  rw [target] at result
  contradiction
