import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 10200000

/-!
For the 221/001 budgets a single pair of forward readers works for
four cuts. The deleted prefix has no length bound. A kept blank after
any such prefix forces rejection at any distance. Colour 2 keeps its
own accepting state through arbitrary repetitions and deletions.
-/
namespace LongPrefix
abbrev I := Fin 3
abbrev L := Option I × Bool
abbrev V := I → ℤ
abbrev M := I → I → ℤ

def fit (A : L → M) (r p : Fin 3 → ℕ)  : Prop :=
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

-- Integer transition matrices, indexed by the colour (or blank) and the deletion bit.
def leftStep (e : Option (Fin 3) × Bool) : Fin 3 → Fin 3 → ℤ :=
  match e with
  | (none,false) => ![![0,0,0],![-2,2,0],![1,-1,0]]
  | (some c,false) => (![![![1,0,1],![-2,0,0],![1,0,0]],![![0,0,0],![0,3,1],![0,-1,0]],![![0,0,0],![-2,2,0],![2,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c
  | (none,true) => ![![0,0,0],![-2,2,0],![2,0,1]]
  | (some c,true) => (![![![0,-1,0],![-2,0,0],![2,1,1]],![![0,0,0],![-1,2,0],![1,0,1]],![![0,0,0],![-2,2,0],![2,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c

def rightStep (e : Option (Fin 3) × Bool) : Fin 3 → Fin 3 → ℤ :=
  match e with
  | (none,false) => ![![1,0,1],![-1,1,0],![0,0,0]]
  | (some c,false) => (![![![1,0,1],![-1,1,0],![0,0,0]],![![1,0,1],![-1,1,0],![0,0,0]],![![0,0,0],![0,1,1],![0,0,0]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c
  | (none,true) => ![![0,0,0],![-1,1,0],![1,0,1]]
  | (some c,true) => (![![![0,0,0],![-1,1,0],![1,0,1]],![![0,0,0],![-1,1,0],![1,0,1]],![![0,0,0],![-1,1,0],![1,0,1]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) c


def score : I → M := ![![![1,0,1],![0,0,0],![0,0,1]],![![0,0,0],![1,0,1],![2,0,1]],![![0,0,0],![0,0,0],![1,1,1]]]
def init : V := ![0,0,1]
def mid : V := ![0,1,0]
def play (A : L → M) (x : V) (w : List L) : V :=
  w.foldl (fun u e i => ∑ j, A e i j * u j) x
def test (w : List L) (c : I) : Prop :=
  ∀ e ∈ w, e.2 = true ∨ e.1 = some c
def value (x y : V) (w : List L) (c : I) :=
  ∑ i, ∑ j, score c i j * play leftStep x w i * play rightStep y w j
def correct (w : List L) : Prop := ∀ c, value init init w c ≠ 0 ↔ test w c

theorem leftFit (a b : Fin 2) :
    fit leftStep ![2,2,1] ![a.val,b.val,0] := by
  refine ⟨![0,0,1], ![1,1,1], ?_, ?_⟩
  · decide +kernel
  · intro c
    refine ⟨(![![![0,-2,1],![1,0,0]],![![0,2,-1],![0,1,0]],![![0,0,1],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
      (![![![0,1,0],![1,0,1]],![![1,0,0],![0,1,1]],![![1,1,1],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
      (![![0,-1],![0,-1],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
    revert a b c
    decide +kernel

theorem rightFit : fit rightStep ![0,0,1] ![0,0,0] := by
  refine ⟨![-1,0,1], ![1,0,1], ?_, ?_⟩
  · decide +kernel
  · intro c
    refine ⟨(![![![0,0,0],![0,0,0]],![![0,0,0],![0,0,0]],![![-1,1,0],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
      (![![![0,0,0],![0,0,0]],![![0,0,0],![0,0,0]],![![1,0,1],![0,0,0]]] : Fin 3 → Fin 2 → Fin 3 → ℤ) c,
      (![![0,0],![0,0],![-1,0]] : Fin 3 → Fin 2 → ℤ) c, ?_⟩
    revert c
    decide +kernel

private theorem concat (A : L → M) (x : V) (u v : List L) :
    play A x (u ++ v) = play A (play A x u) v :=
  List.foldl_append

private theorem fixed {A : L → M} {x : V} (u : List L)
    (h : ∀ a ∈ u, play A x [a] = x) : play A x u = x := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, concat, h a (by simp)]
    exact ih fun b hb => h b (by simp [hb])

private theorem onPrefix {u : List L} (d : ∀ e ∈ u, e.2 = true) (v : List L) :
    correct (u ++ v) ↔ correct v := by
  have l : play leftStep init u = init := fixed _ fun a ha =>
    (by decide +kernel : ∀ a : L, a.2 = true → play leftStep init [a] = init) a (d a ha)
  have r : play rightStep init u = init := fixed _ fun a ha =>
    (by decide +kernel : ∀ a : L, a.2 = true → play rightStep init [a] = init) a (d a ha)
  have iff (c : I) : test (u ++ v) c ↔ test v c := by
    constructor
    · exact fun h a ha => h a (List.mem_append.mpr (Or.inr ha))
    · intro h a ha
      rcases List.mem_append.mp ha with hu | hv
      · exact Or.inl (d a hu)
      · exact h a hv
  simp only [correct,value,concat,l,r,iff]

theorem shortTail {u : List L} (d : ∀ e ∈ u, e.2 = true)
    (v : List L) (len : v.length ≤ 2) : correct (u ++ v) := by
  apply (onPrefix d v).mpr
  unfold correct test
  match v with
  | [] => decide +kernel
  | [a] => clear len; revert a; decide +kernel
  | [a,b] => clear len; revert a b; decide +kernel
  | _ :: _ :: _ :: _ => simp at len

private theorem onThird (u : List L) (h : test u 2) : play leftStep init u = init :=
  fixed _ fun a ha =>
    (by decide +kernel : ∀ a : L, (a.2 = true ∨ a.1 = some 2) →
      play leftStep init [a] = init) a (h a ha)

/-- A kept blank after only 2s and deleted letters prevents every future score. -/
theorem keptBlank (u v : List L) (h : test u 2) :
    correct (u ++ [(none,false)] ++ v) := by
  have stop : play leftStep 0 v = 0 := fixed _ fun _ _ => by
    funext j
    simp [play]
  have zero : play leftStep init [(none,false)] = 0 := by decide +kernel
  intro c
  have bad : ¬ test ((u ++ [(none,false)]) ++ v) c := by
    intro ok
    have := ok (none,false) (by simp)
    simp at this
  simp only [bad, value, concat, onThird u h, zero, stop]
  simp

private theorem onRight (u : List L) : play rightStep mid u = mid :=
  fixed _ fun a _ => (by decide +kernel : ∀ a : L, play rightStep mid [a] = mid) a


private theorem inMiddle (v : List L) (y : V) (l : y 0 = 0) (r : y 2 = 0) :
    play rightStep y v 0 = 0 ∧ play rightStep y v 2 = 0 := by
  induction v generalizing y with
  | nil => exact ⟨l,r⟩
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, concat]
    have mask : ∀ a : L, ∀ i : Fin 3, i ≠ 1 → rightStep a i 1 = 0 := by decide +kernel
    have kill (i : I) (hi : i ≠ 1) : play rightStep y [a] i = 0 := by
      change ∑ j : I, rightStep a i j * y j = 0
      apply Finset.sum_eq_zero
      intro j _
      have cases : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases cases j with rfl | rfl | rfl
      · rw [l,mul_zero]
      · rw [mask a i hi,zero_mul]
      · rw [r,mul_zero]
    exact ih _ (kill 0 (by decide)) (kill 2 (by decide))

/-- A retained 2 permanently rules out both other colours at every
    position of an arbitrary word, including words with several blanks. -/
theorem onlyThird (u v : List L) (c : I) (hc : c ≠ 2) :
    value init init (u ++ [(some 2,false)] ++ v) c = 0 := by
  have zero (y : V) (i : I) (hi : i ≠ 1) :
      play rightStep y [(some 2,false)] i = 0 := by
    change ∑ j : I, rightStep (some 2,false) i j * y j = 0
    have hz : ∀ i : I, i ≠ 1 → ∀ j, rightStep (some 2,false) i j = 0 := by decide +kernel
    simp [hz i hi]
  have z : ∀ i, score c i 1 = 0 :=
    (by decide +kernel : ∀ c : I, c ≠ 2 → ∀ i, score c i 1 = 0) c hc
  unfold value
  rw [concat rightStep,concat rightStep]
  have pair := inMiddle v _ (zero (play rightStep init u) 0 (by decide))
    (zero _ 2 (by decide))
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have cases : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases j with rfl | rfl | rfl
  · rw [pair.1,mul_zero]
  · rw [z,zero_mul,zero_mul]
  · rw [pair.2,mul_zero]

/-- After an arbitrary deleted prefix, a first retained 2 can be followed
    by an unbounded run of 2s and deletions and any one last letter. -/
theorem repeatThird {u : List L} (d : ∀ e ∈ u, e.2 = true)
    (v : List L) (h : test v 2) (z : List L) (bound : z.length ≤ 1) :
    correct (u ++ ([(some 2,false)] ++ v ++ z)) := by
  apply (onPrefix d _).mpr
  have l : play leftStep init [(some 2,false)] = init := by decide +kernel
  have r : play rightStep init [(some 2,false)] = mid := by decide +kernel
  intro c
  have obs : test ([(some 2,false)] ++ v ++ z) c ↔ c = 2 ∧ test z c := by
    constructor
    · intro ok
      have := ok (some 2,false) (by simp)
      simp at this
      exact ⟨this.symm,fun a ha => ok a (List.mem_append.mpr (Or.inr ha))⟩
    · rintro ⟨rfl,hz⟩ a ha
      rcases List.mem_append.mp ha with h' | hz'
      · rcases List.mem_append.mp h' with ha' | hv
        · simp at ha'
          simp [ha']
        · exact h a hv
      · exact hz a hz'
  rw [obs]
  clear obs
  simp only [value,concat,l,r,onRight,onThird v h]
  unfold test
  match z with
  | [] => revert c; decide +kernel
  | [a] => clear bound; revert a c; decide +kernel
  | _ :: _ :: _ => simp at bound

end LongPrefix
