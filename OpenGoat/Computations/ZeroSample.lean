import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Choose

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Finset

/- Corrected classification for OpenGoat 97f6c702dd5d.
   The statement must prescribe the labels of *all* the displayed
   rows. Filtering the rows by their labels would allow some of the
   required examples to disappear.

   A circuit with no gates reads one wire or the default false bit.
   Assign an erased sample its fitting wire. Each wire can then be
   used at most once. At the maximum every wire occurs. -/
namespace ZeroSample

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Wire (n : ℕ) := Option (Fin n)
variable {n : ℕ}

def observe : Wire n → Row n → Bool
  | none => fun _ => false
  | some i => fun x => x i

def pattern : Wire n → Row n
  | none => fun _ => true
  | some i => fun j => if j = i then true else false

def label : Wire n → Bool
  | none => true
  | some _ => false

def fits (S : Finset (Row n)) (b : Row n → Bool) :=
  ∃ w : Wire n, ∀ x ∈ S, observe w x = b x

def minimal (S : Finset (Row n)) (b : Row n → Bool) :=
  ¬ fits S b ∧ ∀ x ∈ S, fits (S.erase x) b

def specified (S : Finset (Row n)) (b : Row n → Bool) :=
  S = univ.image pattern ∧ ∀ w : Wire n, b (pattern w) = label w

lemma off_diagonal (w u : Wire n) :
    observe w (pattern u) = label u ↔ w ≠ u := by
  cases w <;> cases u <;> simp [observe,pattern,label]

lemma identify (x : Row n) (y : Bool) (u : Wire n)
    (test : ∀ w : Wire n, observe w x = y ↔ w ≠ u) :
    x = pattern u ∧ y = label u := by
  cases u with
  | none =>
    have hy : y = true := by
      have h := test none
      cases y <;> simp_all [observe]
    refine ⟨?_,hy⟩
    funext j
    exact ((test (some j)).mpr (by simp)).trans hy
  | some i =>
    have hy : y = false := ((test none).mpr (by simp)).symm
    subst y
    refine ⟨?_,rfl⟩
    funext j
    have hj := test (some j)
    by_cases h : j=i
    · subst j
      simp [observe] at hj
      simpa [pattern] using hj
    · simpa [observe,pattern,h] using hj

lemma classify (S : Finset (Row n)) (b : Row n → Bool) :
    (minimal S b → S.card ≤ n+1) ∧
    ((minimal S b ∧ S.card = n+1) ↔ specified S b) := by
  classical
  have assign (h : minimal S b) :
      ∃ f : ↥S → Wire n, Function.Injective f ∧
        ∀ x y : ↥S, observe (f x) y.val = b y.val ↔ x ≠ y := by
    have find (x : ↥S) : ∃ w : Wire n, ∀ y ∈ S.erase x.val, observe w y = b y :=
      h.2 x.val x.property
    choose f hf using find
    have rows (x y : ↥S) : observe (f x) y.val = b y.val ↔ x ≠ y := by
      constructor
      · intro he eq
        subst y
        apply h.1
        refine ⟨f x,?_⟩
        intro z hz
        by_cases ez : z=x.val
        · exact ez.symm ▸ he
        · exact hf x z (mem_erase.mpr ⟨ez,hz⟩)
      · intro ne
        exact hf x y.val (mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),y.property⟩)
    refine ⟨f,?_,rows⟩
    intro x y he
    by_contra ne
    have e := (rows x y).mpr ne
    rw [he] at e
    exact (rows y y).mp e rfl
  constructor
  · intro h
    obtain ⟨f,inj,_⟩ := assign h
    simpa [Wire] using Fintype.card_le_of_injective f inj
  constructor
  · rintro ⟨h,card⟩
    obtain ⟨f,inj,test⟩ := assign h
    have onto : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨inj,by simp [Wire,card]⟩).2
    have info (y : ↥S) : y.val = pattern (f y) ∧ b y.val = label (f y) := by
      apply identify
      intro w
      obtain ⟨x,rfl⟩ := onto w
      rw [test]
      exact not_congr inj.eq_iff.symm
    constructor
    · ext x
      constructor
      · intro hx
        let y : ↥S := ⟨x,hx⟩
        exact mem_image.mpr ⟨f y,mem_univ _,(info y).1.symm⟩
      · intro hx
        obtain ⟨w,_,rfl⟩ := mem_image.mp hx
        obtain ⟨y,rfl⟩ := onto w
        rw [← (info y).1]
        exact y.property
    · intro w
      obtain ⟨y,rfl⟩ := onto w
      rw [← (info y).1]
      exact (info y).2
  · rintro ⟨rfl,hb⟩
    have inj : Function.Injective (pattern (n:=n)) := by
      intro w u e
      by_contra ne
      have t := (off_diagonal w u).mpr ne
      rw [← hb,← e,hb] at t
      exact (off_diagonal w w).mp t rfl
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨w,hw⟩
      have e := hw (pattern w) (mem_image_of_mem _ (mem_univ w))
      rw [hb] at e
      exact (off_diagonal w w).mp e rfl
    · intro x hx
      obtain ⟨w,_,rfl⟩ := mem_image.mp hx
      refine ⟨w,?_⟩
      intro y hy
      obtain ⟨ne,h⟩ := mem_erase.mp hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      rw [hb,off_diagonal]
      exact fun e => ne (congrArg pattern e.symm)
    · rw [card_image_of_injective _ inj, card_univ]
      simp [Wire]

def circuitFits (S : Finset (Row n)) (b : Row n → Bool) :=
  ∃ f, HasCircuitSize n f 0 ∧ ∀ x ∈ S, f x = b x

lemma circuit_iff (S : Finset (Row n)) (b : Row n → Bool) :
    circuitFits S b ↔ fits S b := by
  constructor
  · rintro ⟨f,⟨C,_,size,he⟩,h⟩
    have nil : C.gates = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    by_cases hc : C.output < n
    · refine ⟨some ⟨C.output,hc⟩,fun x hx => ?_⟩
      have t := (he x).trans (h x hx)
      simpa [observe,Circuit.eval,Circuit.wires,nil,List.getD_eq_getElem?_getD,
        List.getElem?_ofFn,hc] using t
    · refine ⟨none,fun x hx => ?_⟩
      have t := (he x).trans (h x hx)
      simpa [observe,Circuit.eval,Circuit.wires,nil,List.getD_eq_getElem?_getD,
        List.getElem?_ofFn,hc] using t
  · rintro ⟨w,hw⟩
    refine ⟨observe w,?_,hw⟩
    cases w with
    | none =>
      refine ⟨⟨[],n⟩,by simp [FanInTwo],by simp [Circuit.size],?_⟩
      intro x
      simp [Circuit.eval,Circuit.wires,observe,List.getD_eq_getElem?_getD]
    | some i =>
      refine ⟨⟨[],i.val⟩,by simp [FanInTwo],by simp [Circuit.size],?_⟩
      intro x
      simp [Circuit.eval,Circuit.wires,observe,List.getD_eq_getElem?_getD]

theorem corrected (S : Finset (Row n)) (b : Row n → Bool) :
    let m := ¬ circuitFits S b ∧ ∀ x ∈ S, circuitFits (S.erase x) b
    (m → S.card ≤ n+1) ∧ ((m ∧ S.card = n+1) ↔
      S = univ.image pattern ∧ b (fun _ => true) = true ∧
        ∀ i : Fin n, b (fun j => if j=i then true else false) = false) := by
  dsimp only
  simp_rw [circuit_iff]
  obtain ⟨bound,equiv⟩ := classify S b
  refine ⟨bound, equiv.trans ?_⟩
  constructor
  · rintro ⟨hs,hb⟩
    exact ⟨hs,hb none,fun i => hb (some i)⟩
  · rintro ⟨hs,h0,h1⟩
    refine ⟨hs,?_⟩
    rintro (_|i)
    · exact h0
    · exact h1 i

theorem sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (S : Finset (Row n)) (b : Row n → Bool),
      (¬ circuitFits S b ∧ ∀ x ∈ S, circuitFits (S.erase x) b) ∧ S.card = n+1 := by
  let S := (univ : Finset (Wire n)).image pattern
  let b := fun x : Row n => decide (x = fun _ => true)
  refine ⟨S,b,(corrected S b).2.mpr ⟨rfl,by simp [b],?_⟩⟩
  intro i
  have other : ∃ j : Fin n, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩, fun e => by have t := congrArg Fin.val e; simp [h] at t⟩
    · exact ⟨⟨0,by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩
  obtain ⟨j,hj⟩ := other
  have ne : (fun k : Fin n => if k=i then true else false) ≠ fun _ => true := by
    intro he
    have e := congrFun he j
    simp [hj] at e
  simp only [b,decide_eq_false_iff_not]
  exact ne

end ZeroSample
