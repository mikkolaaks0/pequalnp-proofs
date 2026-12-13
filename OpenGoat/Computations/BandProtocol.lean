import HammingBand
import WeightedBand
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra

/- The two sides of the alternating Hamming band consist of subsets
   of [n] of sizes a, ..., a+d at even and odd offsets, respectively.
   A pair is joined by flipping one coordinate. -/
namespace BandProtocol
open Finset
open WeightedBand
open HammingBand

def member (a d p : ℕ) {n : ℕ} (s : Finset (Fin n)) : Prop :=
  a ≤ s.card ∧ s.card ≤ a+d ∧ (s.card-a)%2 = p

instance (a d p : ℕ) {n : ℕ} (s : Finset (Fin n)) : Decidable (member a d p s) := by
  unfold member
  infer_instance

abbrev Side (n a d p : ℕ) := {s : Finset (Fin n) // member a d p s}
def flipBit {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :=
  if i ∈ s then s.erase i else insert i s

lemma twice {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    flipBit (flipBit s i) i = s := by
  by_cases h : i ∈ s <;> simp [flipBit, h]

variable {n a d p q : ℕ}

def matrix (x : Side n a d p) (y : Side n a d q) : ℕ :=
  ∑ i : Fin n, if flipBit x.val i = y.val then 1 else 0

lemma transposeEntry (x : Side n a d p) (y : Side n a d q) :
    matrix x y = matrix y x := by
  unfold matrix
  refine sum_congr rfl fun i _ => ?_
  have eq : flipBit x.val i = y.val ↔ flipBit y.val i = x.val := by
    constructor <;> intro h <;> rw [← h, twice]
  simp only [eq]

def liftLayer (v : ℕ → ℕ) (x : Side n a d p) := v (x.val.card-a)

lemma at_one (v : ℕ → ℕ) (s : Finset (Fin n)) :
    (∑ y : Side n a d q, (if s = y.val then 1 else 0) * liftLayer v y) =
      if member a d q s then v (s.card-a) else 0 := by
  by_cases hs : member a d q s
  · rw [ite_eq_left hs, sum_eq_single (⟨s,hs⟩ : Side n a d q)]
    · simp [liftLayer]
    · intro y _ h
      have ne : s ≠ y.val := fun e => h (Subtype.ext e.symm)
      simp [ne]
    · simp
  · rw [ite_eq_right hs]
    refine sum_eq_zero fun y _ => ?_
    have ne : s ≠ y.val := fun e => hs (e.symm ▸ y.property)
    simp [ne]

lemma row (hpq : p+q=1) (v : ℕ → ℕ) (x : Side n a d p) :
    (∑ y : Side n a d q, matrix x y * liftLayer v y) =
      step a d n v (x.val.card-a) := by
  obtain ⟨hl,hu,hp⟩ := x.property
  unfold matrix
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [at_one]
  rw [← sum_add_sum_compl x.val]
  let i := x.val.card-a
  have eq : a+i = x.val.card := by unfold i; omega
  have down : (∑ t ∈ x.val, if member a d q (flipBit x.val t)
        then v ((flipBit x.val t).card-a) else 0) =
      ∑ _t ∈ x.val, if i = 0 then 0 else v (i-1) := by
    refine sum_congr rfl fun t ht => ?_
    have he : (flipBit x.val t).card = x.val.card-1 := by
      simp only [flipBit, ite_eq_left ht, card_erase_of_mem ht]
    have hc : member a d q (flipBit x.val t) ↔ i ≠ 0 := by
      unfold member i
      rw [he]
      omega
    have e : (flipBit x.val t).card-a = i-1 := by omega
    by_cases hz : i = 0 <;> simp [hc,e,hz]
  have up : (∑ t ∈ x.valᶜ, if member a d q (flipBit x.val t)
        then v ((flipBit x.val t).card-a) else 0) =
      ∑ _t ∈ x.valᶜ, if i < d then v (i+1) else 0 := by
    refine sum_congr rfl fun t ht => ?_
    have he : (flipBit x.val t).card = x.val.card+1 := by
      have out := mem_compl.mp ht
      simp only [flipBit, ite_eq_right out, card_insert_of_notMem out]
    have hc : member a d q (flipBit x.val t) ↔ i < d := by
      unfold member i
      rw [he]
      omega
    have e : (flipBit x.val t).card-a = i+1 := by omega
    simp only [hc,e]
  rw [down,up,sum_const,sum_const,card_compl,Fintype.card_fin]
  change x.val.card * (if i=0 then 0 else v (i-1)) +
    (n-x.val.card)*(if i<d then v (i+1) else 0) = step a d n v i
  unfold step
  rw [eq]
  by_cases lo : i = 0 <;> by_cases hi : i < d <;> simp [lo,hi]

-- A disjoint rectangle protocol consists of row or column splits
-- ending at matchings. The hypothesis only asks for the associated
-- weight accounting, for each choice of nonnegative vertex weights.
def Accounts (n a d leaves : ℕ) :=
  ∀ (u : Side n a d 0 → ℕ) (v : Side n a d 1 → ℕ),
    Tree leaves (norm u) (norm v) (mass matrix u v)

theorem bound (a d k leaves : ℕ) (ha : 1 ≤ a) (hd : 3 ≤ d) (hk : k ≤ 4)
    (protocol : Accounts (2*a+d+k) a d leaves) :
    2 * base a d (2*a+d+k) < leaves := by
  let n := 2*a+d+k
  let X := Side n a d 0
  let Y := Side n a d 1
  let embed : Fin a → Fin n := fun i => ⟨i.val, by have := i.isLt; unfold n; omega⟩
  let s := univ.image embed
  have hs : s.card = a := by
    have inj : Function.Injective embed := fun i j e => Fin.ext (congrArg (fun z : Fin n => z.val) e)
    simp only [s,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let _ : Nonempty X := ⟨⟨s, by unfold member; rw [hs]; omega⟩⟩
  let M : X → Y → ℕ := matrix
  obtain ⟨w,hw⟩ := uniform a d k ha hd hk
  let u : X → ℕ := liftLayer w
  have index (x : X) : x.val.card-a < d+1 := by
    obtain ⟨_,h,_⟩ := x.property
    omega
  have pos (x : X) : 0 < u x := (hw ⟨_,index x⟩).1
  have first : right M u = fun y : Y => liftLayer (step a d n w) y := by
    funext y
    unfold right
    calc
      _ = ∑ x : X, matrix y x * liftLayer w x := by
        exact sum_congr rfl fun x _ => congrArg (· * u x) (transposeEntry x y)
      _ = _ := row (q:=0) (by decide) w y
  have strict (x : X) : (2 * base a d n) * u x < left M (right M u) x := by
    rw [first]
    change _ < ∑ y : Y, matrix x y * liftLayer (step a d n w) y
    rw [row (p:=0) (q:=1) (by decide)]
    exact (hw ⟨_,index x⟩).2.2
  exact lower M u _ leaves pos strict (protocol u (right M u))

end BandProtocol
