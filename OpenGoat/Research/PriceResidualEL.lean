import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/- Two levels of integer pricing for a multiset of rectangles.
   Positions rather than rectangles are erased, so repeats are allowed. -/
namespace CellPricing
open Finset

variable {I R P : Type}

def value (s : Finset I) (d p : I → ℕ) := ∑ i ∈ s, d i * p i

theorem averaging (s : Finset I) (d p : I → ℕ)
    (supply : R → I → ℕ) (u : Finset P) (r : P → R) (hu : 0 < u.card)
    (cover : ∀ i ∈ s, d i ≤ ∑ j ∈ u, supply (r j) i) :
    ∃ j ∈ u, value s d p ≤ u.card * value s (supply (r j)) p := by
  have bound : value s d p ≤ ∑ j ∈ u, value s (supply (r j)) p := by
    unfold value
    calc
      (∑ i ∈ s, d i * p i)
          ≤ ∑ i ∈ s, (∑ j ∈ u, supply (r j) i) * p i :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (cover i hi)
      _ = ∑ j ∈ u, ∑ i ∈ s, supply (r j) i * p i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
  by_contra hn
  have lt : ∀ j ∈ u, u.card * value s (supply (r j)) p < value s d p := by
    intro j hj
    exact Nat.lt_of_not_ge (fun h => hn ⟨j, hj, h⟩)
  have impossible : u.card * value s d p < u.card * value s d p := by
    calc
      u.card * value s d p ≤ u.card * ∑ j ∈ u, value s (supply (r j)) p :=
        Nat.mul_le_mul_left _ bound
      _ = ∑ j ∈ u, u.card * value s (supply (r j)) p := Finset.mul_sum ..
      _ < ∑ _j ∈ u, value s d p :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hu) lt
      _ = u.card * value s d p := by simp
  exact Nat.lt_irrefl _ impossible

/-- It suffices to check a conditional certificate for each block whose
    root load is at least the average required load. -/
theorem exclude [DecidableEq P] (s : Finset I) (d p : I → ℕ)
    (supply : R → I → ℕ) (legal : R → Prop) (n : ℕ) (hn : 0 < n)
    (children : ∀ t, legal t → value s d p ≤ (n + 1) * value s (supply t) p →
      ∃ q : I → ℕ, ∀ w, legal w →
        n * value s (supply w) q < value s (fun i => d i - supply t i) q)
    (u : Finset P) (hu : u.card = n + 1) (r : P → R) (ok : ∀ j ∈ u, legal (r j)) :
    ¬ ∀ i ∈ s, d i ≤ ∑ j ∈ u, supply (r j) i := by
  intro cover
  obtain ⟨j, hj, heavy⟩ := averaging s d p supply u r (by omega) cover
  rw [hu] at heavy
  obtain ⟨q, bound⟩ := children (r j) (ok j hj) heavy
  have size : (u.erase j).card = n := by rw [card_erase_of_mem hj, hu]; omega
  have rest : ∀ i ∈ s, d i - supply (r j) i ≤ ∑ k ∈ u.erase j, supply (r k) i := by
    intro i hi
    have h := cover i hi
    rw [← Finset.add_sum_erase _ _ hj] at h
    omega
  obtain ⟨k, hk, h⟩ := averaging s _ q supply (u.erase j) r (by omega) rest
  rw [size] at h
  exact Nat.not_le_of_lt (bound (r k) (ok k (mem_of_mem_erase hk))) h

end CellPricing

namespace CellPricing
open Finset

variable {I J S : Type} [DecidableEq I] [DecidableEq J] [DecidableEq S]

def indicator (r : Finset (I × J)) (x : I × J) : ℕ := if x ∈ r then 1 else 0

def compatible (z : I → J → Prop) (r : Finset (I × J)) : Prop :=
  ∀ x ∈ r, ∀ y ∈ r, z x.1 y.2

/-- Exactly the nonempty maximal rectangles of a finite relation. -/
def closedBox (z : I → J → Prop) (w : Finset (I × J)) : Prop :=
  ∃ (R : Finset I) (C : Finset J), R.Nonempty ∧ C.Nonempty ∧
    w = R ×ˢ C ∧ (∀ i, i ∈ R ↔ ∀ j ∈ C, z i j) ∧
    (∀ j, j ∈ C ↔ ∀ i ∈ R, z i j)

/-- Close the common columns and then the rows. Empty color classes
    can first be supplied with any one clear cell. -/
theorem extend_closed [Fintype I] [Fintype J] (z : I → J → Prop)
    (exists_cell : ∃ i j, z i j) (t : Finset (I × J)) (ht : compatible z t) :
    ∃ w, closedBox z w ∧ t ⊆ w := by
  classical
  have enlarge : ∃ u, t ⊆ u ∧ u.Nonempty ∧ compatible z u := by
    by_cases h : t.Nonempty
    · exact ⟨t, Subset.rfl, h, ht⟩
    · obtain ⟨i,j,hij⟩ := exists_cell
      rw [not_nonempty_iff_eq_empty.mp h]
      refine ⟨{(i,j)}, empty_subset _, singleton_nonempty _, ?_⟩
      intro x hx y hy
      rw [mem_singleton.mp hx, mem_singleton.mp hy]
      exact hij
  obtain ⟨u, hsub, ⟨x,hx⟩, hu⟩ := enlarge
  let C := univ.filter fun j => ∀ a ∈ u, z a.1 j
  let R := univ.filter fun i => ∀ j ∈ C, z i j
  have row : ∀ a ∈ u, a.1 ∈ R := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hj).2 a ha⟩
  have col : ∀ a ∈ u, a.2 ∈ C := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, fun b hb => hu b hb a ha⟩
  refine ⟨R ×ˢ C, ⟨R, C, ⟨x.1, row x hx⟩, ⟨x.2, col x hx⟩, rfl, ?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  · intro j
    constructor
    · intro hj i hi
      exact (mem_filter.mp hi).2 j hj
    · intro h
      exact mem_filter.mpr ⟨mem_univ _, fun a ha => h _ (row a ha)⟩
  · intro a ha
    exact mem_product.mpr ⟨row a (hsub ha), col a (hsub ha)⟩

/-- A plan with a list of six blocks and five color classes of residual
    cells yields an eleven-block cover, after extending each compatible
    part to a legal block. A price certificate therefore rules it out. -/
theorem six_plus_five (z : I → J → Prop) (E : Finset (I × J))
    (legal : Finset (I × J) → Prop)
    (extend : ∀ r, compatible z r → ∃ w, legal w ∧ r ⊆ w)
    (p : I × J → ℕ)
    (children : ∀ t, legal t →
      value E (fun _ => 1) p ≤ (10 + 1) * value E (indicator t) p →
      ∃ q : I × J → ℕ, ∀ w, legal w →
        10 * value E (indicator w) q <
          value E (fun i => 1 - indicator t i) q)
    (f : S → Finset (I × J)) (V : List S)
    (len : V.length = 6) (boxes : ∀ r ∈ V, compatible z (f r))
    (d : I × J → Fin 5) :
    let G := E \ V.toFinset.biUnion f
    ¬ (∀ x ∈ G, ∀ y ∈ G.filter (fun y => d y = d x), z x.1 y.2) := by
  intro G plan
  let color (j : Fin 5) := G.filter (fun x => d x = j)
  let piece : Fin V.length ⊕ Fin 5 → Finset (I × J) :=
    Sum.elim (fun k => f (V.get k)) color
  have good : ∀ j, compatible z (piece j) := by
    intro j
    cases j with
    | inl k => exact boxes (V.get k) (List.get_mem V k)
    | inr j =>
      intro x hx y hy
      obtain ⟨xg, dx⟩ := mem_filter.mp hx
      obtain ⟨yg, dy⟩ := mem_filter.mp hy
      exact plan x xg y (mem_filter.mpr ⟨yg, dy.trans dx.symm⟩)
  have incl : ∀ j, ∃ w, legal w ∧ piece j ⊆ w :=
    fun j => extend (piece j) (good j)
  choose r hr sub using incl
  let u := (univ : Finset (Fin V.length ⊕ Fin 5))
  have card : u.card = 10 + 1 := by simp [u, len]
  apply exclude E (fun _ => 1) p indicator legal 10 (by decide)
    children u card r (fun j _ => hr j)
  intro x hx
  have hit : ∃ j, x ∈ piece j := by
    by_cases h : x ∈ V.toFinset.biUnion f
    · obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha)
      refine ⟨Sum.inl k, ?_⟩
      change x ∈ f (V.get k)
      rwa [hk]
    · refine ⟨Sum.inr (d x), ?_⟩
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, h⟩, rfl⟩
  obtain ⟨j,hj⟩ := hit
  calc
    1 = indicator (r j) x := by simp [indicator, sub j hj]
    _ ≤ ∑ k ∈ u, indicator (r k) x :=
      Finset.single_le_sum (f := fun k => indicator (r k) x)
        (fun _ _ => Nat.zero_le _) (mem_univ j)

end CellPricing
