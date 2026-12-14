import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
How widely the overlaps of a rectangle cover must be distributed.

The indicator of nonincidence has 25 independent rows. The dual
vectors use weights 5 on the 24 allowed cells of a row and −19
elsewhere. Deleting a row or ignoring an entire column costs at
most one dimension. This gives a simultaneous lower bound for
every choice of rows and columns containing the errors, including
covers whose errors consist entirely of repeated cells.
-/
namespace CoverRank
open Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
abbrev P := Fin 25
abbrev J := Fin 30
def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (p : P) (j : J) : Prop := (table.getD p.val 0).testBit j.val = false

instance (p : P) (j : J) : Decidable (free p j) := by
  unfold free
  infer_instance

def entry (p : P) (j : J) : ℚ := if free p j then 1 else 0
def dual (q : P) (j : J) : ℚ := if free q j then 5 else -19

private theorem certificate : ∀ p q : P,
    (∑ j : J, if free p j then (if free q j then (5:ℤ) else -19) else 0)
      = if p = q then 120 else 0 := by decide +kernel

theorem duality (p q : P) :
    (∑ j : J, entry p j * dual q j) = if p = q then 120 else 0 := by
  have eq := congrArg (Int.cast : ℤ → ℚ) (certificate p q)
  rw [Int.cast_sum] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply sum_congr rfl
    intro j _
    unfold entry dual
    split_ifs <;> simp
  · split <;> simp

/-- If every undeleted row factors through the same family of vectors
    then at least as many vectors as undeleted rows are needed. -/
theorem dimension {ι : Type} [Fintype ι] (S : Finset P)
    (u : P → ι → ℚ) (v : ι → J → ℚ)
    (h : ∀ p ∉ S, ∀ j, (∑ i, u p i * v i j) = entry p j) :
    25 ≤ Fintype.card ι + S.card := by
  let A := univ \ S
  have li : LinearIndependent ℚ (fun x : ↥A => u x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c dep x
    have H (i : ι) : (∑ p : ↥A, c p * u p.val i) = 0 := by
      have q := congrFun dep i
      rw [Finset.sum_apply] at q
      simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using q
    have zero (j : J) : ∑ p : ↥A, c p * entry p.val j = 0 := by
      have f (p : ↥A) := h p.val (mem_sdiff.mp p.property).2 j
      simp_rw [← f, mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul,H]
      simp
    have eq : ∑ p : ↥A, c p * (∑ j, entry p.val j * dual x.val j) = 0 := by
      simp only [mul_sum,← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul,zero]
      simp
    simp_rw [duality, Subtype.val_inj] at eq
    simpa using eq
  have bound := li.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe] at bound
  unfold A at bound
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at bound
  have e : Fintype.card P = 25 := by simp [P]
  omega


theorem lineBudget {ι : Type} [Fintype ι] (u : P → ι → ℚ) (v : ι → J → ℚ)
    (S : Finset P) (T : Finset J)
    (h : ∀ p ∉ S, ∀ j ∉ T, (∑ i, u p i * v i j) = entry p j) :
    25 ≤ Fintype.card ι + S.card + T.card := by
  let delta (p : P) (j : J) := entry p j - ∑ i, u p i * v i j
  let r (p : P) : ι ⊕ ↥T → ℚ := Sum.elim (u p) (fun k => delta p k.val)
  let s : ι ⊕ ↥T → J → ℚ := Sum.elim v (fun k j => if k.val = j then 1 else 0)
  have f (p : P) (hp : p ∉ S) (j : J) : (∑ i, r p i * s i j) = entry p j := by
    rw [Fintype.sum_sum_type]
    simp only [r,s,Sum.elim_inl,Sum.elim_inr]
    by_cases hj : j ∈ T
    · have eq (k : ↥T) : k.val = j ↔ k = (⟨j,hj⟩ : ↥T) := by
        constructor
        · intro e; exact Subtype.ext e
        · intro e; exact congrArg Subtype.val e
      simp_rw [eq]
      simp [delta]
    · have ne (k : ↥T) : k.val ≠ j := by
        intro a
        exact hj (a ▸ k.property)
      simp [ne,h p hp j hj]
  have hb := dimension S r s f
  rw [Fintype.card_sum,Fintype.card_coe] at hb
  omega

/-- A rectangle cover with fourteen members cannot keep all its
    repetitions on ten rows and columns combined. -/
theorem overlaps (rows : Fin 14 → Finset P) (cols : Fin 14 → Finset J)
    (safe : ∀ i, ∀ p ∈ rows i, ∀ j ∈ cols i, free p j)
    (cover : ∀ p j, free p j → ∃ i, p ∈ rows i ∧ j ∈ cols i)
    (S : Finset P) (T : Finset J)
    (h : ∀ p ∉ S, ∀ j ∉ T, ∀ i k, p ∈ rows i → j ∈ cols i →
      p ∈ rows k → j ∈ cols k → i = k) : 11 ≤ S.card + T.card := by
  let u (p : P) (i : Fin 14) : ℚ := if p ∈ rows i then 1 else 0
  let v (i : Fin 14) (j : J) : ℚ := if j ∈ cols i then 1 else 0
  have eq (p : P) (hp : p ∉ S) (j : J) (hj : j ∉ T) :
      (∑ i, u p i * v i j) = entry p j := by
    by_cases hv : free p j
    · obtain ⟨i,hi,gi⟩ := cover p j hv
      rw [sum_eq_single i]
      · simp [u,v,entry,hi,gi,hv]
      · intro k _ hki
        by_cases hk : p ∈ rows k
        · have gk : j ∉ cols k := fun e => hki (h p hp j hj k i hk e hi gi)
          simp [v,gk]
        · simp [u,hk]
      · simp
    · have z (i : Fin 14) : u p i * v i j = 0 := by
        by_cases hi : p ∈ rows i
        · have gi : j ∉ cols i := fun e => hv (safe i p hi j e)
          simp [v,gi]
        · simp [u,hi]
      simp [entry,hv,z]
  have b := lineBudget u v S T eq
  rw [Fintype.card_fin] at b
  omega


/-- Eleven repeated cells can be chosen in different rows and in
    different columns. Hall's theorem assigns a dummy column to at
    most fourteen rows. Every remaining row gets a real repetition. -/
theorem matching (rows : Fin 14 → Finset P) (cols : Fin 14 → Finset J)
    (safe : ∀ i, ∀ p ∈ rows i, ∀ j ∈ cols i, free p j)
    (cover : ∀ p j, free p j → ∃ i, p ∈ rows i ∧ j ∈ cols i) :
    ∃ (R : Finset P) (g : P → J), R.card = 11 ∧ Set.InjOn g R ∧
      ∀ p ∈ R, ∃ i k, p ∈ rows i ∧ g p ∈ cols i ∧
        p ∈ rows k ∧ g p ∈ cols k ∧ i ≠ k := by
  classical
  let d (p : P) := univ.filter fun j : J => ∃ i k,
    p ∈ rows i ∧ j ∈ cols i ∧ p ∈ rows k ∧ j ∈ cols k ∧ i ≠ k
  let t (p : P) := (d p).disjSum (univ : Finset (Fin 14))
  have hall (A : Finset P) : A.card ≤ (A.biUnion t).card := by
    rcases A.eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h]
    let T := A.biUnion d
    have h : 11 ≤ (univ \ A).card + T.card := by
      apply overlaps rows cols safe cover
      intro p hp j hj i k pi ji pk jk
      have ap : p ∈ A := by simpa using hp
      by_contra neq
      exact hj (mem_biUnion.mpr ⟨p,ap,mem_filter.mpr
        ⟨mem_univ _,i,k,pi,ji,pk,jk,neq⟩⟩)
    have sub : T.disjSum (univ : Finset (Fin 14)) ⊆ A.biUnion t := by
      intro x hx
      rcases x with j | b
      · obtain ⟨p,hp,hj⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hx)
        exact mem_biUnion.mpr ⟨p,hp,inl_mem_disjSum.mpr hj⟩
      · exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr (mem_univ b)⟩
    apply le_trans _ (card_le_card sub)
    rw [card_disjSum,card_univ,Fintype.card_fin]
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
    have ca : A.card ≤ 25 := by simpa [P] using card_le_univ A
    have e : Fintype.card P = 25 := by simp [P]
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let U := univ.filter fun p : P => ∃ j, f p = Sum.inl j
  have large : 11 ≤ U.card := by
    have sub : (univ \ U).image f ⊆ (∅ : Finset J).disjSum (univ : Finset (Fin 14)) := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      rcases eq : f p with j | b
      · exact ((mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,j,eq⟩)).elim
      · exact inr_mem_disjSum.mpr (mem_univ b)
    have s := card_le_card sub
    rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),
        card_disjSum] at s
    simp [P] at s
    omega
  obtain ⟨R,sub,sz⟩ := exists_subset_card_eq large
  let g : P → J := fun p => Sum.elim id (fun _ => 0) (f p)
  have link (p : P) (hp : p ∈ R) : f p = Sum.inl (g p) := by
    obtain ⟨j,hj⟩ := (mem_filter.mp (sub hp)).2
    simp [g,hj]
  refine ⟨R,g,sz,?_,?_⟩
  · intro p hp q hq eq
    exact inj ((link p hp).trans ((congrArg Sum.inl eq).trans (link q hq).symm))
  · intro p hp
    have h := hf p
    rw [link p hp] at h
    exact (mem_filter.mp (inl_mem_disjSum.mp h)).2

end CoverRank
