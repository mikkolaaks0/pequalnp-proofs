import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/- A cap and a list of conditional caps certify an integral lower bound.
   The family of admissible sets can be enlarged before checking caps.
   The statements below do not assume that chosen sets are distinct. -/
namespace ConditionalCaps
open Finset

variable {X R J : Type} [DecidableEq X]

theorem load_bound (E : Finset X) (p : X → ℕ) (u : Finset J)
    (r : J → Finset X) (cover : ∀ x ∈ E, ∃ i ∈ u, x ∈ r i)
    (d : ℕ) (ok : ∀ i ∈ u, (∑ x ∈ r i, p x) ≤ d) :
    (∑ x ∈ E, p x) ≤ u.card * d := by
  calc
    (∑ x ∈ E, p x) ≤ ∑ x ∈ E, ∑ i ∈ u, if x ∈ r i then p x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨i, hi, hxi⟩ := cover x hx
      simpa only [hxi, ↓reduceIte] using single_le_sum
        (f := fun j => if x ∈ r j then p x else 0) (fun _ _ => Nat.zero_le _) hi
    _ = ∑ i ∈ u, ∑ x ∈ E, if x ∈ r i then p x else 0 := sum_comm
    _ ≤ ∑ _ ∈ u, d := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      apply le_trans _ (ok i hi)
      exact sum_le_sum_of_subset fun _ hx => (mem_filter.mp hx).2
    _ = u.card * d := by simp

def prices (E : Finset X) (legal : Finset X → Prop) (n : ℕ) : Prop :=
  ∃ (p : X → ℕ) (d : ℕ), (n+1)*d < ∑ x ∈ E, p x ∧
    ∀ r, legal r → d < (∑ x ∈ r, p x) →
      ∃ (v : X → ℕ) (b : ℕ), n*b < (∑ x ∈ E \ r, v x) ∧
        ∀ s, legal s → (∑ x ∈ s, v x) ≤ b

/-- If the residual grows and the allowed sets shrink then the same
    hierarchy of prices is valid, including on nonmaximal members. -/
theorem transfer {E H : Finset X} {big small : Finset X → Prop} {n : ℕ}
    (sub : E ⊆ H) (grow : ∀ s, small s → ∃ r, big r ∧ s ⊆ r)
    (cert : prices E big n) : prices H small n := by
  obtain ⟨p,d,h,child⟩ := cert
  refine ⟨p,d,lt_of_lt_of_le h (sum_le_sum_of_subset sub), ?_⟩
  intro t ht level
  obtain ⟨r, hr, tr⟩ := grow t ht
  obtain ⟨v,b,hv,cap⟩ := child r hr (lt_of_lt_of_le level (sum_le_sum_of_subset tr))
  have rest : E \ r ⊆ H \ t := by
    intro x hx
    obtain ⟨he, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨sub he, fun hxt => hn (tr hxt)⟩
  refine ⟨v,b,lt_of_lt_of_le hv (sum_le_sum_of_subset rest), ?_⟩
  intro a ha
  obtain ⟨s, hs, inc⟩ := grow a ha
  exact le_trans (sum_le_sum_of_subset inc) (cap s hs)

/-- Erase one heavy position, even if a different position uses
    the very same set, and apply the corresponding conditional cap. -/
theorem exclude [DecidableEq J] {E : Finset X} {legal : Finset X → Prop} {n : ℕ}
    (cert : prices E legal n) (u : Finset J) (r : J → Finset X)
    (len : u.card = n + 1) (ok : ∀ i ∈ u, legal (r i)) :
    ¬ ∀ x ∈ E, ∃ i ∈ u, x ∈ r i := by
  intro cover
  obtain ⟨p,d,h,child⟩ := cert
  have heavy : ∃ i ∈ u, d < ∑ x ∈ r i, p x := by
    by_contra hn
    have low : ∀ i ∈ u, (∑ x ∈ r i, p x) ≤ d :=
      fun i hi => Nat.le_of_not_gt (fun hl => hn ⟨i,hi,hl⟩)
    have bad := load_bound E p u r cover d low
    rw [len] at bad
    exact Nat.not_le_of_lt h bad
  obtain ⟨i, hi, over⟩ := heavy
  obtain ⟨v,b,hv,cap⟩ := child (r i) (ok i hi) over
  have cover' : ∀ x ∈ E \ r i, ∃ j ∈ u.erase i, x ∈ r j := by
    intro x hx
    obtain ⟨he,hn⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,hxj⟩ := cover x he
    have ne : j ≠ i := fun e => hn (e ▸ hxj)
    exact ⟨j,mem_erase.mpr ⟨ne,hj⟩,hxj⟩
  have bad := load_bound _ v _ r cover' b
    (fun j hj => cap _ (ok j (mem_of_mem_erase hj)))
  rw [card_erase_of_mem hi, len, Nat.add_sub_cancel] at bad
  exact Nat.not_le_of_lt hv bad

theorem eleven {E : Finset X} {legal : Finset X → Prop}
    (cert : prices E legal 10) (f : R → Finset X) (T : List R)
    (len : T.length = 11) (ok : ∀ r ∈ T, legal (f r)) :
    ¬ ∀ x ∈ E, ∃ r ∈ T, x ∈ f r := by
  intro cover
  apply exclude cert (univ : Finset (Fin T.length)) (fun k => f (T.get k))
    (by simp [len]) (fun k _ => ok _ (List.get_mem T k))
  intro x hx
  obtain ⟨r,hr,hxr⟩ := cover x hx
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
  exact ⟨i, mem_univ _, by simpa only [hi] using hxr⟩

end ConditionalCaps
