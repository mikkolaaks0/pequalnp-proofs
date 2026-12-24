import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Powerset

namespace FourPointPrice
open Finset

abbrev I := Fin 25
abbrev J := Fin 30

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

def line (j : J) : Finset I :=
  univ.filter (fun i => (rows.getD i.val 0).testBit j.val = true)

def K (L : J → Finset I) (S : Finset I) (j : J) := (S ∩ L j).card

set_option maxHeartbeats 2600000 in
theorem designCheck : ∀ p q : I,
    (univ.filter (fun j => p ∈ line j ∧ q ∈ line j)).card =
      if p = q then 6 else 1 := by
  decide




private theorem area_sum_on_line (L : J → Finset I) (S : Finset I) (j : J) (a : ℕ) :
    (∑ p ∈ S, if p ∈ L j then a else 0) = K L S j * a := by
  have h : S.filter (fun p => p ∈ L j) = S ∩ L j := by
    ext p
    simp
  rw [← Finset.sum_filter, h]
  simp [K, nsmul_eq_mul]

private theorem area_indicator_count {α : Type} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ x ∈ s, if P x then (1 : ℕ) else 0) = (s.filter P).card := by
  rw [← Finset.sum_filter]
  simp

theorem pencil (L : J → Finset I) (S : Finset I)
    (design : ∀ p q : I, (univ.filter (fun j => p ∈ L j ∧ q ∈ L j)).card =
      if p = q then 6 else 1) (p : I) :
    (∑ j : J, if p ∈ L j then K L S j else 0) = S.card + (if p ∈ S then 5 else 0) := by
  calc
    _ = ∑ j : J, ∑ q ∈ S, if p ∈ L j ∧ q ∈ L j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hp : p ∈ L j
      · simp only [hp, ite_true, true_and, area_sum_on_line, mul_one]
      · simp [hp]
    _ = ∑ q ∈ S, ∑ j : J, if p ∈ L j ∧ q ∈ L j then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ q ∈ S, (1 + if p = q then 5 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      rw [area_indicator_count, design p q]
      by_cases h : p = q <;> simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

def common (S : Finset I) : Finset J :=
  univ.filter (fun j => ∀ i ∈ S, i ∉ line j)

/-- Every exterior point is incident to a line missing all of S. -/
theorem small_closed (S : Finset I) (h : S.card ≤ 5) (i : I)
    (clr : ∀ j ∈ common S, i ∉ line j) : i ∈ S := by
  by_contra outside
  have count : (∑ j : J, if i ∈ line j then (1:ℕ) else 0) = 6 := by
    rw [area_indicator_count]
    simpa using designCheck i i
  have meet : ∀ j, i ∈ line j → 1 ≤ K line S j := by
    intro j hj
    by_contra no
    apply clr j _ hj
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro k hk hk'
    have hpos := card_pos.mpr (show (S ∩ line j).Nonempty from
      ⟨k,mem_inter.mpr ⟨hk,hk'⟩⟩)
    exact no hpos
  have total : (∑ j : J, if i ∈ line j then (1:ℕ) else 0) ≤
      ∑ j : J, if i ∈ line j then K line S j else 0 := by
    refine sum_le_sum (fun j _ => ?_)
    split
    · exact meet j ‹_›
    · exact le_rfl
  rw [count,pencil line S designCheck i] at total
  simp [outside] at total
  omega

/-- Count four-point sets avoiding row 1 by whether they meet s. -/
theorem counts (s : Finset I) (hs : s.card = 4) (h1 : 1 ∈ s) :
    let U : Finset I := univ.erase 1
    ((U \ s).powersetCard 4).card = 5985 ∧
    ((U.powersetCard 4) \ ((U \ s).powersetCard 4)).card = 4641 := by
  intro U
  have u : U.card = 24 := by simp [U,card_erase_of_mem]
  have e : U \ s = univ \ s := by
    ext i
    simp only [U, mem_sdiff, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun h => h.2,fun h => ⟨fun q => h (q.symm ▸ h1),h⟩⟩
  have v : (U \ s).card = 21 := by
    rw [e,card_sdiff_of_subset (subset_univ _),hs]
    decide
  have sub : (U \ s).powersetCard 4 ⊆ U.powersetCard 4 := by
    intro t ht
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨inc.trans sdiff_subset,sz⟩
  rw [card_sdiff_of_subset sub,card_powersetCard,card_powersetCard,u,v]
  decide

/-- A single price vector with no side bonus suffices on both sides. -/
theorem same_vector {W E : Type} (ok : W → Prop)
    (demand : E → ℕ) (load : E → W → ℕ) (p : E) (u : ℕ)
    (val : 10 * u < demand p) (cap : ∀ w, ok w → load p w ≤ u) :
    ∃ (l : ℕ) (side : W → Bool), ∀ o : Bool, ∃ (v : E) (k b : ℕ),
      10 * b < demand v + (if o then l else 11-l) * k ∧
      ∀ w, ok w → load v w + (if side w = o then k else 0) ≤ b := by
  refine ⟨1,fun _ => false,fun _ => ⟨p,0,u,?_,?_⟩⟩
  · simpa using val
  · simpa using cap

end FourPointPrice
