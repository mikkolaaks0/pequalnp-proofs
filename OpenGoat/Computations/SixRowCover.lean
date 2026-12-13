import SeparatedCodes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The uniform six-row obstruction. Each column has twenty zero
   entries. If all thirteen rectangles have six rows then each
   required column needs at least four rectangles. Consequently
   all widths must be eight or nine. An eight-column rectangle
   cannot fit within the union of two lines. -/
namespace SixRowCover
open Finset
abbrev I := Fin 25
abbrev J := Fin 30
abbrev K := Fin 13

variable (M : I → Finset J)
  (rows : ∀ i, (M i).card = 6)
  (pair : ∀ i t, i ≠ t → (M i ∩ M t).card = 1)
  (cols : ∀ j, (univ.filter fun i => j ∈ M i).card = 5)

def count (S : Finset I) (j : J) := (S.filter fun i => j ∈ M i).card
def free (S : Finset I) := univ.filter fun j => count M S j = 0

lemma free_iff (S : Finset I) (j : J) :
    j ∈ free M S ↔ ∀ i ∈ S, j ∉ M i := by
  simp [free,count,filter_eq_empty_iff]

include rows pair in
lemma through (S : Finset I) (x : I) :
    (∑ j ∈ M x, count M S j) = S.card + if x ∈ S then 5 else 0 := by
  simp only [count,card_filter]
  rw [sum_comm]
  have entry (i : I) : (∑ j ∈ M x, if j ∈ M i then 1 else 0) =
      1 + (if i=x then 5 else 0) := by
    rw [← card_filter,filter_mem_eq_inter]
    by_cases h : i=x
    · subst i; simp [rows]
    · simp [pair x i (Ne.symm h),h]
  simp [entry,sum_add_distrib]

include rows pair in
lemma moments (S : Finset I) (h : S.card = 6) :
    (∑ j, count M S j) = 36 ∧ (∑ j, count M S j ^ 2) = 66 := by
  constructor
  · simp only [count,card_filter]
    rw [sum_comm]
    have eq (i : I) : (∑ j : J, if j ∈ M i then 1 else 0) = 6 := by
      rw [← card_filter,filter_mem_eq_inter,univ_inter,rows]
    simp [eq,h]
  · have eq (j : J) : count M S j ^ 2 =
        ∑ i ∈ S, if j ∈ M i then count M S j else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,pow_two]
      rfl
    simp_rw [eq]
    rw [sum_comm]
    have t : ∀ i ∈ S, (∑ j : J, if j ∈ M i then count M S j else 0) = 11 := by
      intro i hi
      rw [sum_ite_mem,univ_inter,through M rows pair]
      simp [hi,h]
    rw [sum_const_nat t,h]

def slack (m : ℕ) := m^2+2-(3*m + if m=0 then 2 else 0)

lemma slack_eq (m : ℕ) :
    slack m + (3*m + if m=0 then 2 else 0) = m^2+2 := by
  unfold slack
  apply Nat.sub_add_cancel
  by_cases h : m=0
  · simp [h]
  rw [ite_eq_right h]
  by_cases u : m=1
  · simp [u]
  have : 2 ≤ m := by omega
  nlinarith

lemma bound_count (m : ℕ) : 2*m ≤ 4 + slack m := by
  have t := slack_eq m
  by_cases h : m ≤ 2
  · omega
  have : 3 ≤ m := by omega
  rw [ite_eq_right (by omega : m ≠ 0)] at t
  nlinarith

include rows pair in
lemma budget (S : Finset I) (hs : S.card = 6) :
    (∑ j, slack (count M S j)) + 2*(free M S).card = 18 := by
  obtain ⟨l,r⟩ := moments M rows pair S hs
  have t := sum_congr (s₁:=univ) rfl (fun j _ => slack_eq (count M S j))
  simp only [sum_add_distrib,← mul_sum,l,r,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at t
  have e : (∑ j, if count M S j=0 then 2 else 0) = 2*(free M S).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
    exact mul_comm _ _
  omega

include rows pair in
lemma many (S : Finset I) (hs : S.card = 6) (large : 8 ≤ (free M S).card)
    (x : I) (hx : x ∉ S) (y : I) (ne : y ≠ x) (j0 : J) :
    ∃ j ∈ M x, j ≠ j0 ∧ j ∉ M y ∧ j ∉ free M S := by
  let T := (M x ∩ M y) ∪ {j0}
  have small : T.card ≤ 2 := by
    exact (card_union_le _ _).trans (by rw [pair x y (Ne.symm ne),card_singleton])
  have sl : (∑ j ∈ T, slack (count M S j)) ≤ 2 := by
    have cap := budget M rows pair S hs
    have sub := sum_le_sum_of_subset (f:=fun j => slack (count M S j)) (subset_univ T)
    omega
  have b := sum_le_sum (s:=T) fun j _ => bound_count (count M S j)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at b
  by_contra hn
  have incl : ∀ j ∈ M x, j ∉ T → count M S j = 0 := by
    intro j hj out
    have h : j ∈ free M S := by
      by_contra hb
      exact hn ⟨j,hj,fun e => out (mem_union_right _ (mem_singleton.mpr e)),
        fun m => out (mem_union_left _ (mem_inter.mpr ⟨hj,m⟩)),hb⟩
    exact (mem_filter.mp h).2
  have le : (∑ j ∈ M x, count M S j) ≤ ∑ j ∈ T, count M S j := by
    calc
      _ = ∑ j ∈ M x ∩ T, count M S j := by
        symm
        exact sum_subset inter_subset_left (fun j hj he =>
          incl j hj (fun h => he (mem_inter.mpr ⟨hj,h⟩)))
      _ ≤ _ := sum_le_sum_of_subset inter_subset_right
  rw [through M rows pair,hs,ite_eq_right hx] at le
  omega

variable (S : K → Finset I) (j0 : J) (sz : ∀ k, (S k).card = 6)
    (cov : ∀ x j, j ≠ j0 → j ∉ M x → ∃ k, x ∈ S k ∧ j ∈ free M (S k))

def lineSlots (j : J) := univ.filter fun k => j ∈ free M (S k)

include cols sz cov in
lemma four (j : J) (ne : j ≠ j0) : 4 ≤ (lineSlots M S j).card := by
  let T := univ.filter fun i => j ∈ M i
  have ht : T.card = 5 := cols j
  have sub : Tᶜ ⊆ (lineSlots M S j).biUnion S := by
    intro x hx
    have out : j ∉ M x := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨k,hk,hj⟩ := cov x j ne out
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hj⟩,hk⟩
  have h := (card_le_card sub).trans card_biUnion_le
  rw [card_compl,Fintype.card_fin,ht,sum_const_nat (fun k _ => sz k)] at h
  omega

include rows pair cols sz cov in
lemma eight (k : K) : 8 ≤ (free M (S k)).card := by
  let f := fun t => (free M (S t)).card
  have eq : (∑ t, f t) = ∑ j, (lineSlots M S j).card := by
    unfold f
    simp only [lineSlots,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [← card_filter,filter_mem_eq_inter,univ_inter]
  have low : 116 ≤ ∑ t, f t := by
    rw [eq]
    calc
      116 = ∑ _j ∈ univ.erase j0, (4:ℕ) := by simp
      _ ≤ ∑ j ∈ univ.erase j0, (lineSlots M S j).card := sum_le_sum
        fun j hj => four M cols S j0 sz cov j (mem_erase.mp hj).1
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  have cut : (∑ t ∈ univ.erase k, f t) ≤ 108 := by
    calc
      _ ≤ ∑ _t ∈ univ.erase k, (9:ℕ) := by
        refine sum_le_sum fun t _ => ?_
        have h := budget M rows pair _ (sz t)
        unfold f
        omega
      _ = 108 := by simp
  rw [← add_sum_erase _ f (mem_univ k)] at low
  change 8 ≤ f k
  omega

def code (i : I) := univ.filter fun k => i ∈ S k

include rows pair cols sz cov in
lemma two (x y : I) (ne : x ≠ y) : 2 ≤ (code S x \ code S y).card := by
  have pick : ∃ j ∈ M y, j ≠ j0 ∧ j ∉ M x := by
    by_contra hn
    have sub : M y ⊆ (M y ∩ M x) ∪ {j0} := by
      intro j hj
      by_cases h : j=j0
      · exact mem_union_right _ (mem_singleton.mpr h)
      have t : j ∈ M x := by
        by_contra out
        exact hn ⟨j,hj,h,out⟩
      exact mem_union_left _ (mem_inter.mpr ⟨hj,t⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [rows,pair y x (Ne.symm ne),card_singleton] at h
    omega
  obtain ⟨j,hy,hj,out⟩ := pick
  obtain ⟨k,hx,miss⟩ := cov x j hj out
  have noty : y ∉ S k := fun inside => (free_iff M _ _).mp miss y inside hy
  obtain ⟨b,hb,h0,h1,h2⟩ :=
    many M rows pair _ (sz k) (eight M rows pair cols S j0 sz cov k) y noty x ne j0
  obtain ⟨l,hl,bl⟩ := cov x b h0 h1
  have other : y ∉ S l := fun inside => (free_iff M _ _).mp bl y inside hb
  have diff : k ≠ l := fun e => h2 (e.symm ▸ bl)
  have sub : ({k,l} : Finset K) ⊆ code S x \ code S y := by
    simp [insert_subset_iff,code,hx,noty,hl,other]
  simpa [diff] using card_le_card sub

include rows pair cols sz cov in
theorem impossible : False := by
  let X := fun (i : I) (k : K) => if i ∈ S k then 1 else (0:ℕ)
  have degree (i : I) : SeparatedCodes.degree X i = (code S i).card := by
    simp only [SeparatedCodes.degree,X,code,card_filter]
  have intersect (i j : I) :
      SeparatedCodes.meet X i j = (code S i ∩ code S j).card := by
    have eq : code S i ∩ code S j = univ.filter fun k => i ∈ S k ∧ j ∈ S k := by
      ext k
      simp [code]
    rw [eq,card_filter]
    unfold SeparatedCodes.meet
    refine sum_congr rfl fun k _ => ?_
    by_cases h : i ∈ S k <;> by_cases g : j ∈ S k <;> simp [X,h,g]
  have sep (i j : I) (ne : i ≠ j) :
      SeparatedCodes.meet X i j + 2 ≤ SeparatedCodes.degree X i := by
    rw [degree,intersect]
    have t := two M rows pair cols S j0 sz cov i j ne
    have eq := card_sdiff_add_card_inter (code S i) (code S j)
    omega
  have hd (i : I) : 3 ≤ SeparatedCodes.degree X i := by
    obtain ⟨j,hj⟩ := exists_ne i
    have t := two M rows pair cols S j0 sz cov i j (Ne.symm hj)
    obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < (code S i \ code S j).card)
    have inS : i ∈ S k := (mem_filter.mp (mem_sdiff.mp hk).1).2
    have pick : ∃ z ∈ S k, i ≠ z := by
      by_contra hn
      have sub : S k ⊆ {i} := by
        intro z hz
        exact mem_singleton.mpr (by by_contra h; exact hn ⟨z,hz,Ne.symm h⟩)
      have aux := card_le_card sub
      rw [sz,card_singleton] at aux
      omega
    obtain ⟨z,hz,he⟩ := pick
    have pos : 0 < (code S i ∩ code S z).card := card_pos.mpr ⟨k,by simp [code,inS,hz]⟩
    have l := sep i z he
    rw [intersect] at l
    omega
  have binary (i k) : X i k ≤ 1 := by unfold X; split <;> decide
  have total : (∑ i, SeparatedCodes.degree X i) = 78 := by
    unfold SeparatedCodes.degree X
    rw [sum_comm]
    have each (k : K) : (∑ i : I, if i ∈ S k then 1 else (0:ℕ)) = 6 := by
      rw [← card_filter,filter_mem_eq_inter,univ_inter,sz]
    rw [sum_const_nat (fun k _ => each k),card_univ,Fintype.card_fin]
  have h := SeparatedCodes.gap X (Fintype.card_fin 25) (Fintype.card_fin 13) binary hd sep
  omega

-- An explicit instance of the incidence assumptions, followed by
-- the all-six-row subcase of task 1de54798df91. The omitted column
-- can be chosen arbitrarily and no tangent restrictions are needed.
def masks : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def lines (i : I) := (univ : Finset J).filter fun j =>
  (masks.getD i.val 0).testBit j.val = true

set_option maxHeartbeats 3000000 in
lemma table :
    (∀ i, (lines i).card = 6) ∧ (∀ i t, i ≠ t → (lines i ∩ lines t).card = 1) ∧
    (∀ j, (univ.filter fun i => j ∈ lines i).card = 5) := by
  decide +kernel

theorem six_only (A : Finset I) (B : Finset J) (R : Fin 12 → Finset I)
    (j0 : J) (ha : A.card = 6) (hr : ∀ k, (R k).card = 6)
    (clean : ∀ i ∈ A, ∀ j ∈ B, (masks.getD i.val 0).testBit j.val = false) :
    ∃ (i : I) (j : J), j ≠ j0 ∧ (masks.getD i.val 0).testBit j.val = false ∧
      ¬ (i ∈ A ∧ j ∈ B) ∧ ∀ k, i ∈ R k → ∃ t ∈ R k, ¬ (masks.getD t.val 0).testBit j.val = false := by
  classical
  by_contra hn
  let T : K → Finset I := Fin.cases A R
  have sz : ∀ k, (T k).card = 6 := by
    intro k
    refine Fin.cases ?_ (fun u => ?_) k
    · exact ha
    · exact hr u
  obtain ⟨hl,hp,hc⟩ := table
  apply impossible lines hl hp hc T j0 sz
  intro i j ne missed
  have zero : (masks.getD i.val 0).testBit j.val = false := by
    simpa [lines] using missed
  by_cases h : i ∈ A ∧ j ∈ B
  · refine ⟨0,h.1,(free_iff lines A j).mpr ?_⟩
    intro t ht
    simpa [lines] using clean t ht j h.2
  · have pick : ∃ k, i ∈ R k ∧ ∀ t ∈ R k, (masks.getD t.val 0).testBit j.val = false := by
      by_contra no
      apply hn
      refine ⟨i,j,ne,zero,h,?_⟩
      intro k hk
      by_contra all
      exact no ⟨k,hk,fun t ht => by by_contra bad; exact all ⟨t,ht,bad⟩⟩
    obtain ⟨k,hk,good⟩ := pick
    refine ⟨k.succ,hk,(free_iff lines (R k) j).mpr ?_⟩
    intro t ht
    simpa [lines] using good t ht

end SixRowCover
