import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open Finset

/- General count for a linear incidence system of order q. No field,
   coordinatization or classification of affine planes is needed.
   A column meets at most q rows, by disjointness of the remaining
   entries in those rows. Total incidence forces equality. For a fixed
   extra row, each of its q+1 columns then gives q-1 independent choices. -/
namespace ExtraRows

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {q : ℕ} (M : I → Finset J)

def col (c : J) := univ.filter fun i => c ∈ M i

variable (ni : Fintype.card I = q*q) (nj : Fintype.card J = q*(q+1))
  (size : ∀ i, (M i).card = q+1)
  (linear : ∀ i j, i ≠ j → ∀ a ∈ M i, a ∈ M j → ∀ b ∈ M i, b ∈ M j → a = b)

omit [DecidableEq I] in
include nj size linear in
lemma cap (c : J) : (col M c).card ≤ q := by
  let L := col M c
  let R := fun i => (M i).erase c
  have data (i) (hi : i ∈ L) : c ∈ M i := (mem_filter.mp hi).2
  have dis : (L : Set I).PairwiseDisjoint R := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro b hb hd
    exact (mem_erase.mp hb).1 (linear i j ne b (mem_erase.mp hb).2
      (mem_erase.mp hd).2 c (data i hi) (data j hj))
  have sub : L.biUnion R ⊆ (univ : Finset J).erase c := by
    intro b hb
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hb
    exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
  have h := card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem (mem_univ c),card_univ,nj] at h
  have step : ∀ i ∈ L, (R i).card = q := by
    intro i hi
    simp [R,card_erase_of_mem (data i hi),size]
  rw [sum_const_nat step] at h
  by_contra ht
  have lt : q+1 ≤ L.card := Nat.lt_of_not_ge ht
  have wall := Nat.mul_le_mul_right q lt
  rw [mul_comm (q+1) q] at wall
  have pos : 0 < q*(q+1) := by
    rw [← nj]
    exact Fintype.card_pos_iff.mpr ⟨c⟩
  omega

omit [DecidableEq I] in
include ni nj size linear in
lemma regular (c : J) : (col M c).card = q := by
  have total : (∑ c, (col M c).card) = ∑ _c : J, q := by
    simp only [col,card_filter]
    rw [sum_comm]
    have row : ∀ i ∈ (univ : Finset I), (∑ c : J, if c ∈ M i then 1 else 0) = q+1 := by
      intro i _
      simp [sum_ite_mem,size]
    rw [sum_const_nat row, sum_const_nat (m:=q) (fun _ _ => rfl),card_univ,card_univ,ni,nj]
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm q (q+1)]
  exact (sum_eq_sum_iff_of_le (fun i _ => cap M nj size linear i)).mp total c (mem_univ c)

abbrev hits (i : I) (S : Finset I) := ∀ c ∈ M i, ∃ j ∈ S, c ∈ M j

include ni nj size linear in
lemma at_row (i : I) :
    ((powersetCard (q+1) (univ : Finset I)).filter
      fun S => i ∉ S ∧ hits M i S).card = (q-1)^(q+1) := by
  classical
  let F := fun c : ↥(M i) => (col M c.val).erase i
  let W := (c : ↥(M i)) → ↥(F c)
  have fsize (c : ↥(M i)) : (F c).card = q-1 := by
    have mem : i ∈ col M c.val := mem_filter.mpr ⟨mem_univ _,c.property⟩
    exact (card_erase_of_mem mem).trans (congrArg (· - 1) (regular M ni nj size linear c.val))
  have count : (univ : Finset W).card = (q-1)^(q+1) := by
    rw [card_univ]
    unfold W
    rw [Fintype.card_pi]
    simp [Fintype.card_coe,fsize,size]
  let row := fun (f : W) c => (f c).val
  have hf (f : W) (c : ↥(M i)) : row f c ≠ i ∧ c.val ∈ M (row f c) := by
    obtain ⟨ne,hc⟩ := mem_erase.mp (f c).property
    exact ⟨ne,(mem_filter.mp hc).2⟩
  have key (f g : W) (c e : ↥(M i)) (he : row f c = row g e) : c = e := by
    have same := (hf g e).2
    rw [← he] at same
    exact Subtype.ext (linear i _ (hf f c).1.symm c.val c.property (hf f c).2
      e.val e.property same)
  let chooseSet := fun f : W => univ.image (row f)
  have card (f : W) : (chooseSet f).card = q+1 := by
    unfold chooseSet
    rw [card_image_of_injective _ (fun c e h => key f f c e h),card_univ,Fintype.card_coe,size]
  rw [← count]
  symm
  refine card_bij (fun f _ => chooseSet f) ?_ ?_ ?_
  · intro f _
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card f⟩,?_,?_⟩
    · intro hi
      obtain ⟨c,_,he⟩ := mem_image.mp hi
      exact (hf f c).1 he
    · intro c hc
      let e : ↥(M i) := ⟨c,hc⟩
      exact ⟨row f e,mem_image_of_mem _ (mem_univ e),(hf f e).2⟩
  · intro f _ g _ he
    funext c
    have hc : row f c ∈ chooseSet g := he ▸ mem_image_of_mem (row f) (mem_univ c)
    obtain ⟨e,_,h⟩ := mem_image.mp hc
    have eq := key g f e c h
    subst e
    exact Subtype.ext h.symm
  · intro S hs
    obtain ⟨hs,hi,hitsS⟩ := mem_filter.mp hs
    have pick (c : ↥(M i)) : ∃ j : ↥(F c), j.val ∈ S := by
      obtain ⟨j,hj,hc⟩ := hitsS c.val c.property
      have ne : j ≠ i := fun h => hi (h ▸ hj)
      exact ⟨⟨j,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,hc⟩⟩⟩,hj⟩
    let f : W := fun c => (pick c).choose
    refine ⟨f,mem_univ _,eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj
      obtain ⟨c,_,rfl⟩ := mem_image.mp hj
      exact (pick c).choose_spec
    · rw [card,(mem_powersetCard.mp hs).2]

include ni nj size linear in
theorem total :
    (∑ S ∈ powersetCard (q+1) (univ : Finset I),
      ((univ \ S).filter fun i => hits M i S).card) = q*q*(q-1)^(q+1) := by
  let sets := powersetCard (q+1) (univ : Finset I)
  have rearrange (S : Finset I) : ((univ \ S).filter fun i => hits M i S) =
      (univ.filter fun i => i ∉ S ∧ hits M i S) := by ext i; simp
  simp_rw [rearrange,card_filter]
  rw [sum_comm]
  have each (i : I) : (∑ S ∈ sets, if i ∉ S ∧ hits M i S then 1 else 0) = (q-1)^(q+1) := by
    rw [← card_filter]
    exact at_row M ni nj size linear i
  exact (sum_const_nat (fun i _ => each i)).trans (by rw [card_univ,ni])

end ExtraRows

set_option maxHeartbeats 1500000 in
theorem OG.S83c99eb4e8cf0dcdcbbaa226a395b33e : open Finset in
∀ M : Fin 25 → Finset (Fin 30),
  (∀ i, (M i).card = 6) →
  (∀ i j, i ≠ j → ∀ a ∈ M i, a ∈ M j → ∀ b ∈ M i, b ∈ M j → a = b) →
  let covers := fun (i : Fin 25) (S : Finset (Fin 25)) => ∀ c ∈ M i, ∃ j ∈ S, c ∈ M j
  (∑ S ∈ powersetCard 6 (univ : Finset (Fin 25)), ((univ \ S).filter fun i => covers i S).card) = 102400 := by
  intro M hsize hlinear covers
  have aux := ExtraRows.total (q:=5) M (Fintype.card_fin 25) (Fintype.card_fin 30) hsize hlinear
  refine Eq.trans ?_ (aux.trans (by decide))
  refine sum_congr rfl fun S _ => ?_
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,covers,ExtraRows.hits]
