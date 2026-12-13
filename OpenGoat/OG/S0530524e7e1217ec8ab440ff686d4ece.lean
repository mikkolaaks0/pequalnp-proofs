import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort

theorem OG.S0530524e7e1217ec8ab440ff686d4ece : ∀ (L : List (List Bool)) (P : List Bool → Prop) (f : List Bool → ℕ) (m : ℕ), (∀ v ∈ L, f v ≤ m) → (∀ v ∈ L, ∀ w ∈ L, f v = f w → (P v ↔ P w)) → ∃ S : List (List Bool), S.length ≤ m + 1 ∧ (∀ w ∈ S, w ∈ L) ∧ (∀ v ∈ L, ∃ w ∈ S, f w = f v) ∧ ((∃ v ∈ L, P v) ↔ ∃ w ∈ S, P w) := by
  intro L P f m bound agree
  classical
  by_cases nil : L = []
  · subst L
    exact ⟨[],by simp⟩
  let K := L.toFinset.image f
  have find (k : ℕ) (h : k ∈ K) : ∃ v ∈ L, f v = k := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
    exact ⟨v,List.mem_toFinset.mp hv,eq⟩
  let pick := fun k => if h : k ∈ K then Classical.choose (find k h) else []
  have ok (k) (hk : k ∈ K) : pick k ∈ L ∧ f (pick k) = k := by
    simp only [pick,dif_pos hk]
    exact Classical.choose_spec (find k hk)
  let S := K.toList.map pick
  have sub : K ⊆ Finset.range (m+1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((ok k hk).2 ▸ bound _ (ok k hk).1))
  have small : S.length ≤ m+1 := by
    have := Finset.card_le_card sub
    simpa [S] using this
  have valid (v) (hv : v ∈ S) : v ∈ L := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    exact (ok k (Finset.mem_toList.mp hk)).1
  have all (v) (hv : v ∈ L) : ∃ w ∈ S, f w = f v := by
    have h : f v ∈ K := Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩
    exact ⟨pick (f v),List.mem_map.mpr ⟨f v,Finset.mem_toList.mpr h,rfl⟩,(ok _ h).2⟩
  refine ⟨S,small,valid,all,?_,?_⟩
  · rintro ⟨v,hv,pv⟩
    obtain ⟨w,hw,eq⟩ := all v hv
    exact ⟨w,hw,(agree w (valid w hw) v hv eq).mpr pv⟩
  · rintro ⟨w,hw,pw⟩
    exact ⟨w,valid w hw,pw⟩
