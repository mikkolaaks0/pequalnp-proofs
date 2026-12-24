import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/- A deletion bound reduces both the pivot and every candidate rectangle
   to closed row sets. The price comparison below then needs no assumptions
   about distinct extensions, nor a lower bound on heavy rectangles. -/
namespace StableCover
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

def C (b : I → Finset J) (V : Finset I) : Finset J :=
  univ.filter (fun j => ∀ i ∈ V, j ∈ b i)

def K (b : I → Finset J) (z : I) (V : Finset I) : Finset I :=
  (univ.erase z).filter (fun i => C b V ⊆ b i)

def g (b : I → Finset J) (a : I → J → ℕ) (V : Finset I) : ℕ :=
  ∑ j ∈ C b V, ∑ i ∈ V, a i j

variable (b : I → Finset J) (a : I → J → ℕ) (z : I)

theorem anti {V W : Finset I} (s : V ⊆ W) : C b W ⊆ C b V := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hj).2 i (s hi)⟩

theorem extn (V : Finset I) (hz : z ∉ V) :
    V ⊆ K b z V ∧ C b (K b z V) = C b V ∧ z ∉ K b z V := by
  have sub : V ⊆ K b z V := by
    intro i hi
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
    · exact fun eq => hz (eq ▸ hi)
    · exact fun _ hj => (mem_filter.mp hj).2 i hi
  refine ⟨sub,Subset.antisymm (anti b sub) ?_,?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,fun _ hi => (mem_filter.mp hi).2 hj⟩
  · intro h
    exact (mem_erase.mp (mem_filter.mp h).1).1 rfl

theorem higher {V W : Finset I} (s : V ⊆ W) (e : C b V = C b W) :
    g b a V ≤ g b a W := by
  unfold g
  rw [e]
  exact sum_le_sum (fun j _ => sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => Nat.zero_le _))

def DeletionBound : Prop := ∀ W, K b z W = W → 233 ≤ g b a W →
  ∀ i ∈ W, C b (W.erase i) = C b W → g b a W ≤ 262 ∧ g b a (W.erase i) ≤ 232

theorem reduce (bound : DeletionBound b a z) (V : Finset I) (hz : z ∉ V) :
    (233 ≤ g b a V → K b z V = V) ∧ (g b a V ≤ 262 → g b a (K b z V) ≤ 262) := by
  obtain ⟨sub,ce,_⟩ := extn b z V hz
  have fixed : K b z (K b z V) = K b z V := by
    exact congrArg (fun U : Finset J => (univ.erase z).filter (fun i => U ⊆ b i)) ce
  by_cases eq : K b z V = V
  · simp [eq]
  have no : ¬ K b z V ⊆ V := fun t => eq (Subset.antisymm t sub)
  obtain ⟨i,hi,miss⟩ := not_subset.mp no
  have small : V ⊆ (K b z V).erase i := by
    intro p hp
    exact mem_erase.mpr ⟨fun h => miss (h ▸ hp),sub hp⟩
  have same : C b ((K b z V).erase i) = C b (K b z V) := by
    refine Subset.antisymm ?_ (anti b (erase_subset _ _))
    rw [ce]
    exact anti b small
  have le := higher b a sub ce.symm
  have le' := higher b a small (same.trans ce).symm
  by_cases big : 233 ≤ g b a (K b z V)
  · obtain ⟨up,after⟩ := bound _ fixed big i hi same
    exact ⟨fun _ => by omega,fun _ => up⟩
  · constructor <;> intro <;> omega

def cost (E : Finset (I × J)) (p : I × J → ℕ) (V : Finset I) : ℕ :=
  ∑ x ∈ E, if x.1 ∈ V ∧ x.2 ∈ C b V then p x else 0

theorem gap (bound : DeletionBound b a z)
    (E : Finset (I × J)) (p : I × J → ℕ)
    (total : 10000000 < ∑ x ∈ E, p x)
    (caps : ∀ W, z ∉ W → K b z W = W → g b a W ≤ 262 → cost b E p W ≤ 1000000)
    (T : Finset (Finset I)) (count : T.card ≤ 10)
    (avoid : ∀ V ∈ T, z ∉ V) (limited : ∀ V ∈ T, g b a V ≤ 262) :
    ∃ x ∈ E, ∀ V ∈ T, ¬ (x.1 ∈ V ∧ x.2 ∈ C b V) := by
  have each : ∀ V ∈ T, cost b E p V ≤ 1000000 := by
    intro V hV
    obtain ⟨sub,ce,miss⟩ := extn b z V (avoid V hV)
    have fixed : K b z (K b z V) = K b z V := by
      exact congrArg (fun U : Finset J => (univ.erase z).filter (fun i => U ⊆ b i)) ce
    refine le_trans ?_ (caps _ miss fixed ((reduce b a z bound V (avoid V hV)).2 (limited V hV)))
    unfold cost
    rw [ce]
    refine sum_le_sum (fun x _ => ?_)
    split
    · next h => simp [sub h.1,h.2]
    · exact Nat.zero_le _
  by_contra no
  have cmp : (∑ x ∈ E, p x) ≤ ∑ V ∈ T, cost b E p V := by
    unfold cost
    rw [sum_comm]
    refine sum_le_sum (fun x hx => ?_)
    have yes : ∃ V ∈ T, x.1 ∈ V ∧ x.2 ∈ C b V := by
      by_contra bad
      exact no ⟨x,hx,fun V hV h => bad ⟨V,hV,h⟩⟩
    obtain ⟨V,hV,h⟩ := yes
    have le := single_le_sum (f := fun S => if x.1 ∈ S ∧ x.2 ∈ C b S then p x else 0)
      (fun _ _ => Nat.zero_le _) hV
    simpa [h.1,h.2] using le
  have last : (∑ V ∈ T, cost b E p V) ≤ T.card * 1000000 := by
    simpa using sum_le_sum each
  omega

end StableCover
