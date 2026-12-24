import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/- Column-state generation and the exact effect of a stable deletion. -/
namespace WeightedErase
open Finset

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]

def common (b : I → Finset J) (V : Finset I) : Finset J :=
  univ.filter (fun j => ∀ i ∈ V, j ∈ b i)

def states (b : I → Finset J) : List I → Finset (Finset J)
  | [] => {univ}
  | i :: l => states b l ∪ (states b l).image (fun C => C ∩ b i)

/-- The repeated meet construction reaches every common column set.
    No assumption about column closure is necessary. -/
theorem reaches (b : I → Finset J) (L : List I) (V : Finset I)
    (sub : ∀ i ∈ V, i ∈ L) : common b V ∈ states b L := by
  induction L generalizing V with
  | nil =>
    have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      exact List.not_mem_nil (sub i hi)
    simp [e,states,common]
  | cons i l ih =>
    rw [states]
    by_cases h : i ∈ V
    · have sub' : ∀ p ∈ V.erase i, p ∈ l := by
        intro p hp
        obtain ⟨ne,m⟩ := mem_erase.mp hp
        exact (List.mem_cons.mp (sub p m)).resolve_left ne
      refine mem_union_right _ (mem_image.mpr ⟨_, ih _ sub', ?_⟩)
      ext j
      simp only [common, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · intro w p hp
        by_cases e : p = i
        · exact e.symm ▸ w.2
        · exact w.1 p (mem_erase.mpr ⟨e,hp⟩)
      · intro w
        exact ⟨fun p hp => w p (mem_of_mem_erase hp),w i h⟩
    · refine mem_union_left _ (ih _ ?_)
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => h (eq ▸ hp))

def weight (b : I → Finset J) (a : I → J → ℕ) (V : Finset I) :=
  ∑ j ∈ common b V, ∑ i ∈ V, a i j

theorem stable (b : I → Finset J) (a : I → J → ℕ) (V : Finset I) (p : I)
    (hp : p ∈ V) (eq : common b (V.erase p) = common b V) :
    weight b a (V.erase p) + (∑ j ∈ common b V, a p j) = weight b a V := by
  unfold weight
  rw [eq, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => sum_erase_add _ _ hp

end WeightedErase
