import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

/- Equivariance of a cover by compatible parts. A part may be any
   subset of a rectangle. No maximality or surjectivity is needed. -/
namespace PlaneTransport
open Finset

variable {I J K : Type} [DecidableEq I] [DecidableEq J]

def compatible (z : I → J → Prop) (s : Finset (I × J)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, z x.1 y.2

def covered (z : I → J → Prop) (E : Finset (I × J)) (K : Type) : Prop :=
  ∃ r : K → Finset (I × J), (∀ k, compatible z (r k)) ∧ ∀ x ∈ E, ∃ k, x ∈ r k

/-- Pull a cover back along a point map and a column map. Restrict its
    preimages to E so that no global finiteness assumption is needed. -/
theorem pullback {z : I → J → Prop} {E F : Finset (I × J)}
    (p : I → I) (q : J → J)
    (reflect : ∀ i j, z (p i) (q j) → z i j)
    (incl : ∀ x ∈ E, (p x.1, q x.2) ∈ F)
    (cov : covered z F K) : covered z E K := by
  obtain ⟨r, hr, hit⟩ := cov
  refine ⟨fun k => E.filter (fun x => (p x.1, q x.2) ∈ r k), ?_, ?_⟩
  · intro k x hx y hy
    exact reflect _ _ (hr k _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2)
  · intro x hx
    obtain ⟨k,hk⟩ := hit _ (incl x hx)
    exact ⟨k, mem_filter.mpr ⟨hx,hk⟩⟩

/-- All images of an excluded residual, and their supersets, are
    excluded by the same bound on the number of parts. -/
theorem transport {z : I → J → Prop} {E F : Finset (I × J)}
    (p : I → I) (q : J → J)
    (reflect : ∀ i j, z (p i) (q j) → z i j)
    (incl : ∀ x ∈ E, (p x.1, q x.2) ∈ F)
    (ex : ¬ covered z E K) : ¬ covered z F K :=
  fun cov => ex (pullback p q reflect incl cov)

end PlaneTransport
