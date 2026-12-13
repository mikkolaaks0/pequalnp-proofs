import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

theorem OG.S6a6af40e199896c2a708cb4f94e9d578 : ∀ (n : ℕ) (x : Fin n → Fin n → ℚ) (A B : Finset (Fin n)) (ε : ℚ), (∀ i j, 0 ≤ x i j) → (∀ i j, x i j = x j i) → let cut (S : Finset (Fin n)) : ℚ := ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j; (∀ S : Finset (Fin n), 1 ≤ S.card → S.card < n → 2 ≤ cut S) → 1 ≤ (A ∩ B).card → 1 ≤ (A \ B).card → 1 ≤ (B \ A).card → 1 ≤ (A ∪ B)ᶜ.card → cut A ≤ 2 + ε → cut B ≤ 2 + ε → let w := ∑ i ∈ A ∩ B, ∑ j ∈ A \ B, x i j; 1 - ε / 2 ≤ w ∧ w ≤ 1 + 2 * ε := by
  intro n x A B err pos symm cut lo hp hq hr hs ca cb w
  let P := A ∩ B
  let Q := A \ B
  let R := B \ A
  let S := (A ∪ B)ᶜ
  let W := fun (U V : Finset (Fin n)) => ∑ i ∈ U, ∑ j ∈ V, x i j
  have symmetry (U V) : W U V = W V U := by
    unfold W
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => symm j i
  have add (U V T) (dis : Disjoint U V) : W (U ∪ V) T = W U T + W V T :=
    Finset.sum_union dis
  have mono (U V T) (sub : V ⊆ T) : W U V ≤ W U T := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => pos i j)
  have link (U V : Finset (Fin n)) (dis : Disjoint U V) :
      cut U + cut V = cut (U ∪ V) + 2 * W U V := by
    let T := (U ∪ V)ᶜ
    have hu : Uᶜ = V ∪ T := by
      ext i
      have h : i ∈ U → i ∉ V := fun hi => Finset.disjoint_left.mp dis hi
      simp [T]
      tauto
    have hv : Vᶜ = U ∪ T := by
      ext i
      have h : i ∈ U → i ∉ V := fun hi => Finset.disjoint_left.mp dis hi
      simp [T]
      tauto
    have d1 : Disjoint U T := Finset.disjoint_left.mpr fun i hi ht =>
      (Finset.mem_compl.mp ht) (Finset.mem_union.mpr (.inl hi))
    have d2 : Disjoint V T := Finset.disjoint_left.mpr fun i hi ht =>
      (Finset.mem_compl.mp ht) (Finset.mem_union.mpr (.inr hi))
    change W U Uᶜ + W V Vᶜ = W (U ∪ V) T + 2 * W U V
    rw [hu,hv,symmetry U (V ∪ T),symmetry V (U ∪ T),add _ _ _ d2,add _ _ _ d1,
      add _ _ _ dis,symmetry V U,symmetry T U,symmetry T V]
    ring
  have proper (U V : Finset (Fin n)) (d : Disjoint U V)
      (u : 1 ≤ U.card) (v : 1 ≤ V.card) : 2 ≤ cut U := by
    have h := Finset.card_le_univ (U ∪ V)
    rw [Finset.card_union_of_disjoint d,Fintype.card_fin] at h
    exact lo U u (by omega)
  have pq : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).2
  have rs : Disjoint R S := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_compl.mp hj) (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mp hi).1))
  have pr : Disjoint P R := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).1
  have ap : P ∪ Q = A := by ext i; simp [P,Q]
  have ar : R ∪ S = Aᶜ := by ext i; simp [R,S]; tauto
  have bp : P ∪ R = B := by ext i; simp [P,R]; tauto
  have across : W P Q + W R S ≤ cut B := by
    have x1 := mono P Q Bᶜ (fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
    have x2 := mono R S Bᶜ (fun i hi => Finset.mem_compl.mpr (fun k =>
      (Finset.mem_compl.mp hi) (Finset.mem_union.mpr (.inr k))))
    have h := add_le_add x1 x2
    rw [← add _ _ _ pr,bp] at h
    exact h
  have complement : cut Aᶜ = cut A := by
    change W Aᶜ Aᶜᶜ = W A Aᶜ
    rw [compl_compl,symmetry]
  have first := link P Q pq
  have second := link R S rs
  rw [ap] at first
  rw [ar,complement] at second
  have p := proper P Q pq hp hq
  have q := proper Q P pq.symm hq hp
  have r := proper R S rs hr hs
  have s := proper S R rs.symm hs hr
  change 1 - err / 2 ≤ W P Q ∧ W P Q ≤ 1 + 2 * err
  constructor <;> linarith
