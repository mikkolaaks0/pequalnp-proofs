import BandProtocol

/- Actual disjoint rectangle protocols on the band.
   A leaf supplies one bit at which every pair in its rectangle differs.
   Different leaves can supply different bits or opposite orientations. -/
namespace BandProtocol
open Finset
open WeightedBand
open HammingBand

variable {n a d : ℕ}

abbrev X (n a d : ℕ) := Side n a d 0
abbrev Y (n a d : ℕ) := Side n a d 1

inductive Protocol : ℕ → Finset (X n a d) → Finset (Y n a d) → Prop where
  | leaf {A : Finset (X n a d)} {B : Finset (Y n a d)} (i : Fin n)
      (bit : ∀ x ∈ A, ∀ y ∈ B, (i ∈ x.val ↔ i ∉ y.val)) : Protocol 1 A B
  | rows {p q : ℕ} {A C : Finset (X n a d)} {B : Finset (Y n a d)} (sep : Disjoint A C) :
      Protocol p A B → Protocol q C B → Protocol (p+q) (A ∪ C) B
  | cols {p q : ℕ} {A : Finset (X n a d)} {B D : Finset (Y n a d)} (sep : Disjoint B D) :
      Protocol p A B → Protocol q A D → Protocol (p+q) A (B ∪ D)

lemma bit_edge {p q : ℕ} (x : Side n a d p) (y : Side n a d q) (i : Fin n)
    (bit : i ∈ x.val ↔ i ∉ y.val) :
    matrix x y = if flipBit x.val i = y.val then 1 else 0 := by
  unfold matrix
  rw [sum_eq_single i]
  · intro j _ ne
    have move : (i ∈ flipBit x.val j) ↔ i ∈ x.val := by
      by_cases h : j ∈ x.val <;> simp [flipBit,h,ne.symm]
    have hn : flipBit x.val j ≠ y.val := by
      intro he
      rw [he] at move
      exact iff_not_self (move.trans bit)
    simp [hn]
  · simp

lemma single_value {p q : ℕ} (x : Side n a d p) (B : Finset (Side n a d q))
    (i : Fin n) (bit : ∀ y ∈ B, i ∈ x.val ↔ i ∉ y.val)
    (v : Side n a d q → ℕ) :
    (∑ y ∈ B, matrix x y * v y)^2 = ∑ y ∈ B, matrix x y * v y ^ 2 := by
  by_cases h : ∃ y ∈ B, flipBit x.val i = y.val
  · obtain ⟨y,hy,he⟩ := h
    have zero (z) (hz : z ∈ B) (ne : z ≠ y) : matrix x z = 0 := by
      have ht : flipBit x.val i ≠ z.val := fun e => ne (Subtype.ext (e.symm.trans he))
      simp [bit_edge x z i (bit z hz),ht]
    rw [sum_eq_single_of_mem y hy (fun z hz ne => by rw [zero z hz ne,zero_mul]),
      sum_eq_single_of_mem y hy (fun z hz ne => by rw [zero z hz ne,zero_mul])]
    simp [bit_edge x y i (bit y hy),he]
  · have zero (z) (hz : z ∈ B) : matrix x z = 0 := by
      have ht : flipBit x.val i ≠ z.val := fun e => h ⟨z,hz,e⟩
      simp [bit_edge x z i (bit z hz),ht]
    rw [sum_eq_zero (fun z hz => by rw [zero z hz,zero_mul]),
      sum_eq_zero (fun z hz => by rw [zero z hz,zero_mul])]
    decide

lemma column_one (A : Finset (X n a d)) (y : Y n a d)
    (i : Fin n) (bit : ∀ x ∈ A, i ∈ x.val ↔ i ∉ y.val) :
    (∑ x ∈ A, matrix x y) ≤ 1 := by
  by_cases h : ∃ x ∈ A, flipBit x.val i = y.val
  · obtain ⟨x,hx,he⟩ := h
    have z (u) (hu : u ∈ A) (ne : u ≠ x) : matrix u y = 0 := by
      have hn : flipBit u.val i ≠ y.val := by
        intro he'
        have e := congrArg (fun s => flipBit s i) (he'.trans he.symm)
        simp only [twice] at e
        exact ne (Subtype.ext e)
      simp [bit_edge u y i (bit u hu),hn]
    rw [sum_eq_single_of_mem x hx z]
    simp [bit_edge x y i (bit x hx), he]
  · have z (x) (hx : x ∈ A) : matrix x y = 0 := by
      have hn : flipBit x.val i ≠ y.val := fun e => h ⟨x,hx,e⟩
      simp [bit_edge x y i (bit x hx),hn]
    rw [sum_eq_zero z]
    decide

lemma accounting {A : Finset (X n a d)} {B : Finset (Y n a d)} {p : ℕ}
    (h : Protocol p A B) (u : X n a d → ℕ) (v : Y n a d → ℕ) :
    Tree p (∑ x ∈ A, u x ^ 2) (∑ y ∈ B, v y ^ 2)
      (∑ x ∈ A, u x * ∑ y ∈ B, matrix x y * v y) := by
  induction h with
  | @leaf A B i bit =>
    refine matching A u (fun x => ∑ y ∈ B, matrix x y * v y) le_rfl ?_
    calc
      _ = ∑ x ∈ A, ∑ y ∈ B, matrix x y * v y ^ 2 :=
        sum_congr rfl fun x hx => single_value x B i (bit x hx) v
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun y hy => ?_
        rw [← sum_mul]
        exact (Nat.mul_le_mul_right _ (column_one A y i (fun x hx => bit x hx y hy))).trans
          (by rw [one_mul])
  | rows sep _ _ h g =>
    rw [sum_union sep,sum_union sep]
    exact .rows h g
  | cols sep _ _ h g =>
    simp only [sum_union sep, mul_add, sum_add_distrib]
    exact .cols h g

theorem leaf_bound (a d k p : ℕ) (ha : 1 ≤ a) (hd : 3 ≤ d) (hk : k ≤ 4)
    (protocol : Protocol p (univ : Finset (X (2*a+d+k) a d)) univ) :
    2 * base a d (2*a+d+k) < p := by
  exact bound a d k p ha hd hk (fun u v => accounting protocol u v)

end BandProtocol
