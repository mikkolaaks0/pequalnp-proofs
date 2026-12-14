import OpenGoat.Computations.AffineProfile
import OpenGoat.Computations.CoverEnergy

/-!
Large rectangles and rigidity for covers of multiplicity at most two.

CoverEnergy forces at least 713 visits to the allowed cells. Each
6 by 9 rectangle contributes 54, and every other shape contributes at
most 50. The difference between the two bounds limits the total area
that can be lost when replacing the cover by smaller rectangles.
-/

namespace CoverEnergy
open Finset
set_option maxHeartbeats 1300000
abbrev I := Fin 14
abbrev Rows := I → Finset P
abbrev Cols := I → Finset J

def size (R : Rows) (T : Cols) (i : I) := (R i).card * (T i).card
def largest (R : Rows) (T : Cols) : Finset I :=
  univ.filter fun i => (R i).card = 6 ∧ (T i).card = 9

structure DoubleCover (R : Rows) (T : Cols) : Prop where
  safe : ∀ i, ∀ p ∈ R i, ∀ j ∈ T i, free p j
  full : ∀ p j, free p j → ∃ i, p ∈ R i ∧ j ∈ T i
  low : ∀ j p, (hits R T j p).card ≤ 2

lemma count (R : Rows) (T : Cols) : (∑ i, size R T i) =
    ∑ z : J × P, (hits R T z.1 z.2).card := by
  let f (i : I) (z : J × P) : ℕ := if z.2 ∈ R i ∧ z.1 ∈ T i then 1 else 0
  have one (i : I) : size R T i = ∑ z, f i z := by
    unfold f
    rw [← sum_filter]
    have eq : (univ.filter fun z : J × P => z.2 ∈ R i ∧ z.1 ∈ T i) =
        (T i).product (R i) := by
      ext z
      simp [and_comm]
    rw [eq]
    simp [size,mul_comm]
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  unfold f hits
  rw [← sum_filter]
  simp

private theorem cells : (∑ z : J × P, if free z.2 z.1 then (1:ℕ) else 0) = 600 := by
  decide +kernel

variable {R : Rows} {T : Cols}

theorem DoubleCover.visits (h : DoubleCover R T) : 713 ≤ ∑ i, size R T i := by
  have each (z : J × P) :
      (if free z.2 z.1 then 1 else 0) + (if (hits R T z.1 z.2).card = 2 then 1 else 0)
        ≤ (hits R T z.1 z.2).card := by
    by_cases ok : free z.2 z.1
    · obtain ⟨i,a,b⟩ := h.full _ _ ok
      have pos : 0 < (hits R T z.1 z.2).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,a,b⟩⟩
      rw [ite_eq_left ok]
      split <;> omega
    · rw [ite_eq_right ok]
      split <;> omega
  have k := sum_le_sum (s := univ) fun z _ => each z
  rw [sum_add_distrib,cells,← sum_filter,← count] at k
  simp only [sum_const,nsmul_eq_mul,mul_one] at k
  have lo := rectangles R T h.safe h.full h.low
  apply le_trans (Nat.add_le_add_left lo 600)
  simpa using k

lemma DoubleCover.miss (h : DoubleCover R T) (i : I) :
    ∀ p ∈ R i, ∀ j ∈ T i, Repeated.geometricPlane.a p j = 0 := by
  intro p hp j hj
  have v : Repeated.free p j := h.safe i p hp j hj
  exact ite_eq_left v

lemma DoubleCover.ceiling (h : DoubleCover R T) (i : I) :
    size R T i ≤ 50 + (if i ∈ largest R T then 4 else 0) := by
  rcases Repeated.area Repeated.geometricPlane (R i) (T i) (h.miss i) with e|⟨a,b⟩
  · exact e.trans (Nat.le_add_right _ _)
  · simp [size,largest,a,b]

theorem DoubleCover.cap (h : DoubleCover R T) :
    ∑ i, size R T i ≤ 700 + 4 * (largest R T).card := by
  have b := sum_le_sum (s := univ) fun i _ => h.ceiling i
  rw [sum_add_distrib,← sum_filter] at b
  simpa [I,mul_comm] using b

theorem DoubleCover.four (h : DoubleCover R T) : 4 ≤ (largest R T).card := by
  have := h.cap
  have := h.visits
  omega

theorem DoubleCover.once (h : DoubleCover R T) (i : I) :
    63 ≤ size R T i + 4 * (largest R T).card := by
  let f (k : I) := 50 + (if k ∈ largest R T then 4 else 0)
  have lower (k : I) : size R T k ≤ f k := h.ceiling k
  have gap := single_le_sum (f := fun k => f k - size R T k)
    (fun k _ => Nat.zero_le _) (mem_univ i)
  rw [sum_tsub_distrib _ (fun k _ => lower k)] at gap
  have sum : (∑ k, f k) = 700 + 4 * (largest R T).card := by
    unfold f
    rw [sum_add_distrib,← sum_filter]
    simp [I,mul_comm]
  rw [sum] at gap
  have gi : 50 ≤ f i := Nat.le_add_right _ _
  have cap := h.cap
  have := h.visits
  omega

private theorem sides : ∀ k : Fin 26, ∀ n : Fin 31,
    k.val ≤ Repeated.upper n.val → 47 ≤ k.val * n.val →
    4 ≤ k.val ∧ 4 ≤ n.val := by decide +kernel

theorem DoubleCover.widths (h : DoubleCover R T) (near : (largest R T).card ≤ 4) (i : I) :
    4 ≤ (R i).card ∧ 4 ≤ (T i).card := by
  have a : (R i).card ≤ 25 := by simpa [P] using card_le_univ (R i)
  have b : (T i).card ≤ 30 := by simpa [J] using card_le_univ (T i)
  have c := Repeated.arbitraryPlane Repeated.geometricPlane (R i) (T i) (h.miss i)
  have r := h.once i
  unfold size at r
  exact sides ⟨_,Nat.lt_succ_of_le a⟩ ⟨_,Nat.lt_succ_of_le b⟩ c (by dsimp; omega)

theorem DoubleCover.smaller (h : DoubleCover R T) {R' : Rows} {T' : Cols}
    (a : ∀ i, R' i ⊆ R i) (b : ∀ i, T' i ⊆ T i)
    (keep : ∀ p j, free p j → ∃ i, p ∈ R' i ∧ j ∈ T' i) :
    DoubleCover R' T' := by
  refine ⟨fun i p hp j hj => h.safe i p (a i hp) j (b i hj),keep,?_⟩
  intro j p
  apply le_trans _ (h.low j p)
  apply card_le_card
  intro i hi
  obtain ⟨_,x,y⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,a i x,b i y⟩

/-- All area lost in any simultaneous restriction is charged against
    the excess of the number of maximum rectangles over the minimum. -/
theorem DoubleCover.loss (h : DoubleCover R T) {R' : Rows} {T' : Cols}
    (a : ∀ i, R' i ⊆ R i) (b : ∀ i, T' i ⊆ T i)
    (keep : ∀ p j, free p j → ∃ i, p ∈ R' i ∧ j ∈ T' i) :
    13 + (∑ i, (size R T i - size R' T' i)) ≤ 4 * (largest R T).card := by
  have sm (i : I) : size R' T' i ≤ size R T i :=
    Nat.mul_le_mul (card_le_card (a i)) (card_le_card (b i))
  have sub := sum_le_sum (s := univ) (fun i _ => sm i)
  have g := (h.smaller a b keep).visits
  have := h.cap
  rw [sum_tsub_distrib _ (fun i _ => sm i)]
  omega

/-- With exactly four maximum rectangles no row or column of even a
    single rectangle can be removed while retaining coverage. -/
theorem DoubleCover.rigid (h : DoubleCover R T) (near : (largest R T).card ≤ 4)
    {R' : Rows} {T' : Cols}
    (a : ∀ i, R' i ⊆ R i) (b : ∀ i, T' i ⊆ T i)
    (keep : ∀ p j, free p j → ∃ i, p ∈ R' i ∧ j ∈ T' i) :
    R' = R ∧ T' = T := by
  have g := h.loss a b keep
  have each (i : I) : (R' i).card = (R i).card ∧ (T' i).card = (T i).card := by
    have low := single_le_sum (f := fun k => size R T k - size R' T' k)
      (fun k _ => Nat.zero_le _) (mem_univ i)
    have gap : size R T i ≤ size R' T' i + 3 := by omega
    unfold size at gap
    have x := card_le_card (a i)
    have y := card_le_card (b i)
    obtain ⟨w,z⟩ := h.widths near i
    constructor
    · by_contra ne
      have m := Nat.mul_le_mul (show (R' i).card + 1 ≤ (R i).card by omega) (le_refl (T i).card)
      have := Nat.mul_le_mul_left (R' i).card y
      rw [Nat.add_mul,one_mul] at m
      omega
    · by_contra ne
      have m := Nat.mul_le_mul (le_refl (R i).card) (show (T' i).card + 1 ≤ (T i).card by omega)
      have := Nat.mul_le_mul_right (T' i).card x
      rw [Nat.mul_add,mul_one] at m
      omega
  exact ⟨funext fun i => eq_of_subset_of_card_le (a i) (each i).1.ge,
         funext fun i => eq_of_subset_of_card_le (b i) (each i).2.ge⟩

end CoverEnergy
