import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/- Each two-row evaluation moves from the earlier singleton in
   the direction of the later singleton minus the all-ones vector.
   Its two-coordinate minors give a division-free obstruction. -/
namespace PairDensity

open Finset
abbrev C := Fin 3
abbrev Row (m : ℕ) := Fin 3 × Fin m
abbrev Reader (m : ℕ) := Finset (Row m) → C → ℚ
variable {m : ℕ}

def Side (F : Reader m) : Prop :=
  let I := Row m
  ∃ (o : I ≃ Fin (3*m)) (a : I → ℚ) (h : I → I → ℚ) (b : I → Fin 3 → ℚ) (u : Finset I → I → ℚ), (∀ S i, u S i = if i ∈ S then a i + ∑ j ∈ Finset.univ.filter (fun j => o j < o i), u S j * h j i else 0) ∧ (∀ S c, F S c = 1 + ∑ i, u S i * b i c)

def Fits (F : Reader m) (i j : Row m) (c : C) : Prop :=
  F {i,j} c = F {i} c * F {j} c

def Rule (F : Reader m) (i j : Row m) : Prop :=
  ∀ c d : C, F {i} c ≠ F {i} d → F {j} c ≠ 1 → F {j} d ≠ 1 →
    Fits F i j c → Fits F i j d → False

theorem ordered {F : Reader m} (hF : Side F) (i j : Row m) (hne : i ≠ j) :
    Rule F i j ∨ Rule F j i := by
  obtain ⟨o, a, h, b, u, hu, out⟩ := hF
  have off (S : Finset (Row m)) (k : Row m) (hk : k ∉ S) : u S k = 0 := by
    rw [hu, ite_eq_right hk]
  have single (k : Row m) (c : C) : F {k} c = 1 + u {k} k * b k c := by
    rw [out, sum_eq_single k]
    · intro l _ hl
      rw [off _ l (by simpa using hl), zero_mul]
    · simp
  have step (x y : Row m) (hxy : o x < o y) : Rule F x y := by
    have ne : x ≠ y := by intro e; subst y; exact (lt_irrefl _ hxy)
    have first (S : Finset (Row m)) (mem : x ∈ S)
        (start : ∀ k ∈ S, ¬ o k < o x) : u S x = a x := by
      rw [hu, ite_eq_left mem, sum_eq_zero, add_zero]
      intro k hk
      rw [off S k (fun e => start k e (mem_filter.mp hk).2), zero_mul]
    have left : u {x,y} x = u {x} x := by
      rw [first _ (by simp) (by
            intro k hk
            simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact lt_irrefl _
            · exact not_lt_of_ge hxy.le),
          first _ (by simp) (by simp)]
    have pair (c : C) : F {x,y} c = F {x} c + u {x,y} y * b y c := by
      have sub : ({x,y} : Finset (Row m)) ⊆ univ := subset_univ _
      rw [out, ← sum_subset sub (by
        intro k _ hnot
        rw [off _ _ hnot, zero_mul]), sum_insert (by simpa using ne),
        sum_singleton, single, left, add_assoc]
    intro c d hcd hc hd fc fd
    have minor :
        (F {x,y} c - F {x} c) * (F {y} d - 1) =
        (F {x,y} d - F {x} d) * (F {y} c - 1) := by
      rw [pair c, pair d, single y c, single y d]
      ring
    unfold Fits at fc fd
    rw [fc, fd] at minor
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hcd) (sub_ne_zero.mpr hc))
      (sub_ne_zero.mpr hd)
    linear_combination minor
  rcases lt_or_gt_of_ne (o.injective.ne hne) with h | h
  · exact Or.inl (step _ _ h)
  · exact Or.inr (step _ _ h)

/- The following two counting lemmas use a directed cost. A clique
   contributes k(k-1). Two disjoint groups contribute both orientations. -/
def cost (F : Reader m) (i j : Row m) : ℕ :=
  if i = j ∨ (∀ c, F {i,j} c = F {i} c * F {j} c) then 0 else 1

def total (F : Reader m) := ∑ i, ∑ j, cost F i j

theorem swapCost {F : Reader m} {i j : Row m} : cost F j i = cost F i j := by
  unfold cost
  simp only [pair_comm j i, eq_comm (a := j) (b := i), mul_comm (F {j} _)]

theorem rowCount {F : Reader m} {i : Row m} (S : Finset (Row m))
    (h : ∀ j ∈ S, cost F i j = 1) : S.card ≤ ∑ j, cost F i j := by
  calc S.card = ∑ _ ∈ S, (1 : ℕ) := by simp
       _ = ∑ j ∈ S, cost F i j := sum_congr rfl fun j hj => (h j hj).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)

theorem clique {F : Reader m} (hm : 10 ≤ m) (S : Finset (Row m))
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → cost F i j = 1)
    (big : m ≤ 5 * S.card) : m*m ≤ 50 * total F := by
  have two : 2 ≤ S.card := by omega
  have lower : S.card * (S.card-1) ≤ total F := by
    calc S.card * (S.card-1) = ∑ _ ∈ S, (S.card-1) := by simp
         _ ≤ ∑ i ∈ S, ∑ j, cost F i j := by
           refine sum_le_sum fun i hi => ?_
           rw [← card_erase_of_mem hi]
           exact rowCount _ fun j hj => h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
  have aux := Nat.mul_le_mul_left S.card (show S.card ≤ 2*(S.card-1) by omega)
  nlinarith only [Nat.mul_le_mul big big, aux, lower]

theorem rectangle {F : Reader m} (S T : Finset (Row m)) (sep : Disjoint S T)
    (h : ∀ i ∈ S, ∀ j ∈ T, cost F i j = 1)
    (s : m ≤ 10*S.card) (t : m ≤ 10*T.card) : m*m ≤ 50 * total F := by
  have lower : S.card*T.card + T.card*S.card ≤ total F := by
    calc S.card*T.card + T.card*S.card =
            (∑ _ ∈ S, T.card) + (∑ _ ∈ T, S.card) := by simp
         _ ≤ (∑ i ∈ S, ∑ j, cost F i j) + (∑ i ∈ T, ∑ j, cost F i j) :=
           Nat.add_le_add (sum_le_sum fun i hi => rowCount _ (h i hi))
             (sum_le_sum fun j hj => rowCount _ fun i hi => swapCost.trans (h i hi j hj))
         _ ≤ _ := by
           rw [← sum_union sep]
           exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
  nlinarith only [Nat.mul_le_mul s t, lower]

/- In the first reader all coordinates are visible. In the second,
   multiplication follows by cancellation at a coordinate where
   neither singleton of the first reader vanishes. -/
abbrev View (m : ℕ) := Row m → C → Prop
def Visible (F R : Reader m) (V : View m) : Prop :=
  ∀ i j, i ≠ j → (∀ c, Fits F i j c) → ∀ c, V i c → V j c → Fits R i j c

theorem excluded {F R : Reader m} {V : View m} {i j : Row m}
    (vis : Visible F R V) (ne : i ≠ j) (ord : Rule R i j)
    (c d : C) (hi : R {i} c ≠ R {i} d) (hc : R {j} c ≠ 1) (hd : R {j} d ≠ 1)
    (ic : V i c) (jc : V j c) (id : V i d) (jd : V j d) : cost F i j = 1 := by
  refine ite_eq_right ?_
  rintro (eq | ok)
  · exact ne eq
  · have fit := vis i j ne ok
    exact ord c d hi hc hd (fit c ic jc) (fit d id jd)

def rows (m : ℕ) (c : C) : Finset (Row m) :=
  univ.image (fun i : Fin m => (c,i))

@[simp] theorem inRows {i : Row m} {c : C} : i ∈ rows m c ↔ i.1 = c := by
  rcases i with ⟨d,k⟩
  simp [rows, eq_comm]

@[simp] theorem sizeRows (m : ℕ) (c : C) : (rows m c).card = m := by
  rw [rows, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

open scoped Classical

noncomputable def block (R : Reader m) (V : View m) (c d : C) :=
  (rows m c).filter fun i =>
    R {i} c ≠ 0 ∧ R {i} c ≠ 1 ∧ R {i} d = 0 ∧ V i c ∧ V i d

noncomputable def spikes (R : Reader m) (V : View m) (c : C) :=
  (rows m c).filter fun i =>
    R {i} c = 1 ∧ (∀ d, d ≠ c → R {i} d = 0) ∧ (∀ d, V i d)

theorem blockLarge {F R : Reader m} {V : View m} (hm : 10 ≤ m)
    (side : Side R) (vis : Visible F R V) (c d : C)
    (big : m ≤ 5 * (block R V c d).card) : m*m ≤ 50 * total F := by
  refine clique hm _ ?_ big
  have aux (i : Row m) (hi : i ∈ block R V c d) (j : Row m)
      (hj : j ∈ block R V c d) (ne : i ≠ j) (h : Rule R i j) : cost F i j = 1 := by
    obtain ⟨_, hi0, _, hid, vic, vid⟩ := mem_filter.mp hi
    obtain ⟨_, _, hj1, hjd, vjc, vjd⟩ := mem_filter.mp hj
    exact excluded vis ne h c d (by rwa [hid]) hj1
      (by rw [hjd]; exact zero_ne_one) vic vjc vid vjd
  intro i hi j hj ne
  rcases ordered side i j ne with xy | yx
  · exact aux i hi j hj ne xy
  · exact swapCost.trans (aux j hj i hi ne.symm yx)

theorem spikesLarge {F R : Reader m} {V : View m} (side : Side R)
    (vis : Visible F R V) {c d : C} (diff : c ≠ d)
    (big : m ≤ 10 * (spikes R V c).card) (big' : m ≤ 10 * (spikes R V d).card) :
    m*m ≤ 50 * total F := by
  have col {a : C} {i : Row m} (hi : i ∈ spikes R V a) : i.1 = a :=
    inRows.mp (mem_filter.mp hi).1
  have aux {a b : C} (hab : a ≠ b) {i j : Row m}
      (hi : i ∈ spikes R V a) (hj : j ∈ spikes R V b)
      (ne : i ≠ j) (h : Rule R i j) : cost F i j = 1 := by
    obtain ⟨t, ta, tb⟩ := (show ∀ x y : Fin 3, ∃ t, t ≠ x ∧ t ≠ y by decide) a b
    obtain ⟨_, hia, aiz, vi⟩ := mem_filter.mp hi
    obtain ⟨_, _, bjz, vj⟩ := mem_filter.mp hj
    exact excluded vis ne h a t (by rw [hia, aiz t ta]; exact one_ne_zero)
      (by rw [bjz a hab]; exact zero_ne_one) (by rw [bjz t tb]; exact zero_ne_one)
      (vi _) (vj _) (vi _) (vj _)
  have sep : Disjoint (spikes R V c) (spikes R V d) := by
    exact disjoint_left.mpr fun _ hi hj => diff ((col hi).symm.trans (col hj))
  refine rectangle _ _ sep ?_ big big'
  intro i hi j hj
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp sep hi hj
  rcases ordered side i j ne with xy | yx
  · exact aux diff hi hj ne xy
  · exact swapCost.trans (aux diff.symm hj hi ne.symm yx)

theorem inBlock {R : Reader m} {V : View m} {i : Row m} {c d : C} :
    i ∈ block R V c d ↔ i ∈ rows m c ∧
      R {i} c ≠ 0 ∧ R {i} c ≠ 1 ∧ R {i} d = 0 ∧ V i c ∧ V i d := mem_filter
theorem inSpikes {R : Reader m} {V : View m} {i : Row m} {c : C} :
    i ∈ spikes R V c ↔ i ∈ rows m c ∧
      R {i} c = 1 ∧ (∀ d, d ≠ c → R {i} d = 0) ∧ (∀ d, V i d) := mem_filter

abbrev everywhere (m : ℕ) : View m := fun _ _ => True
abbrev seen (F : Reader m) : View m := fun i c => F {i} c ≠ 0

def Singles (F G : Reader m) : Prop :=
  ∀ i : Row m, ∀ c, F {i} c * G {i} c = if i.1 = c then (1/2 : ℚ) else 0

/- A row is charged to a block according to an off-diagonal zero.
   On the second side we use that zero only if it is visible.
   The remaining rows are unit vectors on one of the two sides. -/
theorem cover {F G : Reader m} (h : Singles F G)
    (c a b : C) (ha : a ≠ c) (ab : ∀ t, t ≠ c → t = a ∨ t = b) :
    rows m c ⊆ ((block F (everywhere m) c a ∪ block F (everywhere m) c b) ∪
      (block G (seen F) c a ∪ block G (seen F) c b)) ∪
      (spikes F (everywhere m) c ∪ spikes G (seen F) c) := by
  intro i hi
  have ci : i.1 = c := inRows.mp hi
  have diag := h i c
  rw [ite_eq_left ci] at diag
  have f : F {i} c ≠ 0 := by intro hf; rw [hf, zero_mul] at diag; norm_num at diag
  have g : G {i} c ≠ 0 := by intro hg; rw [hg, mul_zero] at diag; norm_num at diag
  have other (t : C) (ht : t ≠ c) (ft : F {i} t ≠ 0) : G {i} t = 0 := by
    have e := h i t
    rw [ci, ite_eq_right ht.symm] at e
    exact (mul_eq_zero.mp e).resolve_left ft
  simp only [mem_union]
  by_cases left : ∃ t, t ≠ c ∧ F {i} t = 0 ∧ F {i} c ≠ 1
  · obtain ⟨t, ht, ft, fc⟩ := left
    have mem : i ∈ block F (everywhere m) c t :=
      inBlock.mpr ⟨hi, f, fc, ft, trivial, trivial⟩
    exact Or.inl (Or.inl (by rcases ab t ht with rfl | rfl; exact Or.inl mem; exact Or.inr mem))
  by_cases right : ∃ t, t ≠ c ∧ F {i} t ≠ 0 ∧ G {i} c ≠ 1
  · obtain ⟨t, ht, ft, gc⟩ := right
    have mem : i ∈ block G (seen F) c t :=
      inBlock.mpr ⟨hi, g, gc, other t ht ft, f, ft⟩
    exact Or.inl (Or.inr (by rcases ab t ht with rfl | rfl; exact Or.inl mem; exact Or.inr mem))
  apply Or.inr
  by_cases fc : F {i} c = 1
  · have gc : G {i} c ≠ 1 := by intro hg; rw [fc, hg] at diag; norm_num at diag
    refine Or.inl (inSpikes.mpr ⟨hi, fc, ?_, fun _ => trivial⟩)
    intro t ht
    by_contra ft
    exact right ⟨t, ht, ft, gc⟩
  · have live (t : C) : F {i} t ≠ 0 := by
      by_cases ht : t = c
      · exact ht.symm ▸ f
      exact fun ft => left ⟨t, ht, ft, fc⟩
    have gc : G {i} c = 1 := by
      by_contra hg
      exact right ⟨a, ha, live a, hg⟩
    exact Or.inr (inSpikes.mpr ⟨hi, gc, fun t ht => other t ht (live t), live⟩)

theorem coverCount {F G : Reader m} (h : Singles F G)
    (fl : ∀ c d, 5 * (block F (everywhere m) c d).card < m)
    (gl : ∀ c d, 5 * (block G (seen F) c d).card < m)
    (c : C) :
    m ≤ 10 * (spikes F (everywhere m) c).card ∨
    m ≤ 10 * (spikes G (seen F) c).card := by
  obtain ⟨a,b,ha,ab⟩ := (show ∀ x : Fin 3, ∃ a b, a ≠ x ∧
    ∀ t, t ≠ x → t = a ∨ t = b by decide) c
  have bound (X Y Z W U V : Finset (Row m))
      (hs : rows m c ⊆ ((X ∪ Y) ∪ (Z ∪ W)) ∪ (U ∪ V)) :
      m ≤ ((X.card + Y.card) + (Z.card + W.card)) + (U.card + V.card) := by
    have hs' := card_le_card hs
    rw [sizeRows] at hs'
    exact hs'.trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))) (card_union_le _ _)))
  have count := bound _ _ _ _ _ _ (cover h c a b ha ab)
  have f1 := fl c a
  have f2 := fl c b
  have g1 := gl c a
  have g2 := gl c b
  omega

theorem collide (X Y : C → Prop) (h : ∀ c, X c ∨ Y c)
    (hx : ∀ a b, a ≠ b → X a → X b → False)
    (hy : ∀ a b, a ≠ b → Y a → Y b → False) : False := by
  rcases h 0 with x | y
  · exact hy 1 2 (by decide)
      ((h 1).resolve_left (hx 0 1 (by decide) x))
      ((h 2).resolve_left (hx 0 2 (by decide) x))
  · exact hx 1 2 (by decide)
      ((h 1).resolve_right (hy 0 1 (by decide) y))
      ((h 2).resolve_right (hy 0 2 (by decide) y))

theorem density {F G : Reader m} (hm : 10 ≤ m) (sf : Side F) (sg : Side G)
    (single : Singles F G)
    (pairs : ∀ i j : Row m, i ≠ j → ∀ c, F {i,j} c * G {i,j} c =
      (F {i} c * G {i} c) * (F {j} c * G {j} c)) :
    m*m ≤ 50 * total F := by
  have vf : Visible F F (everywhere m) := fun _ _ _ ok c _ _ => ok c
  have vg : Visible F G (seen F) := by
    intro i j ne ok c hi hj
    have e := pairs i j ne c
    rw [show F {i,j} c = _ from ok c] at e
    unfold Fits
    apply mul_left_cancel₀ (mul_ne_zero hi hj)
    exact e.trans (by ring)
  by_contra few
  have fl (c d : C) : 5 * (block F (everywhere m) c d).card < m :=
    lt_of_not_ge (fun big => few (blockLarge hm sf vf c d big))
  have gl (c d : C) : 5 * (block G (seen F) c d).card < m :=
    lt_of_not_ge (fun big => few (blockLarge hm sg vg c d big))
  exact collide (fun c => m ≤ 10 * (spikes F (everywhere m) c).card)
    (fun c => m ≤ 10 * (spikes G (seen F) c).card) (coverCount single fl gl)
    (fun _ _ h x y => few (spikesLarge sf vf h x y))
    (fun _ _ h x y => few (spikesLarge sg vg h x y))

end PairDensity

theorem OG.Sdae2b738e67b758f56d67034d117f2a7 : ∀ m : ℕ, 10 ≤ m → let I := Fin 3 × Fin m; let side := fun (F : Finset I → Fin 3 → ℚ) => ∃ (o : I ≃ Fin (3*m)) (a : I → ℚ) (h : I → I → ℚ) (b : I → Fin 3 → ℚ) (u : Finset I → I → ℚ), (∀ S i, u S i = if i ∈ S then a i + ∑ j ∈ Finset.univ.filter (fun j => o j < o i), u S j * h j i else 0) ∧ (∀ S c, F S c = 1 + ∑ i, u S i * b i c); ∀ F G : Finset I → Fin 3 → ℚ, side F → side G → (∀ i : I, ∀ c, F {i} c * G {i} c = if i.1 = c then (1/2 : ℚ) else 0) → (∀ i j : I, i ≠ j → ∀ c, F {i,j} c * G {i,j} c = (F {i} c * G {i} c) * (F {j} c * G {j} c)) → m*m ≤ 50 * (∑ i : I, ∑ j : I, if i = j ∨ (∀ c, F {i,j} c = F {i} c * F {j} c) then (0 : ℕ) else 1) := by
  intro m hm
  dsimp only
  intro F G sf sg single pairs
  exact PairDensity.density (F := F) (G := G) hm sf sg single pairs
