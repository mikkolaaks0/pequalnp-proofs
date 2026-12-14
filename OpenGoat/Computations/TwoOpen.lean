import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
For a fixed column h covered by two rectangles, let b be the only
other column in the first. Its five blocked points must be in the
second rectangle except possibly where b meets h. This forces the
second set of columns into a parallel class and at most one pencil.
-/

namespace TwoOpen
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

abbrev P := Fin 25
abbrev J := Fin 30
abbrev Row := Finset P
abbrev Col := Finset J

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (i : P) (j : J) : Prop := (table.getD i.val 0).testBit j.val = false

instance (i : P) (j : J) : Decidable (free i j) := by
  unfold free
  infer_instance

def line (j : J) : Row := univ.filter (fun p => ¬free p j)
def blocked (T : Col) := T.biUnion line
def dir (j : J) := j.val / 5
def others (b : J) : Col := (univ.filter fun j => dir j = dir b).erase b
def through (x : P) (b : J) : Col := (univ.filter fun j => x ∈ line j).erase b
def screen (h b : J) : Row := univ.filter (fun p => free p h ∧ free p b)
def common (T : Col) : Row := univ.filter (fun p => ∀ j ∈ T, free p j)

theorem line_size : ∀ j, (line j).card = 5 := by decide +kernel
theorem clear_size : ∀ j : J, (univ.filter fun p => free p j).card = 20 := by
  decide +kernel
theorem line_pair : ∀ j k, j ≠ k → (line j ∩ line k).card ≤ 1 := by decide +kernel
theorem parallel : ∀ j k, j ≠ k → dir j = dir k → (line j ∩ line k).card = 0 := by
  decide +kernel
theorem cross : ∀ j k, dir j ≠ dir k → (line j ∩ line k).card = 1 := by
  decide +kernel
theorem others_size : ∀ b, (others b).card = 4 := by decide +kernel
theorem pencil_size : ∀ x : P, (univ.filter fun j => x ∈ line j).card = 6 := by
  decide +kernel

theorem mem_line {p : P} {j : J} : p ∈ line j ↔ ¬free p j := by simp [line]
theorem mem_common {p : P} {T : Col} : p ∈ common T ↔ ∀ j ∈ T, free p j := by
  simp [common]
theorem mem_blocked {p : P} {T : Col} : p ∈ blocked T ↔ ∃ j ∈ T, p ∈ line j :=
  mem_biUnion

theorem line_unique {i j : J} (hne : i ≠ j) {p q : P}
    (hpi : p ∈ line i) (hpj : p ∈ line j)
    (hqi : q ∈ line i) (hqj : q ∈ line j) : p = q :=
  card_le_one.mp (line_pair i j hne) p (mem_inter.mpr ⟨hpi,hpj⟩) q (mem_inter.mpr ⟨hqi,hqj⟩)

theorem line_disjoint {i j : J} (hne : i ≠ j) (hd : dir i = dir j) :
    Disjoint (line i) (line j) :=
  disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (parallel i j hne hd))

theorem common_count (T : Col) : (common T).card + (blocked T).card = 25 := by
  have he : common T = univ \ blocked T := by
    ext p
    simp [mem_common,mem_blocked,mem_line]
  have hl := card_le_univ (blocked T)
  have hc : Fintype.card P = 25 := by decide
  rw [he,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem parallel_count (b : J) (A : Col) (ha : ∀ j ∈ A, dir j = dir b) :
    (blocked A).card = A.card * 5 := by
  have hd : (↑A : Set J).PairwiseDisjoint line := by
    intro i hi j hj hne
    exact line_disjoint hne ((ha i hi).trans (ha j hj).symm)
  rw [blocked,card_biUnion hd]
  simp [line_size]

theorem pencil_count (x : P) (K : Col) (hk : K.Nonempty)
    (hx : ∀ j ∈ K, x ∈ line j) :
    (blocked K).card = K.card * 4 + 1 := by
  let L := fun j => (line j).erase x
  have hd : (↑K : Set J).PairwiseDisjoint L := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_erase.mp hp).1
      (line_unique hne (mem_erase.mp hp).2 (mem_erase.mp hq).2 (hx i hi) (hx j hj))
  have he : K.biUnion L = (blocked K).erase x := by
    ext p
    rw [mem_biUnion,mem_erase,mem_blocked]
    constructor
    · rintro ⟨j,hj,hp⟩
      exact ⟨(mem_erase.mp hp).1,j,hj,(mem_erase.mp hp).2⟩
    · rintro ⟨hn,j,hj,hp⟩
      exact ⟨j,hj,mem_erase.mpr ⟨hn,hp⟩⟩
  have hs : (K.biUnion L).card = K.card * 4 := by
    rw [card_biUnion hd]
    calc
      _ = ∑ _j ∈ K, (4 : ℕ) := by
        apply sum_congr rfl
        intro j hj
        unfold L
        rw [card_erase_of_mem (hx j hj),line_size]
      _ = _ := by simp
  obtain ⟨j,hj⟩ := hk
  have hm : x ∈ blocked K := mem_blocked.mpr ⟨j,hj,hx j hj⟩
  have hp := card_pos.mpr (show (blocked K).Nonempty from ⟨x,hm⟩)
  rw [he,card_erase_of_mem hm] at hs
  omega


theorem parallel_cut (b i : J) (A : Col)
    (ha : ∀ j ∈ A, dir j = dir b) (hi : dir i ≠ dir b) :
    (blocked A ∩ line i).card = A.card := by
  let L := fun j => line j ∩ line i
  have hd : (↑A : Set J).PairwiseDisjoint L := by
    intro j hj k hk hne
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp (line_disjoint hne ((ha j hj).trans (ha k hk).symm))
      (mem_inter.mp hp).1 (mem_inter.mp hq).1
  have he : blocked A ∩ line i = A.biUnion L := by
    ext p
    rw [mem_inter,mem_blocked,mem_biUnion]
    constructor
    · rintro ⟨⟨j,hj,hp⟩,h⟩
      exact ⟨j,hj,mem_inter.mpr ⟨hp,h⟩⟩
    · rintro ⟨j,hj,hp⟩
      exact ⟨⟨j,hj,(mem_inter.mp hp).1⟩,(mem_inter.mp hp).2⟩
  rw [he,card_biUnion hd]
  calc
    _ = ∑ _j ∈ A, (1 : ℕ) := by
      apply sum_congr rfl
      intro j hj
      exact cross j i (fun h => hi (h.symm.trans (ha j hj)))
    _ = _ := by simp

theorem overlap (b : J) (x : P) (A K : Col) (ha : ∀ j ∈ A, dir j = dir b)
    (hk : ∀ i ∈ K, dir i ≠ dir b) (hx : ∀ i ∈ K, x ∈ line i)
    (hn : x ∉ blocked A) :
    (blocked A ∩ blocked K).card = K.card * A.card := by
  let L := fun i => blocked A ∩ line i
  have hd : (↑K : Set J).PairwiseDisjoint L := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro p hp hq
    have he := line_unique hne (mem_inter.mp hp).2 (mem_inter.mp hq).2 (hx i hi) (hx j hj)
    exact hn (he ▸ (mem_inter.mp hp).1)
  have he : blocked A ∩ blocked K = K.biUnion L := by
    ext p
    rw [mem_inter,mem_biUnion]
    constructor
    · rintro ⟨ha',hk'⟩
      obtain ⟨j,hj,hp⟩ := mem_blocked.mp hk'
      exact ⟨j,hj,mem_inter.mpr ⟨ha',hp⟩⟩
    · rintro ⟨j,hj,hp⟩
      exact ⟨(mem_inter.mp hp).1,mem_blocked.mpr ⟨j,hj,(mem_inter.mp hp).2⟩⟩
  rw [he,card_biUnion hd]
  calc
    _ = ∑ _i ∈ K, A.card := by
      apply sum_congr rfl
      intro i hi
      exact parallel_cut b i A ha (hk i hi)
    _ = _ := by simp

theorem grid_count (b : J) (x : P) (A K : Col) (ha : ∀ j ∈ A, dir j = dir b)
    (hk : ∀ i ∈ K, dir i ≠ dir b) (hx : ∀ i ∈ K, x ∈ line i)
    (hn : x ∉ blocked A) (hnk : K.Nonempty)
    (ha4 : A.card ≤ 4) (hk5 : K.card ≤ 5) :
    (common (A ∪ K)).card = 4 + (4-A.card)*(5-K.card) := by
  have he : blocked (A ∪ K) = blocked A ∪ blocked K := by
    ext p
    simp only [mem_blocked,mem_union]
    constructor
    · rintro ⟨j,hj,hp⟩
      exact hj.imp (fun h => ⟨j,h,hp⟩) (fun h => ⟨j,h,hp⟩)
    · rintro (⟨j,hj,hp⟩ | ⟨j,hj,hp⟩)
      · exact ⟨j,Or.inl hj,hp⟩
      · exact ⟨j,Or.inr hj,hp⟩
  have hc := common_count (A ∪ K)
  rw [he] at hc
  have hc' := card_union_add_card_inter (blocked A) (blocked K)
  rw [parallel_count b A ha,pencil_count x K hnk hx,overlap b x A K ha hk hx hn] at hc'
  have hu : (4-A.card)*(5-K.card) + 5*A.card + 4*K.card = 20 + K.card*A.card := by
    have he' : (4-A.card + A.card)*(5-K.card + K.card) = 20 := by
      rw [Nat.sub_add_cancel ha4,Nat.sub_add_cancel hk5]
    have hr : (4-A.card)*(5-K.card) + (4-A.card + A.card)*K.card +
        (5-K.card + K.card)*A.card =
        (4-A.card + A.card)*(5-K.card + K.card) + K.card*A.card := by ring
    rw [he',Nat.sub_add_cancel ha4,Nat.sub_add_cancel hk5] at hr
    omega
  omega


def parallelPart (b : J) (T : Col) := T.filter (fun j => dir j = dir b)
def rays (b : J) (T : Col) := T.filter (fun j => dir j ≠ dir b)

theorem parts (b : J) (T : Col) : T = parallelPart b T ∪ rays b T := by
  ext j
  by_cases h : dir j = dir b <;> simp [parallelPart,rays,h]

theorem part_count (b : J) (T : Col) :
    (rays b T).card = T.card-(parallelPart b T).card := by
  have hd : Disjoint (parallelPart b T) (rays b T) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hc := card_union_of_disjoint hd
  rw [← parts] at hc
  omega

theorem parallel_subset {b : J} {T : Col} (hb : b ∉ T) :
    parallelPart b T ⊆ others b := by
  intro j hj
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  exact mem_erase.mpr ⟨fun h => hb (h ▸ hj),mem_filter.mpr ⟨mem_univ _,hd⟩⟩

theorem others_free {b : J} {j : J} (hj : j ∈ others b) {p : P}
    (hp : p ∈ line b) : free p j := by
  obtain ⟨he,hj⟩ := mem_erase.mp hj
  by_contra hn
  exact disjoint_left.mp (line_disjoint he (mem_filter.mp hj).2)
    (mem_line.mpr hn) hp

theorem through_free {b j : J} {x p : P} (hx : x ∈ line b)
    (hj : j ∈ through x b) (hp : p ∈ (line b).erase x) : free p j := by
  obtain ⟨he,hj⟩ := mem_erase.mp hj
  obtain ⟨hn,hp⟩ := mem_erase.mp hp
  by_contra hu
  exact hn (line_unique he (mem_line.mpr hu) hp (mem_filter.mp hj).2 hx)

theorem ray_mem {h b : J} {T : Col} (hx : h ≠ b) {x : P} (xp : x ∈ line h)
    (xb : x ∈ line b) (hc : line b \ line h ⊆ common T) :
    rays b T ⊆ through x b := by
  intro j hj
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  have hn : j ≠ b := fun he => hd (congrArg dir he)
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [cross j b hd]; decide : 0 < (line j ∩ line b).card)
  obtain ⟨hj',hb⟩ := mem_inter.mp hp
  have hh : p ∈ line h := by
    by_contra hu
    exact (mem_line.mp hj') ((mem_common.mp (hc (mem_sdiff.mpr ⟨hb,hu⟩))) j hj)
  have he := line_unique hx hh hb xp xb
  exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,he ▸ hj'⟩⟩

theorem through_diff {b j : J} {x : P} (hx : x ∈ line b)
    (hj : j ∈ through x b) : dir j ≠ dir b := by
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  intro he
  exact disjoint_left.mp (line_disjoint hne he) (mem_filter.mp hj).2 hx

theorem screen_count (h b : J) :
    (screen h b).card = 15 + (line h ∩ line b).card := by
  have he : screen h b = univ \ (line h ∪ line b) := by
    ext p
    simp [screen,mem_line]
  have hc := card_union_add_card_inter (line h) (line b)
  rw [line_size,line_size] at hc
  have hh : Fintype.card P = 25 := by decide
  rw [he,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem cover_forces {h b : J} {T : Col}
    (hc : ∀ i, free i h → i ∈ screen h b ∨ i ∈ common T) :
    line b \ line h ⊆ common T := by
  intro p hp
  obtain ⟨hb,hh⟩ := mem_sdiff.mp hp
  have hf : free p h := by
    by_contra hn
    exact hh (mem_line.mpr hn)
  exact (hc p hf).resolve_left (fun hm => mem_line.mp hb (mem_filter.mp hm).2.2)

theorem missing {h b : J} {T : Col} (hx : h ≠ b) (hc : line b \ line h ⊆ common T) :
    b ∉ T := by
  intro hb
  have hs : line h ∩ line b = line b := by
    apply Subset.antisymm (fun _ hp => (mem_inter.mp hp).2)
    intro p hp
    refine mem_inter.mpr ⟨?_,hp⟩
    by_contra hn
    exact mem_line.mp hp (mem_common.mp (hc (mem_sdiff.mpr ⟨hp,hn⟩)) b hb)
  have hm := line_pair h b hx
  rw [hs,line_size] at hm
  omega


/-- If the openings are parallel, every point of the other line must
    survive the second rectangle. All its columns are then parallel. -/
theorem parallel_shape {h b : J} {T : Col} (hne : h ≠ b)
    (hc : line b \ line h ⊆ common T) (hd : dir h = dir b) :
    (screen h b).card = 15 ∧ (parallelPart b T).card = T.card ∧
    T.card ≤ 4 ∧ (common T).card = 25-5*T.card := by
  have hb := missing hne hc
  have hf : ∀ j ∈ T, dir j = dir b := by
    intro j hj
    by_contra hu
    obtain ⟨p,hp⟩ := card_pos.mp
      (by rw [cross j b hu]; decide : 0 < (line j ∩ line b).card)
    obtain ⟨hpj,hpb⟩ := mem_inter.mp hp
    have hph : p ∉ line h := fun h => disjoint_left.mp (line_disjoint hne hd) h hpb
    exact mem_line.mp hpj (mem_common.mp (hc (mem_sdiff.mpr ⟨hpb,hph⟩)) j hj)
  have he : parallelPart b T = T := by
    ext j
    rw [parallelPart,mem_filter]
    exact ⟨And.left,fun hj => ⟨hj,hf j hj⟩⟩
  have hh := card_le_card (parallel_subset hb)
  rw [he,others_size] at hh
  have hs := common_count T
  rw [parallel_count b T hf] at hs
  rw [screen_count,parallel h b hne hd,he]
  omega

theorem extreme {h b : J} {T : Col} {x : P} (hne : h ≠ b)
    (xh : x ∈ line h) (xb : x ∈ line b) (hc : line b \ line h ⊆ common T)
    (hclosed : ∀ j, (∀ p ∈ common T, free p j) → j ∈ T)
    (hs : (common T).card = 4) :
    (parallelPart b T).card = 4 ∧ (rays b T).card = 5 := by
  have he : (line b).erase x = common T := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨hn,hb⟩ := mem_erase.mp hp
      exact hc (mem_sdiff.mpr ⟨hb,fun hh => hn (line_unique hne hh hb xh xb)⟩)
    · rw [card_erase_of_mem xb,line_size,hs]
  have ha : parallelPart b T = others b := by
    apply Subset.antisymm (parallel_subset (missing hne hc))
    intro j hj
    refine mem_filter.mpr ⟨hclosed _ ?_,(mem_filter.mp (mem_erase.mp hj).2).2⟩
    intro p hp
    rw [← he] at hp
    exact others_free hj (mem_erase.mp hp).2
  have hk : rays b T = through x b := by
    apply Subset.antisymm (ray_mem hne xh xb hc)
    intro j hj
    refine mem_filter.mpr ⟨hclosed _ ?_,through_diff xb hj⟩
    intro p hp
    rw [← he] at hp
    exact through_free xb hj hp
  rw [ha,hk,others_size,through,card_erase_of_mem (show b ∈ univ.filter (fun j => x ∈ line j) from mem_filter.mpr ⟨mem_univ _,xb⟩),pencil_size]
  decide

theorem crossing_shape {h b : J} {T : Col} (hne : h ≠ b) (ht : h ∈ T)
    (hc : line b \ line h ⊆ common T) (hd : dir h ≠ dir b)
    (hclosed : ∀ j, (∀ p ∈ common T, free p j) → j ∈ T) :
    let a := (parallelPart b T).card
    let k := T.card-a
    (screen h b).card = 16 ∧ 1 ≤ k ∧ a ≤ 4 ∧ k ≤ 5 ∧
    (common T).card = 4+(4-a)*(5-k) ∧ ((a < 4 ∧ k < 5) ∨ (a = 4 ∧ k = 5)) := by
  dsimp only
  rw [← part_count]
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [cross h b hd]; decide : 0 < (line h ∩ line b).card)
  obtain ⟨xh,xb⟩ := mem_inter.mp hx
  have hb := missing hne hc
  have hk := ray_mem hne xh xb hc
  have ha := parallel_subset hb
  have hm : (rays b T).Nonempty := ⟨h,mem_filter.mpr ⟨ht,hd⟩⟩
  have ha4 := card_le_card ha
  have hk5 := card_le_card hk
  rw [others_size] at ha4
  rw [through,card_erase_of_mem (show b ∈ univ.filter (fun j => x ∈ line j) from mem_filter.mpr ⟨mem_univ _,xb⟩),pencil_size] at hk5
  change (rays b T).card ≤ 5 at hk5
  have hn : x ∉ blocked (parallelPart b T) := by
    intro hx
    obtain ⟨j,hj,hxj⟩ := mem_blocked.mp hx
    exact mem_line.mp hxj (others_free (ha hj) xb)
  have hs := grid_count b x (parallelPart b T) (rays b T)
    (fun _ hj => (mem_filter.mp hj).2) (fun _ hj => (mem_filter.mp hj).2)
    (fun _ hj => (mem_filter.mp (mem_erase.mp (hk hj)).2).2) hn hm ha4 hk5
  rw [← parts] at hs
  refine ⟨by rw [screen_count,cross h b hd],card_pos.mpr hm,ha4,hk5,hs,?_⟩
  by_cases h : (parallelPart b T).card < 4 ∧ (rays b T).card < 5
  · exact Or.inl h
  · right
    apply extreme hne xh xb hc hclosed
    rw [hs]
    have hh : (parallelPart b T).card = 4 ∨ (rays b T).card = 5 := by omega
    rcases hh with hh | hh <;> simp [hh]


def residual (h b : J) (T : Col) (j : J) : Row :=
  univ.filter (fun p => free p j ∧ (j = h ∨ j = b → p ∉ screen h b) ∧
    (j ∈ T → p ∉ common T))

def debt (h b : J) (T : Col) := ∑ j : J, (residual h b T j).card

theorem removed (j : J) (U : Row) (hu : ∀ p ∈ U, free p j) :
    ((univ.filter fun p => free p j) \ U).card + U.card = 20 := by
  have hs : U ⊆ (univ.filter fun p => free p j) :=
    fun p hp => mem_filter.mpr ⟨mem_univ _,hu p hp⟩
  have hc := card_le_card hs
  rw [clear_size] at hc
  rw [card_sdiff_of_subset hs,clear_size,Nat.sub_add_cancel hc]

theorem one_column (j : J) (n : ℕ) : (∑ k : J, if k = j then n else 0) = n := by
  have he : (univ.filter fun k : J => k = j) = {j} := by ext; simp
  rw [← sum_filter,he,sum_singleton]

theorem all_columns : (∑ _j : J, (20 : ℕ)) = 600 := by decide +kernel

theorem accounting {h b : J} {T : Col} (hne : h ≠ b) (ht : h ∈ T)
    (hb : b ∉ T) (hc : ∀ p, free p h → p ∈ screen h b ∨ p ∈ common T) :
    debt h b T + (screen h b).card + (T.card-1)*(common T).card = 580 := by
  have each (j : J) :
      (residual h b T j).card + (if j = h then 20 else 0) +
      (if j = b then (screen h b).card else 0) +
      (if j ∈ T.erase h then (common T).card else 0) = 20 := by
    by_cases hj : j = h
    · subst j
      have he : residual h b T h = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨_,hf,hr,hs⟩ := mem_filter.mp hp
        exact (hc p hf).elim (hr (.inl rfl)) (hs ht)
      simp [he,hne]
    by_cases hbj : j = b
    · subst j
      have he : residual h b T b = (univ.filter fun p => free p b) \ screen h b := by
        ext p
        simp [residual,hb]
      have hu := removed b (screen h b) (fun _ hp => (mem_filter.mp hp).2.2)
      simpa [he,hj,hb] using hu
    by_cases hmem : j ∈ T
    · have he : residual h b T j = (univ.filter fun p => free p j) \ common T := by
        ext p
        simp [residual,hj,hbj,hmem]
      have hu := removed j (common T) (fun _ hp => mem_common.mp hp j hmem)
      simpa [he,hj,hbj,hmem] using hu
    · have he : residual h b T j = (univ.filter fun p => free p j) := by
        ext p
        simp [residual,hj,hbj,hmem]
      simp [he,hj,hbj,hmem,clear_size]
  have hall := sum_congr (rfl : (univ : Col) = univ) (fun j _ => each j)
  have he : (∑ j : J, if j ∈ T.erase h then (common T).card else 0) =
      (T.card-1)*(common T).card := by
    rw [← sum_filter]
    have hu : (univ.filter fun j => j ∈ T.erase h) = T.erase h := by ext; simp
    rw [hu]
    simp [card_erase_of_mem ht]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,he] at hall
  rw [one_column,one_column,all_columns] at hall
  unfold debt
  omega


theorem small_table : ∀ t : Fin 5, (t.val-1)*(25-5*t.val) < 33 := by decide +kernel

theorem grid_table : ∀ i : Fin 5, ∀ j : Fin 6,
    let a := i.val
    let k := j.val
    let s := 4+(4-a)*(5-k)
    1 ≤ k → ((a < 4 ∧ k < 5) ∨ (a = 4 ∧ k = 5)) →
    (a+k-1)*s ≤ 32 ∧ ((a+k-1)*s = 32 ↔ a+k = 5 ∧ s = 8 ∨ a+k = 9 ∧ s = 4) := by
  decide +kernel

theorem numeric_cross (a k t s d : ℕ) (ht : a+k = t)
    (hk : 1 ≤ k) (ha4 : a ≤ 4) (hk5 : k ≤ 5)
    (hs : s = 4+(4-a)*(5-k)) (hm : (a < 4 ∧ k < 5) ∨ (a = 4 ∧ k = 5))
    (hd : d + 16 + (t-1)*s = 580) :
    532 ≤ d ∧ (d = 532 ↔ t = 5 ∧ s = 8 ∨ t = 9 ∧ s = 4) := by
  have hh := grid_table ⟨a,Nat.lt_succ_of_le ha4⟩ ⟨k,Nat.lt_succ_of_le hk5⟩ hk hm
  dsimp only at hh
  rw [← hs,ht] at hh
  omega

theorem answer (h b : J) (T : Col) (hne : h ≠ b) (ht : h ∈ T)
    (hclosed : ∀ j, (∀ p ∈ common T, free p j) → j ∈ T)
    (hc : ∀ p, free p h → p ∈ screen h b ∨ p ∈ common T) :
    let a := (parallelPart b T).card
    let k := T.card-a
    let R := screen h b
    let S := common T
    let D := debt h b T
    b ∉ T ∧ D + R.card + (T.card-1)*S.card = 580 ∧
    (532 ≤ D ∧ (D = 532 ↔ T.card = 5 ∧ S.card = 8 ∨ T.card = 9 ∧ S.card = 4)) ∧
    if dir h = dir b then
      R.card = 15 ∧ a = T.card ∧ T.card ≤ 4 ∧ S.card = 25-5*T.card
    else R.card = 16 ∧ 1 ≤ k ∧ a ≤ 4 ∧ k ≤ 5 ∧ S.card = 4+(4-a)*(5-k) ∧
      ((a < 4 ∧ k < 5) ∨ (a = 4 ∧ k = 5)) := by
  have hf := cover_forces hc
  have hb := missing hne hf
  have hd := accounting hne ht hb hc
  dsimp only
  refine ⟨hb,hd,?_⟩
  by_cases he : dir h = dir b
  · have hs := parallel_shape hne hf he
    rw [ite_eq_left he]
    refine ⟨?_,hs⟩
    have hh := small_table ⟨T.card,Nat.lt_succ_of_le hs.2.2.1⟩
    dsimp only at hh
    rw [hs.1,hs.2.2.2] at hd
    omega
  · have hs := crossing_shape hne ht hf he hclosed
    rw [ite_eq_right he]
    refine ⟨?_,hs⟩
    dsimp only at hs
    obtain ⟨hr,hk,ha4,hk5,hy,hm⟩ := hs
    rw [hr] at hd
    have ha : (parallelPart b T).card ≤ T.card :=
      card_le_card (show parallelPart b T ⊆ T from fun _ hj => (mem_filter.mp hj).1)
    exact numeric_cross _ _ _ _ _ (Nat.add_sub_of_le ha) hk ha4 hk5 hy hm hd

theorem solution :
  let I := Fin 25
  let J := Fin 30
  let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
  let Z := fun (i : I) (j : J) => (M.getD i.val 0).testBit j.val = false
  ∀ (h b : J) (T : Finset J), h ≠ b → h ∈ T → 2 ≤ T.card →
  let R := univ.filter fun i => Z i h ∧ Z i b
  let S := univ.filter fun i => ∀ j ∈ T, Z i j
  (∀ j, (∀ i ∈ S, Z i j) → j ∈ T) → (∀ i, Z i h → i ∈ R ∨ i ∈ S) →
  let a := (T.filter fun j => j.val/5 = b.val/5).card
  let k := T.card-a
  let D := ∑ j : J, (univ.filter fun i => Z i j ∧ (j = h ∨ j = b → i ∉ R) ∧ (j ∈ T → i ∉ S)).card
  b ∉ T ∧ D + R.card + (T.card-1)*S.card = 580 ∧
  (532 ≤ D ∧ (D = 532 ↔ T.card = 5 ∧ S.card = 8 ∨ T.card = 9 ∧ S.card = 4)) ∧
  if h.val/5 = b.val/5 then
    R.card = 15 ∧ a = T.card ∧ T.card ≤ 4 ∧ S.card = 25-5*T.card
  else R.card = 16 ∧ 1 ≤ k ∧ a ≤ 4 ∧ k ≤ 5 ∧ S.card = 4+(4-a)*(5-k) ∧
    ((a < 4 ∧ k < 5) ∨ (a = 4 ∧ k = 5)) := by
  intro I J₀ M Z h b T hne ht _ R S hclosed hc
  exact answer h b T hne ht hclosed hc

end TwoOpen
