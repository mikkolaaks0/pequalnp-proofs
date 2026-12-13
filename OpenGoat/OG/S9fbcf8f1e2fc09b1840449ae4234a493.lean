import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Symmetrizing a degree-three table against its complement eliminates
   the cubic part. A disjoint-block argument and a greedy bipartition
   then bound how many coordinates must be discarded. -/
namespace CubicFlat
open Finset
variable {m : ℕ}
abbrev S (m : ℕ) := Finset (Fin m)
def F (f : S m → ℤ) (s : S m) := ∑ t ∈ s.powerset, f t
def W (f : S m → ℤ) (s : S m) := ∑ t ∈ s.powerset, (t.card : ℤ) * f t
def H (f : S m → ℤ) (s : S m) := F f s + F f sᶜ + 63
def D (h : S m → ℤ) (a b : S m) := h (a ∪ b) - h a - h b
def Quad (h : S m → ℤ) := ∀ a b c, Disjoint a b → Disjoint a c → Disjoint b c →
    D h (a ∪ b) c = D h a c + D h b c

lemma cross (h : S m → ℤ) (a b : S m) : D h a b = D h b a := by
  unfold D
  rw [union_comm]
  omega

@[simp] lemma base {f : S m → ℤ} (h : f ∅ = 1) : F f ∅ = 1 := by simp [F, h]

-- Each monomial contributes if it misses the cut or lies inside it.
def atom (t : S m) (x : ℤ) (a : S m) : ℤ :=
  (if t ⊆ a then x else 0) + (if Disjoint t a then x else 0)

lemma expr (f : S m → ℤ) (a : S m) :
    (∑ t, atom t (f t) a) = F f a + F f aᶜ := by
  have ha : univ.filter (fun t : S m => t ⊆ a) = a.powerset := by ext; simp
  have hb : univ.filter (fun t : S m => Disjoint t a) = (aᶜ).powerset := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_powerset, disjoint_left, subset_iff]
    simp
  simp only [atom, sum_add_distrib, ← sum_filter, ha, hb, F]

lemma miss {t a : S m} (h : Disjoint t a) (x : ℤ) (b : S m) :
    atom t x (a ∪ b) = atom t x b := by
  have hs : t ⊆ a ∪ b ↔ t ⊆ b := by
    constructor
    · exact fun sub i hi => (mem_union.mp (sub hi)).resolve_left (disjoint_left.mp h hi)
    · exact fun sub => sub.trans subset_union_right
  simp [atom, hs, h]

lemma triple {t a b c : S m} (hs : t.card ≤ 3) (hab : Disjoint a b)
    (hac : Disjoint a c) (hbc : Disjoint b c)
    (ha : ¬Disjoint t a) (hb : ¬Disjoint t b) (hc : ¬Disjoint t c) :
    t ⊆ a ∪ b ∪ c := by
  obtain ⟨i,hi,ia⟩ := not_disjoint_iff.mp ha
  obtain ⟨j,hj,jb⟩ := not_disjoint_iff.mp hb
  obtain ⟨k,hk,kc⟩ := not_disjoint_iff.mp hc
  have ij : i ≠ j := fun e => disjoint_left.mp hab ia (e.symm ▸ jb)
  have ik : i ≠ k := fun e => disjoint_left.mp hac ia (e.symm ▸ kc)
  have jk : j ≠ k := fun e => disjoint_left.mp hbc jb (e.symm ▸ kc)
  have sub : ({i,j,k} : S m) ⊆ t := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have eq := eq_of_subset_of_card_le sub (by simpa [ij,ik,jk] using hs)
  rw [← eq]
  intro w hw
  simp at hw
  rcases hw with rfl|rfl|rfl <;> simp [*]

lemma quadratic (f : S m → ℤ) (hd : ∀ t : S m, 3 < t.card → f t = 0)
    (hz : H f ∅ = 0) : Quad (H f) := by
  intro a b c hab hac hbc
  have e : ∀ t : S m, let g := atom t (f t);
      g (a ∪ b ∪ c) + g a + g b + g c =
      g (a ∪ b) + g (a ∪ c) + g (b ∪ c) + g ∅ := by
    intro t
    dsimp only
    by_cases h : 3 < t.card
    · simp [hd t h, atom]
    by_cases ha : Disjoint t a
    · have h0 := miss ha (f t) ∅
      rw [union_empty] at h0
      rw [union_assoc, miss ha, miss ha, miss ha, h0]
      omega
    by_cases hb : Disjoint t b
    · have h0 := miss hb (f t) ∅
      rw [union_empty] at h0
      rw [union_comm a b, union_assoc, miss hb, miss hb, miss hb, h0]
      omega
    by_cases hc : Disjoint t c
    · have h0 := miss hc (f t) ∅
      rw [union_empty] at h0
      rw [union_comm (a ∪ b) c, union_comm a c, union_comm b c, miss hc, miss hc, miss hc, h0]
    have sub := triple (by omega : t.card ≤ 3) hab hac hbc ha hb hc
    have n : ∀ u v : S m, ¬Disjoint t v → Disjoint u v → ¬ t ⊆ u :=
      fun _ _ ht d htu => ht (Disjoint.mono_left htu d)
    have e0 := n ∅ a ha (by simp)
    have ea := n a b hb hab
    have eb := n b c hc hbc
    have ec := n c a ha hac.symm
    have eab := n (a ∪ b) c hc (disjoint_union_left.mpr ⟨hac,hbc⟩)
    have eac := n (a ∪ c) b hb (disjoint_union_left.mpr ⟨hab,hbc.symm⟩)
    have ebc := n (b ∪ c) a ha (disjoint_union_left.mpr ⟨hab.symm,hac.symm⟩)
    simp only [atom, disjoint_union_right, ha,hb,hc,sub,e0,ea,eb,ec,eab,eac,ebc,
      disjoint_empty_right, false_and, ↓reduceIte, add_zero, zero_add]
  have q := sum_congr (s₁ := (univ : Finset (S m))) rfl (fun t _ => e t)
  simp only [sum_add_distrib, expr] at q
  unfold D
  unfold H at hz ⊢
  omega

lemma magnitude {z : ℤ} {n : ℕ} (h : z ∣ (2:ℤ)^n) :
    ∃ k ≤ n, z.natAbs = 2^k := by
  apply (Nat.dvd_prime_pow Nat.prime_two).mp
  simpa using Int.natAbs_dvd_natAbs.mpr h

lemma size_le {z : ℤ} {n k : ℕ} (h : z ∣ (2:ℤ)^n) (hn : n ≤ k) :
    z.natAbs ≤ 2^k := by
  obtain ⟨r, hr, e⟩ := magnitude h
  rw [e]
  exact Nat.pow_le_pow_right (by decide) (hr.trans hn)

lemma gap {z : ℤ} {n : ℕ} (h : z ∣ (2:ℤ)^n) (b : |z| ≤ 128) :
    z = -128 ∨ z = -64 ∨ z = -32 ∨ -16 ≤ z := by
  have ba := abs_le.mp b
  obtain ⟨k, _, e⟩ := magnitude h
  by_cases hk : k ≤ 4
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  by_cases h8 : 8 ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h8
    omega
  rcases (by omega : k = 5 ∨ k = 6 ∨ k = 7) with rfl|rfl|rfl <;> norm_num at e <;> omega

structure Data (f : S m → ℤ) : Prop where
  init : f ∅ = 1
  deg : ∀ s : S m, 3 < s.card → f s = 0
  dvd : ∀ s, F f s ∣ (2 : ℤ)^s.card
  bound : ∀ s, |F f s| ≤ 128
  mod9 : ∀ s, (9 : ℤ) ∣ F f s + F f sᶜ + 3 * W f s
  last : F f univ = -64

variable {f : S m → ℤ}

lemma Data.start (d : Data f) : H f ∅ = 0 := by
  simp [H, base d.init, d.last]

lemma Data.bounds (d : Data f) (s : S m) : -129 ≤ H f s ∧ H f s ≤ 255 := by
  have side (a : S m) : F f a = -128 ∨ F f a = 128 ∨
      (-64 ≤ F f a ∧ F f a ≤ 64) := by
    have := gap (d.dvd a) (d.bound a)
    have := gap (neg_dvd.mpr (d.dvd a)) (by rw [abs_neg]; exact d.bound a)
    omega
  have s₁ := side s
  have s₂ := side sᶜ
  have := d.mod9 s
  unfold H
  omega

lemma Data.low (d : Data f) (s : S m) (hs : s.card ≤ 2) : -69 ≤ H f s := by
  have := size_le (d.dvd s) hs
  have := abs_le.mp (d.bound sᶜ)
  unfold H
  omega

lemma Data.zero (d : Data f) {s : S m} (hs : s.card ≤ 3) (hz : H f s = 0) : F f s = 1 := by
  have := size_le (d.dvd s) hs
  have := gap (d.dvd sᶜ) (d.bound sᶜ)
  unfold H at hz
  omega

lemma Data.weight (d : Data f) {s : S m} (hs : s.card ≤ 2)
    (hh : s.card = 2 → ∀ i ∈ s, H f {i} = 0) :
    W f s = (s.card : ℤ) * (F f s - 1) := by
  have he : (∑ t ∈ s.powerset, if t = ∅ then f t else 0) = 1 := by simp [d.init]
  unfold W F
  rw [← he, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro t ht
  by_cases h0 : t = ∅
  · simp [h0]
  by_cases h : t = s
  · simp only [h0, ↓reduceIte, sub_zero]; rw [h]
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, h⟩)
  have pos := card_pos.mpr (nonempty_of_ne_empty h0)
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : t.card = 1)
  have hi := d.zero (by simp : ({i} : S m).card ≤ 3)
    (hh (by simp at lt; omega) i (by simpa using ht))
  have hz : f {i} = 0 := by
    have he : ({i} : S m).powerset = {∅,{i}} := by
      change (insert i (∅ : S m)).powerset = _
      rw [powerset_insert]
      simp
    simp [F, he, d.init] at hi
    omega
  simp [hz]

lemma Data.small (d : Data f) {s : S m} (hu : s.card = 1 ∨ s.card = 2)
    (hh : s.card = 2 → ∀ i ∈ s, H f {i} = 0) (hn : -66 < H f s) :
    H f s = 0 ∨ 36 - 3 * (s.card : ℤ) ≤ H f s := by
  have w := d.weight (by omega : s.card ≤ 2) hh
  have r := d.mod9 s
  rw [w] at r
  have hi := size_le (d.dvd s) (le_refl _)
  have := gap (d.dvd sᶜ) (d.bound sᶜ)
  unfold H at hn ⊢
  rcases hu with hs|hs <;> rw [hs] at hi r ⊢ <;> norm_num at hi r ⊢ <;> omega

-- A negative block costs at most two coordinates. Two disjoint ones
-- interact by at least 51, so there cannot be six disjoint blocks.
def Neg (h : S m → ℤ) (b : S m) := b.card ≤ 2 ∧ h b ≤ -66

lemma neg_cross (d : Data f) {b c : S m} (hb : Neg (H f) b) (hc : Neg (H f) c) :
    51 ≤ D (H f) b c := by
  have hn : (b ∪ c).card ≤ 4 := (card_union_le b c).trans (by have := hb.1; have := hc.1; omega)
  have hl : -81 ≤ H f (b ∪ c) := by
    have := size_le (d.dvd (b ∪ c)) hn
    have := abs_le.mp (d.bound (b ∪ c)ᶜ)
    unfold H
    omega
  unfold D
  have := hb.2
  have := hc.2
  omega

lemma remove_neg (d : Data f) (q : Quad (H f)) :
    ∃ r : S m, r.card ≤ 10 ∧ ∀ b, Disjoint r b → b.card ≤ 2 → -66 < H f b := by
  classical
  by_contra fail
  have extend (r : S m) (hr : r.card ≤ 10) : ∃ b, Disjoint r b ∧ Neg (H f) b := by
    by_contra h
    apply fail
    refine ⟨r, hr, fun b hdis hsize => ?_⟩
    exact lt_of_not_ge (fun hb => h ⟨b,hdis,hsize,hb⟩)
  have seq (k : ℕ) (hk : k ≤ 6) : ∃ r : S m, r.card ≤ 2*k ∧
      51 * (k:ℤ)^2 - 189 * k ≤ 2 * H f r ∧
      ∀ b, Disjoint r b → Neg (H f) b → 51 * (k:ℤ) ≤ D (H f) r b := by
    induction k with
    | zero =>
      refine ⟨∅, by simp, by simp [d.start], ?_⟩
      intro b _ _
      simp [D, d.start]
    | succ k ih =>
      obtain ⟨r,hr,l,j⟩ := ih (by omega)
      obtain ⟨b,hdis,hb⟩ := extend r (by omega)
      refine ⟨r ∪ b, (card_union_le r b).trans (by have := hb.1; omega), ?_, ?_⟩
      · have hb' := d.low b hb.1
        have hj := j b hdis hb
        unfold D at hj
        push_cast
        linarith
      · intro c hc hneg
        obtain ⟨hrc,hbc⟩ := disjoint_union_left.mp hc
        rw [q r b c hdis hrc hbc]
        have := neg_cross d hb hneg
        have := j c hrc hneg
        omega
  obtain ⟨r,_,l,_⟩ := seq 6 le_rfl
  have := (d.bounds r).2
  norm_num at l
  omega

-- Insert a new coordinate on the side where its marginal increment is
-- larger. This avoids averaging over all bipartitions of the set.
lemma greedy {h : S m → ℤ} (q : Quad h) (e : h ∅ = 0) (p : S m)
    (hp : ∀ i ∈ p, 33 ≤ h {i}) :
    ∃ a b : S m, Disjoint a b ∧ a ∪ b = p ∧
      h p + 33 * (p.card : ℤ) ≤ 2 * (h a + h b) := by
  induction p using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp,by simp [e]⟩
  | @insert i p hi ih =>
    obtain ⟨a,b,hab,rfl,hl⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
    have hh := hp i (mem_insert_self _ _)
    have hia : i ∉ a := fun hj => hi (mem_union_left _ hj)
    have hib : i ∉ b := fun hj => hi (mem_union_right _ hj)
    have k := q a b {i} hab (by simp [hia]) (by simp [hib])
    simp only [D, union_singleton] at k
    rw [card_insert_of_notMem hi]
    rcases le_total (h (insert i a) + h b) (h a + h (insert i b)) with he|he
    · exact ⟨a,insert i b, by simp [hab,hia], by ext; simp, by omega⟩
    · exact ⟨insert i a,b, by simp [hab,hib], by ext; simp, by omega⟩

lemma positive_bound (d : Data f) (q : Quad (H f)) (p : S m)
    (hp : ∀ i ∈ p, 33 ≤ H f {i}) : p.card ≤ 34 := by
  obtain ⟨a,b,_,_,hl⟩ := greedy q d.start p hp
  have := (d.bounds a).2
  have := (d.bounds b).2
  have := (d.bounds p).1
  omega

-- Remaining positive pairs can be paid for by a single endpoint.
-- All other pairs cost zero, so adding a vertex of marginal cost
-- zero preserves vanishing on every subset already retained.
def Sparse (h : S m → ℤ) (g : S m) :=
  (∀ i ∈ g, h {i} = 0) ∧
  (∀ i ∈ g, ∀ j ∈ g, i ≠ j → h {i,j} = 0 ∨ 30 ≤ h {i,j})

lemma delta {h : S m → ℤ} (q : Quad h) (e : h ∅ = 0) {g : S m}
    (hg : Sparse h g) {i : Fin m} (hi : i ∈ g) (s : S m) (hs : s ⊆ g) (hn : i ∉ s) :
    D h s {i} = 0 ∨ 30 ≤ D h s {i} := by
  induction s using Finset.induction_on with
  | empty => simp [D,e]
  | @insert j s hj ih =>
    have hjg := hs (mem_insert_self _ _)
    have hji : j ≠ i := fun t => hn (by rw [← t]; simp)
    have his : i ∉ s := fun t => hn (mem_insert_of_mem t)
    have hp := hg.2 j hjg i hi hji
    have dd : D h {j} {i} = h {j,i} := by simp [D, hg.1 j hjg, hg.1 i hi]
    have := ih (fun _ hx => hs (mem_insert_of_mem hx)) his
    rw [← singleton_union, q _ _ _ (by simp [hj]) (by simp [hji]) (by simp [his]), dd]
    omega

lemma delta_zero {h : S m → ℤ} (q : Quad h) (e : h ∅ = 0) {g : S m}
    (hg : Sparse h g) {i : Fin m} (hi : i ∈ g) {s : S m} (hs : s ⊆ g) (hn : i ∉ s)
    (hz : D h s {i} = 0) (t : S m) (ht : t ⊆ s) : D h t {i} = 0 := by
  have nt : i ∉ t := fun v => hn (ht v)
  have nr : i ∉ s \ t := fun v => hn (mem_sdiff.mp v).1
  have ht' := delta q e hg hi t (ht.trans hs) nt
  have hr' := delta q e hg hi (s \ t) (sdiff_subset.trans hs) nr
  have k := q t (s \ t) {i} disjoint_sdiff (by simp [nt]) (by simp [nr])
  rw [union_sdiff_of_subset ht] at k
  omega

lemma trim {h : S m → ℤ} (q : Quad h) (e : h ∅ = 0) {g : S m} (hg : Sparse h g)
    (s : S m) (hs : s ⊆ g) :
    ∃ u ⊆ s, (∀ t ⊆ u, h t = 0) ∧ 30 * ((s.card:ℤ) - u.card) ≤ h s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_, by simp [e]⟩
    intro t ht
    simpa [subset_empty.mp ht] using e
  | @insert i s hi ih =>
    have hig := hs (mem_insert_self _ _)
    have sg : s ⊆ g := fun j hj => hs (mem_insert_of_mem hj)
    obtain ⟨u,hu,flat,bd⟩ := ih sg
    have hz := hg.1 i hig
    have step : h (insert i s) = h s + D h s {i} := by simp [D, hz, union_singleton]
    rcases delta q e hg hig s sg hi with hd | hd
    · refine ⟨insert i u, insert_subset_insert i hu, ?_, ?_⟩
      · intro t ht
        by_cases hit : i ∈ t
        · have hs' : t.erase i ⊆ u := by
            intro j hj
            obtain ⟨hne, hjt⟩ := mem_erase.mp hj
            exact (mem_insert.mp (ht hjt)).resolve_left hne
          have k := delta_zero q e hg hig sg hi hd _ (hs'.trans hu)
          rw [D, union_singleton, insert_erase hit, flat _ hs', hz] at k
          omega
        · exact flat _ (fun j hj => (mem_insert.mp (ht hj)).resolve_left
            (fun he => hit (he ▸ hj)))
      · have hiu : i ∉ u := fun h => hi (hu h)
        rw [card_insert_of_notMem hi, card_insert_of_notMem hiu]
        omega
    · refine ⟨u, hu.trans (subset_insert _ _), flat, ?_⟩
      rw [card_insert_of_notMem hi]
      omega

lemma lift_flat (d : Data f) {u : S m} (hu : ∀ t ⊆ u, H f t = 0) :
    ∀ t ⊆ u, F f t = 1 := by
  have clear (s : S m) (hs : s ⊆ u) (hne : s ≠ ∅) : f s = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases h : 3 < s.card
      · exact d.deg s h
      have e := d.zero (le_of_not_gt h) (hu s hs)
      have small : ∑ t ∈ s.powerset.erase s, f t = f ∅ := by
        apply sum_eq_single ∅
        · intro t ht hn
          obtain ⟨hts,htp⟩ := mem_erase.mp ht
          have sub := mem_powerset.mp htp
          exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hts⟩) (sub.trans hs) hn
        · intro h'
          exact False.elim (h' (mem_erase.mpr ⟨Ne.symm hne, mem_powerset.mpr (empty_subset _)⟩))
      have a := sum_erase_add s.powerset f (mem_powerset.mpr (Subset.rfl : s ⊆ s))
      unfold F at e
      rw [small, d.init, e] at a
      omega
  intro t ht
  unfold F
  rw [sum_eq_single ∅, d.init]
  · intro s hs hne
    exact clear s ((mem_powerset.mp hs).trans ht) hne
  · simp

theorem flat52 (d : Data f) : ∃ u : S m, m ≤ u.card + 52 ∧ ∀ t ⊆ u, F f t = 1 := by
  have q := quadratic f d.deg d.start
  obtain ⟨r, hr, good⟩ := remove_neg d q
  let g := (rᶜ).filter fun i => H f {i} = 0
  let p := (rᶜ).filter fun i => ¬ H f {i} = 0
  have count : g.card + p.card = m - r.card := by
    unfold g p
    rw [card_filter_add_card_filter_not, card_compl, Fintype.card_fin]
  have pb : p.card ≤ 34 := by
    refine positive_bound d q p ?_
    intro i hi
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    have hir := mem_compl.mp hi
    have h := d.small (s := {i}) (Or.inl (by simp)) (by simp)
      (good _ (by simp [hir]) (by simp))
    rw [card_singleton] at h
    omega
  have sp : Sparse (H f) g := by
    constructor
    · exact fun i hi => (mem_filter.mp hi).2
    intro i hi j hj hij
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    have hir := mem_compl.mp hi
    have hjr := mem_compl.mp hj
    have hc : ({i,j} : S m).card = 2 := by simp [hij]
    have h := d.small (s := {i,j}) (Or.inr hc) (by simp [ei,ej])
      (good _ (by simp [hir,hjr]) (by omega))
    rw [hc] at h
    omega
  obtain ⟨u,_,hu,hp⟩ := trim q d.start sp g Subset.rfl
  have := (d.bounds g).2
  exact ⟨u, by omega, lift_flat d hu⟩

end CubicFlat

theorem OG.S9fbcf8f1e2fc09b1840449ae4234a493 : ∀ (m : ℕ) (f : Finset (Fin m) → ℤ), let F := fun s : Finset (Fin m) => Finset.sum s.powerset f; let Q := fun s : Finset (Fin m) => F s + F sᶜ; f ∅ = 1 → (∀ s : Finset (Fin m), 3 < s.card → f s = 0) → (∀ s, F s ∣ (2 : ℤ)^s.card) → (∀ s, |F s| ≤ 128) → (∀ s : Finset (Fin m), (9 : ℤ) ∣ Q s + 3 * ∑ t ∈ s.powerset, (t.card : ℤ) * f t) → F Finset.univ = -64 → ∃ U : Finset (Fin m), m ≤ U.card + 74 ∧ (∀ s ⊆ U, F s = 1) := by
  intro m f F Q h0 hd hv hb h9 he
  have d : CubicFlat.Data f := ⟨h0,hd,hv,hb,h9,he⟩
  obtain ⟨u,hu,flat⟩ := CubicFlat.flat52 d
  exact ⟨u, by omega, flat⟩
