import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
The accounting is local to a point of degree three. A set of six points
with nine free columns will be called an oval. Each of the twelve ovals
has a budget of four units and pays the same integral amount to all its
fully covered points of degree three. We show that each such point receives
at least seven units.
-/

namespace Dozen

open Finset

abbrev P := Fin 25
abbrev J := Fin 30
abbrev K := Fin 12
abbrev Row := Finset P
abbrev Family := K → Row

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (i : P) (j : J) : Prop := (table.getD i.val 0).testBit j.val = false

instance (i : P) (j : J) : Decidable (free i j) := by
  unfold free
  infer_instance

def cols (s : Row) : Finset J := univ.filter (fun j => ∀ i ∈ s, free i j)
def oval (s : Row) : Prop := s.card = 6 ∧ (cols s).card = 9
def regular (R : Family) : Prop := ∀ k, oval (R k)
def supp (R : Family) (p : P) : Finset K := univ.filter (fun k => p ∈ R k)
def paid (R : Family) (p : P) : Prop :=
  (supp R p).card = 3 ∧ ∀ j, free p j → ∃ k, p ∈ R k ∧ j ∈ cols (R k)

instance (R : Family) (p : P) : Decidable (paid R p) := by
  unfold paid
  infer_instance

def goods (R : Family) : Row := univ.filter (paid R)
def served (R : Family) (k : K) : Row := (goods R).filter (fun p => p ∈ R k)
def load (R : Family) (k : K) := (served R k).card
def rate (d : ℕ) := if d ≤ 1 then 4 else if d ≤ 2 then 2 else if d ≤ 4 then 1 else 0
def enough (R : Family) (a b c : K) : Prop :=
  7 ≤ rate (load R a) + rate (load R b) + rate (load R c)

@[simp] theorem mem_cols {s : Row} {j : J} : j ∈ cols s ↔ ∀ i ∈ s, free i j := by
  simp only [cols, mem_filter, mem_univ, true_and]

@[simp] theorem mem_supp {R : Family} {k : K} {p : P} :
    k ∈ supp R p ↔ p ∈ R k := by
  simp only [supp, mem_filter, mem_univ, true_and]

@[simp] theorem mem_goods {R : Family} {p : P} : p ∈ goods R ↔ paid R p := by
  simp only [goods, mem_filter, mem_univ, true_and]

@[simp] theorem mem_served {R : Family} {k : K} {p : P} :
    p ∈ served R k ↔ paid R p ∧ p ∈ R k := by
  simp only [served, mem_filter, mem_goods]

theorem budget (d : ℕ) : d * rate d ≤ 4 := by
  unfold rate
  split_ifs <;> omega

def localBound (p : P) (s : Row) : Prop :=
  ∀ (R : Family), regular R → paid R p → ∀ a b c, supp R p = {a,b,c} →
    R a = s → enough R a b c

theorem count_bound (R : Family) (hR : regular R)
    (localProof : ∀ p s, p ∈ s → oval s → localBound p s) : (goods R).card ≤ 6 := by
  have point : ∀ p ∈ goods R, 7 ≤ ∑ k ∈ supp R p, rate (load R k) := by
    intro p hp
    have hg := mem_goods.mp hp
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hg.1
    have ha : p ∈ R a := mem_supp.mp (by rw [he]; simp)
    have h := localProof p (R a) ha (hR a) R hR hg a b c he rfl
    rw [he, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
    simpa only [enough, Nat.add_assoc] using h
  have total : (goods R).card * 7 ≤ 48 := by
    calc
      _ = ∑ _p ∈ goods R, 7 := by simp
      _ ≤ ∑ p ∈ goods R, ∑ k ∈ supp R p, rate (load R k) := sum_le_sum point
      _ = ∑ k : K, ∑ p ∈ served R k, rate (load R k) := by
        simp only [supp, served, sum_filter]
        rw [sum_comm]
      _ = ∑ k : K, load R k * rate (load R k) := by simp [load]
      _ ≤ ∑ _k : K, 4 := sum_le_sum (fun k _ => budget (load R k))
      _ = 48 := by simp [K]
  omega

/-! Relabeling preserves both the costs and which points are paid. -/

structure Rename where
  pt : P ≃ P
  ln : J ≃ J
  geom : ∀ i j, free (pt i) (ln j) ↔ free i j

namespace Rename

def push (e : Rename) (s : Row) : Row := s.map e.pt.toEmbedding
def act (e : Rename) (R : Family) : Family := fun k => e.push (R k)

variable (e : Rename)

@[simp] theorem mem_push (i : P) (s : Row) : e.pt i ∈ e.push s ↔ i ∈ s := by
  exact Finset.mem_map' e.pt.toEmbedding

@[simp] theorem mem_col (s : Row) (j : J) :
    e.ln j ∈ cols (e.push s) ↔ j ∈ cols s := by
  rw [mem_cols, mem_cols]
  constructor
  · intro h i hi
    exact (e.geom i j).mp (h (e.pt i) ((e.mem_push i s).mpr hi))
  · intro h i hi
    obtain ⟨x,rfl⟩ := e.pt.surjective i
    exact (e.geom x j).mpr (h x ((e.mem_push x s).mp hi))

theorem cols_push (s : Row) : cols (e.push s) = (cols s).map e.ln.toEmbedding := by
  ext j
  obtain ⟨j,rfl⟩ := e.ln.surjective j
  rw [mem_col]
  exact (Finset.mem_map' e.ln.toEmbedding).symm

theorem oval_push {s : Row} (h : oval s) : oval (e.push s) := by
  unfold oval
  rw [e.cols_push, card_map]
  exact ⟨by simpa only [push, card_map] using h.1, h.2⟩

theorem regular_act {R : Family} (h : regular R) : regular (e.act R) :=
  fun k => e.oval_push (h k)

theorem supp_act (R : Family) (p : P) : supp (e.act R) (e.pt p) = supp R p := by
  ext k
  rw [mem_supp, mem_supp]
  exact e.mem_push p (R k)

theorem paid_act (R : Family) (p : P) : paid (e.act R) (e.pt p) ↔ paid R p := by
  unfold paid
  rw [e.supp_act]
  apply and_congr_right
  intro _
  constructor
  · intro h j hj
    obtain ⟨k, hk, hc⟩ := h (e.ln j) ((e.geom p j).mpr hj)
    exact ⟨k, (e.mem_push p _).mp hk, (e.mem_col _ _).mp hc⟩
  · intro h j hj
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    obtain ⟨k, hk, hc⟩ := h j ((e.geom p j).mp hj)
    exact ⟨k, (e.mem_push p _).mpr hk, (e.mem_col _ _).mpr hc⟩

theorem load_act (R : Family) (k : K) : load (e.act R) k = load R k := by
  have he : served (e.act R) k = e.push (served R k) := by
    ext p
    obtain ⟨p,rfl⟩ := e.pt.surjective p
    rw [e.mem_push, mem_served, mem_served, e.paid_act]
    exact and_congr Iff.rfl (e.mem_push p (R k))
  unfold load
  rw [he, push, card_map]

theorem transport {p : P} {s : Row} (h : localBound (e.pt p) (e.push s)) :
    localBound p s := by
  intro R hR hp a b c hs ha
  have hc := h (e.act R) (e.regular_act hR) ((e.paid_act R p).mpr hp) a b c
    ((e.supp_act R p).trans hs) (congrArg e.push ha)
  simpa only [enough, load_act] using hc

end Rename


/-!
Each point is incident to six lines and each pair to exactly one.
If six points miss nine lines the elementary union bound is sharp,
which forbids any three of them on one line.
-/

def lines (p : P) := (univ : Finset J).filter (fun j => ¬free p j)
def touched (s : Row) := s.biUnion lines

@[simp] theorem mem_lines {p : P} {j : J} : j ∈ lines p ↔ ¬free p j := by
  simp [lines]

theorem six : ∀ p : P, (lines p).card = 6 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem pairCount : ∀ p q : P, p ≠ q → (lines p ∩ lines q).card = 1 := by
  decide +kernel

theorem touched_add (s : Row) (p : P) (h : p ∉ s) :
    (touched s).card + 6 ≤ (touched (insert p s)).card + s.card := by
  have he : touched s ∩ lines p = s.biUnion (fun q => lines q ∩ lines p) := by
    ext j
    simp only [touched, mem_inter, mem_biUnion]
    aesop
  have ht : (touched s ∩ lines p).card ≤ s.card := by
    rw [he]
    calc
      _ ≤ ∑ q ∈ s, (lines q ∩ lines p).card := card_biUnion_le
      _ = ∑ _q ∈ s, 1 := by
        apply sum_congr rfl
        intro q hq
        exact pairCount q p (by rintro rfl; exact h hq)
      _ = _ := by simp
  have hu := card_union_add_card_inter (touched s) (lines p)
  rw [six] at hu
  have hi : touched (insert p s) = touched s ∪ lines p := by
    simp only [touched, biUnion_insert, union_comm]
  rw [hi]
  omega

theorem excess_mono (s t : Row) (h : s ⊆ t) :
    2 * (touched s).card + s.card^2 + 13*t.card ≤
    2 * (touched t).card + t.card^2 + 13*s.card := by
  suffices hh : ∀ u : Row, 2 * (touched s).card + s.card^2 + 13*(u ∪ s).card ≤
      2 * (touched (u ∪ s)).card + (u ∪ s).card^2 + 13*s.card by
    simpa only [union_eq_left.mpr h] using hh t
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert p u hp ih =>
    rw [insert_union]
    by_cases hpu : p ∈ u ∪ s
    · simpa only [insert_eq_of_mem hpu] using ih
    · have ha := touched_add (u ∪ s) p hpu
      rw [card_insert_of_notMem hpu]
      nlinarith

theorem noThree {s : Row} (h : oval s) {a b c : P} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {j : J} (hja : j ∈ lines a) (hjb : j ∈ lines b) (hjc : j ∈ lines c) : False := by
  have hx : touched s = univ \ cols s := by
    ext k
    simp [touched]
  have hs : (touched s).card = 21 := by
    rw [hx, card_sdiff_of_subset (subset_univ _), h.2, card_univ]
    decide
  have hint (x y : P) (hne : x ≠ y) (hxj : j ∈ lines x) (hyj : j ∈ lines y) :
      lines x ∩ lines y = {j} := by
    obtain ⟨k,hk⟩ := card_eq_one.mp (pairCount x y hne)
    have hjk : j = k := mem_singleton.mp (hk ▸ mem_inter.mpr ⟨hxj,hyj⟩)
    exact hjk.symm ▸ hk
  have hl : lines a ∩ (lines b ∪ lines c) = {j} := by
    rw [inter_union_distrib_left, hint a b hab hja hjb, hint a c hac hja hjc, union_idempotent]
  have hu := card_union_add_card_inter (lines a) (lines b ∪ lines c)
  have hv := card_union_add_card_inter (lines b) (lines c)
  rw [hl, card_singleton, six] at hu
  rw [pairCount b c hbc, six, six] at hv
  have he : (touched {a,b,c}).card = 16 := by
    have hh : touched {a,b,c} = lines a ∪ (lines b ∪ lines c) := by
      simp only [touched, biUnion_insert, singleton_biUnion]
    rw [hh]
    omega
  have ht : ({a,b,c} : Row) ⊆ s := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hn := excess_mono _ _ ht
  have hf : ({a,b,c} : Row).card = 3 :=
    card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  rw [hf, h.1, he, hs] at hn
  omega


/-!
Binary masks store a point set and the union of its incident line sets.
The third mask need only record lines hit at least twice.
-/

def row (x : ℕ) : Row := univ.filter (fun i => x.testBit i.val = true)
def avoid (y : ℕ) : Finset J := univ.filter (fun j => y.testBit j.val = false)
def hit (p : P) := table.getD p.val 0

@[simp] theorem mem_row {x : ℕ} {p : P} : p ∈ row x ↔ x.testBit p.val = true := by
  simp [row]

@[simp] theorem mem_avoid {x : ℕ} {j : J} : j ∈ avoid x ↔ x.testBit j.val = false := by
  simp [avoid]

theorem disjoint_mask {x y : ℕ} (h : x < 2 ^ 30)
    (hx : ∀ j : J, x.testBit j.val = true → y.testBit j.val = true → False) :
    x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 30
  · have hh := hx ⟨i,hi⟩
    change x.testBit i = true → y.testBit i = true → False at hh
    cases ex : x.testBit i <;> cases ey : y.testBit i <;> simp_all
  · have hlt : x < 2 ^ i := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

def State (s : Row) (x y d : ℕ) : Prop :=
  row x = s ∧ avoid y = cols s ∧ ∀ j : J, d.testBit j.val = true →
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ j ∈ lines a ∧ j ∈ lines b

theorem State.safe {A s : Row} {x y d : ℕ} (h : State s x y d)
    (hA : oval A) (hs : s ⊆ A) {p : P} (hp : p ∈ A) (hn : p ∉ s) :
    hit p &&& d = 0 := by
  have hb : ∀ q : P, hit q < 2 ^ 30 := by decide +kernel
  apply disjoint_mask (hb p)
  intro j hj hd
  obtain ⟨a,ha,b,hb',hab,hja,hjb⟩ := h.2.2 j hd
  have hap : a ≠ p := by rintro rfl; exact hn ha
  have hbp : b ≠ p := by rintro rfl; exact hn hb'
  have hjp : j ∈ lines p := mem_lines.mpr (by
    change ¬ (hit p).testBit j.val = false
    simp [hj])
  exact noThree hA (hs ha) (hs hb') hp hab hap hbp hja hjb hjp

theorem State.extend {s : Row} {x y d : ℕ} (h : State s x y d) (p : P) (hp : p ∉ s) :
    State (insert p s) (x ||| 2 ^ p.val) (y ||| hit p) (d ||| (hit p &&& y)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rw [mem_insert, ← h.1, mem_row, mem_row, Nat.testBit_or, Nat.testBit_two_pow]
    rw [Bool.or_eq_true, decide_eq_true_eq, ← Fin.ext_iff, eq_comm (a := p), or_comm]
  · ext j
    rw [mem_avoid, Nat.testBit_or, mem_cols, forall_mem_insert, ← mem_cols, ← h.2.1, mem_avoid]
    change (y.testBit j.val || (hit p).testBit j.val) = false ↔
      (hit p).testBit j.val = false ∧ y.testBit j.val = false
    cases y.testBit j.val <;> cases (hit p).testBit j.val <;> decide
  · intro j hj
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at hj
    rcases hj with hj | ⟨hpj,hyj⟩
    · obtain ⟨a,ha,b,hb,hx⟩ := h.2.2 j hj
      exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,hx⟩
    · have hno : j ∉ cols s := by rw [← h.2.1, mem_avoid]; simp [hyj]
      rw [mem_cols] at hno
      push Not at hno
      obtain ⟨a,ha,hja⟩ := hno
      refine ⟨p, mem_insert_self _ _, a,mem_insert_of_mem ha, ?_, ?_, mem_lines.mpr hja⟩
      · rintro rfl
        exact hp ha
      · apply mem_lines.mpr
        change ¬ (hit p).testBit j.val = false
        simp [hpj]

abbrev Cat := List (ℕ × ℕ)

def scan (cat : ℕ → Cat) : List P → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, x, y, _ => (cat (x % 37)).contains (x,y)
  | [], _+1, _, _, _ => true
  | p :: ps, n+1, x, y, d =>
    scan cat ps (n+1) x y d &&
      (hit p &&& d != 0 ||
        scan cat ps n (x ||| 2 ^ p.val) (y ||| hit p) (d ||| (hit p &&& y)))
termination_by structural ps => ps

def Listed (cat : Cat) (A : Row) : Prop :=
  ∃ w ∈ cat, row w.1 = A ∧ avoid w.2 = cols A

theorem scan_sound (cat : Cat) (idx : ℕ → Cat) (hidx : ∀ n : ℕ, n < 37 → idx n ⊆ cat)
    (A : Row) (hA : oval A)
    (ps : List P) (s : Row) (hs : s ⊆ A) (hl : ∀ q ∈ A, q ∉ s → q ∈ ps)
    (n : ℕ) (hn : n + s.card = 6) (x y d : ℕ) (hst : State s x y d)
    (h : scan idx ps n x y d = true) : Listed cat A := by
  have finish (s : Row) (hs : s ⊆ A) (hn : 0 + s.card = 6)
      (x y d : ℕ) (hst : State s x y d) (ps : List P)
      (h : scan idx ps 0 x y d = true) : Listed cat A := by
    have he : s = A := eq_of_subset_of_card_le hs (by rw [hA.1]; omega)
    simp only [scan, List.contains_iff_mem] at h
    exact ⟨(x,y),hidx _ (Nat.mod_lt x (by decide)) h,hst.1.trans he,hst.2.1.trans (congrArg cols he)⟩
  induction ps generalizing s n x y d with
  | nil =>
    have he : A = s := Subset.antisymm (by
      intro q hq
      by_contra hv
      simpa using hl q hq hv) hs
    have hz : n = 0 := by rw [← he, hA.1] at hn; omega
    subst n
    exact finish s hs hn x y d hst [] h
  | cons p ps ih =>
    cases n with
    | zero => exact finish s hs hn x y d hst _ h
    | succ n =>
      simp only [scan, Bool.and_eq_true, Bool.or_eq_true] at h
      by_cases hp : p ∈ A ∧ p ∉ s
      · have hz := hst.safe hA hs hp.1 hp.2
        have hgo := h.2.resolve_left (by simp [hz])
        have hi : insert p s ⊆ A := insert_subset hp.1 hs
        have hcard : n + (insert p s).card = 6 := by
          rw [card_insert_of_notMem hp.2]
          omega
        refine ih _ hi ?_ n hcard _ _ _ (hst.extend p hp.2) hgo
        intro q hq hq'
        have hv : q ∉ s := fun hh => hq' (mem_insert_of_mem hh)
        exact (List.mem_cons.mp (hl q hq hv)).resolve_left (by
          rintro rfl; exact hq' (mem_insert_self _ _))
      · refine ih _ hs ?_ _ hn x y d hst h.1
        intro q hq hv
        exact (List.mem_cons.mp (hl q hq hv)).resolve_left (by
          rintro rfl; exact hp ⟨hq,hv⟩)


/-!
Enumeration at a distinguished point. The scan proves completeness,
not just correctness of the individual candidates.
-/

def rest : List P := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]

set_option maxRecDepth 4096 in
def catalog : Cat := [
  (3665,266198835),(3715,251240311),(5513,266186221),(5893,257670589),(6307,263962215),
  (6801,261748599),(9417,249490799),(9605,266001901),(10345,251066219),(10437,249485039),
  (12465,263972477),(12579,255061743),(17745,259837883),(17987,243129843),(18533,251066039),
  (18985,246921147),(21029,259504053),(21257,263568829),(24881,255782649),(24899,259509499),
  (45441,530312429),(51777,519428019),(72225,531871543),(75073,526306795),(98633,400027051),
  (98885,400020919),(100881,530306995),(104453,466876327),(106755,531877355),(110601,462939631),
  (134337,517791591),(151841,523742909),(164035,385732327),(164241,396218109),(165957,517463719),
  (168201,529919917),(182275,448126711),(184337,465432245),(196905,397848495),(196933,391569327),
  (197713,526307127),(199685,467574695),(200739,523743079),(202761,462929711),(272545,515569263),
  (280321,528326073),(295299,398056687),(295697,398057401),(303237,519820525),(305155,448519915),
  (311817,515765689),(313361,465426107),(328241,389805883),(328451,389783035),(328965,528129455),
  (329769,532592427),(336899,461102443),(337937,465229691),(393385,381599597),(393509,394182317),
  (395395,515743343),(396297,452771631),(409873,524082877),(410629,444506045),(530049,534363509),
  (548961,511108859),(557641,383120891),(557701,383514101),(561297,534374133),(569349,466875645),
  (573507,519433459),(581641,452453881),(589937,394192755),(590371,393461619),(594437,525579767),
  (594947,461090167),(598089,534177147),(599057,458944379),(655459,376958583),(655569,400354935),
  (656521,517779325),(660497,459140981),(671781,511098613),(675843,460697335),(786597,385529597),
  (787081,385725821),(787971,511294843),(794673,528152185),(803849,452771321),(811013,444527869),
  (1050833,803001975),(1053321,798864765),(1057093,794221807),(1065731,792043003),(1124361,999749483),
  (1185795,1001766503),(1335313,993974009),(1442177,935108333),(1593349,997700853),(1638977,928511347),
  (2098505,803007915),(2099365,788182759),(2101635,800697583),(2113649,796845747),(2136081,999945911),
  (2167813,995868071),(2377737,985446331),(2425121,926597035),(2638851,981315059),(2654401,920511735),
  (3145925,668923111),(3146121,664583663),(3152001,798865127),(3164177,733804275),(3166211,725466359),
  (3408131,926792939),(3473417,868136427),(3670097,928839411),(3735557,861844983),(3948545,998028539),
  (4195523,788385127),(4198961,792459061),(4202665,784263021),(4211269,779605431),(4247561,1001776573),
  (4272131,993258863),(4342801,998035381),(4391009,930541351),(4465669,981130733),(4489857,918148605),
  (5243459,662035831),(5243537,666752885),(5255177,733476205),(5263873,792065525),(5267461,729208317),
  (5308485,930534887),(5439491,859299687),(5505161,935130477),(5578753,993973615),(5636113,859627389),
  (6291557,645855143),(6291657,654108143),(6296579,729411047),(6308929,779939255),(6311953,725477303),
  (6324355,918154727),(6357041,926607287),(6393857,1002169767),(6586377,851309999),(6619141,863696303),
  (8390417,794419129),(8391241,785774395),(8392997,796114605),(8396899,779611755),(8431621,986961647),
  (8524809,1004384045),(8552769,936758959),(8653827,989437803),(8925201,995878525),(9175585,914077561),
  (9437507,662036203),(9437777,660461435),(9443337,735426415),(9447489,802674283),(9449477,727185133),
  (9568517,928489197),(9830403,863870575),(9961993,936753017),(10096641,995475069),(10223633,863893113),
  (10486051,662417131),(10486097,660467387),(10488841,719175595),(10491137,794406831),(10491909,735819439),
  (10518601,920512427),(10747941,914077359),(10782721,989460139),(11042833,869918459),(11272195,846839547),
  (12583017,653780783),(12583461,645134269),(12588049,729411389),(12592131,712757103),(12595233,796125037),
  (12714051,913690479),(12746761,854978477),(12845585,930731837),(12877829,855365549),(12977153,981327661),
  (16778885,786144757),(16779811,783531891),(16785809,798674685),(16793897,800501689),(16834563,985124091),
  (16845841,1004199731),(16876289,932437435),(16926725,989241015),(17310729,987688313),(17432737,922660469),
  (17826181,668900605),(17826569,664255993),(17836049,731831931),(17844227,733454067),(17850625,800513273),
  (17891843,934780275),(17957009,933158517),(18024449,999726967),(18415625,869711227),(18481157,869711605),
  (18874531,649834231),(18874673,666562235),(18877445,718978999),(18891785,721333691),(18892833,784252595),
  (18940169,933146043),(18972689,865857459),(19398789,920304887),(19431427,855370995),(19465217,1004187123),
  (20971697,666562421),(20972163,649846135),(20980865,788188541),(20988933,721345973),(20996105,716631549),
  (21004805,921951669),(21069827,867421687),(21102633,917958461),(21151745,985124789),(21168145,868142903),
  (25166377,653770553),(25166597,668180413),(25169409,786145083),(25175057,735825785),(25176067,720625275),
  (25198865,937152185),(25329669,853008061),(25690147,921939579),(25731073,986967801),(25821193,852995965)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem scanned : scan (fun _ => catalog) rest 5 1 34636833 0 = true := by
  decide +kernel

theorem origin_catalog {A : Row} (ha : oval A) (h0 : 0 ∈ A) : Listed catalog A := by
  have hr : ∀ i : P, i ≠ 0 → i ∈ rest := by decide +kernel
  have init : State {0} 1 34636833 0 := by
    unfold State
    decide +kernel
  exact scan_sound catalog (fun _ => catalog) (fun _ _ => fun _ h => h) A ha rest {0} (singleton_subset_iff.mpr h0)
    (fun q _ hn => hr q (by simpa using hn)) 5 (by simp) _ _ _ init scanned

def Trip (p : P) (a b c : Row) : Prop :=
  oval a ∧ oval b ∧ oval c ∧ p ∈ a ∧ p ∈ b ∧ p ∈ c ∧
  ∀ j, free p j → j ∈ cols a ∨ j ∈ cols b ∨ j ∈ cols c

theorem trip_of_supp {R : Family} {p : P} {a b c : K}
    (hR : regular R) (hp : paid R p) (hs : supp R p = {a,b,c}) :
    Trip p (R a) (R b) (R c) := by
  refine ⟨hR a,hR b,hR c,mem_supp.mp ?_,mem_supp.mp ?_,mem_supp.mp ?_,?_⟩
  · rw [hs]; simp
  · rw [hs]; simp
  · rw [hs]; simp
  · intro j hj
    obtain ⟨k,hk,hj'⟩ := hp.2 j hj
    have hh := mem_supp.mpr hk
    simp only [hs,mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inl hj'
    · exact Or.inr (Or.inl hj')
    · exact Or.inr (Or.inr hj')

theorem Trip.relabel {p : P} {a b c : Row} (h : Trip p a b c) (e : Rename) :
    Trip (e.pt p) (e.push a) (e.push b) (e.push c) := by
  obtain ⟨ha,hb,hc,pa,pb,pc,hcov⟩ := h
  refine ⟨e.oval_push ha,e.oval_push hb,e.oval_push hc,(e.mem_push p a).mpr pa,
    (e.mem_push p b).mpr pb,(e.mem_push p c).mpr pc,?_⟩
  intro j hj
  obtain ⟨j,rfl⟩ := e.ln.surjective j
  rw [e.mem_col, e.mem_col, e.mem_col]
  exact hcov j ((e.geom p j).mp hj)

def anchor : ℕ := 8396899
def required : ℕ := 744974922
def roots : Cat := [(199685,4489857),(3735557,295697)]

def PairIn (L : Cat) (b c : Row) : Prop :=
  ∃ w ∈ L, (row w.1 = b ∧ row w.2 = c) ∨ (row w.1 = c ∧ row w.2 = b)

def pairTest (u v : ℕ × ℕ) :=
  (required &&& (u.2 &&& v.2) != 0) || roots.contains (u.1,v.1) || roots.contains (v.1,u.1)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem pair_checked : catalog.all (fun u => catalog.all (pairTest u)) = true := by
  decide +kernel

theorem origin_pair {b c : Row} (h : Trip 0 (row anchor) b c) : PairIn roots b c := by
  obtain ⟨_,hb,hc,_,pb,pc,hcov⟩ := h
  obtain ⟨u,hu,hu',hu''⟩ := origin_catalog hb pb
  obtain ⟨v,hv,hv',hv''⟩ := origin_catalog hc pc
  have hr : ∀ j : J, required.testBit j.val = true → free 0 j ∧ j ∉ cols (row anchor) := by
    decide +kernel
  have hz : required &&& (u.2 &&& v.2) = 0 := by
    apply disjoint_mask (by decide)
    intro j hreq hm
    rw [Nat.testBit_and, Bool.and_eq_true] at hm
    rcases (hcov j (hr j hreq).1).resolve_left (hr j hreq).2 with hbj | hcj
    · rw [← hu'', mem_avoid] at hbj
      simp [hbj] at hm
    · rw [← hv'', mem_avoid] at hcj
      simp [hcj] at hm
  have hh := List.all_eq_true.mp (List.all_eq_true.mp pair_checked u hu) v hv
  simp [pairTest,hz] at hh
  rcases hh with hh | hh
  · exact ⟨_,hh,Or.inl ⟨hu',hv'⟩⟩
  · exact ⟨_,hh,Or.inr ⟨hv',hu'⟩⟩


/-!
Packed permutations, with five bits per image. The six generators
swap coordinates, double the first coordinate, perform the two shear
maps and translate by the coordinate vectors. For each generator we
check the inverse and the full incidence relation.
-/

def pcode (a : ℕ) (i : P) := Fin.ofNat 25 ((a >>> (5 * i.val)) % 32)
def lcode (a : ℕ) (j : J) := Fin.ofNat 30 ((a >>> (5 * j.val)) % 32)

def Certified (a b c d : ℕ) : Prop :=
  (∀ i, pcode b (pcode a i) = i) ∧ (∀ i, pcode a (pcode b i) = i) ∧
  (∀ j, lcode d (lcode c j) = j) ∧ (∀ j, lcode c (lcode d j) = j) ∧
  (∀ i j, free (pcode a i) (lcode c j) ↔ free i j)

def fromCodes (a b c d : ℕ) (h : Certified a b c d) : Rename where
  pt := ⟨pcode a,pcode b,h.1,h.2.1⟩
  ln := ⟨lcode c,lcode d,h.2.2.1,h.2.2.2.1⟩
  geom := h.2.2.2.2

def gen0 : Rename := fromCodes 32709245148234927408697240150614714528 32709245148234927408697240150614714528 182675857614658781859306103338382564653952857 182675857614658781859306103338382564653952857
  (by unfold Certified; decide +kernel)

def gen1 : Rename := fromCodes 26025758347766032728532837599579047968 19165227574457140197308499843847653408 1286381403254589345851264376815899254473197600 1245832002143353408100007336320237783054649376
  (by unfold Certified; decide +kernel)

def gen2 : Rename := fromCodes 25804483795138665529554115526042136768 5665471217517276183708750843424982688 277726470138961351244946868287725780173162528 1103480776869438063238565530172181451945117728
  (by unfold Certified; decide +kernel)

def gen3 : Rename := fromCodes 31514190122511423505421177478050842656 27612256319310590181226327488547883040 1333681999665004702650182163404683367798807749 1333682020246598453795169688827017287728618164
  (by unfold Certified; decide +kernel)

def gen4 : Rename := fromCodes 5444164801080795059965838448708033733 26025758552225782585388172368637844148 1156714816627488828688522619246032960559876128 1287641991631810510443447756161807874015725600
  (by unfold Certified; decide +kernel)

def gen5 : Rename := fromCodes 27612256284608334503138108915518147649 31514190163397334935125521031698121732 1333682021833096186177721606576953834608921665 1333682025735030064966722038564365950788895748
  (by unfold Certified; decide +kernel)

def generator : ℕ → Rename
  | 0 => gen0
  | 1 => gen1
  | 2 => gen2
  | 3 => gen3
  | 4 => gen4
  | _ => gen5

def follow (e f : Rename) : Rename where
  pt := e.pt.trans f.pt
  ln := e.ln.trans f.ln
  geom := fun i j => (f.geom (e.pt i) (e.ln j)).trans (e.geom i j)

def chain : List ℕ → Rename
  | [] => ⟨Equiv.refl _,Equiv.refl _,fun _ _ => Iff.rfl⟩
  | g :: gs => follow (generator g) (chain gs)

def shift (p : P) : Rename :=
  chain (List.replicate ((5 - p.val / 5) % 5) 4 ++ List.replicate ((5 - p.val % 5) % 5) 5)

theorem shift_ok : ∀ p : P, (shift p).pt p = 0 := by decide +kernel

def pointList : List P := List.finRange 25

theorem pointList_full : ∀ i : P, i ∈ pointList := by decide +kernel

def imageTest (e : Rename) (x y : ℕ) : Bool :=
  pointList.all (fun i => x.testBit i.val == y.testBit (e.pt i).val)

set_option maxHeartbeats 800000 in
theorem image_ok {e : Rename} {x y : ℕ} (h : imageTest e x y = true) :
    e.push (row x) = row y := by
  ext i
  obtain ⟨p,rfl⟩ := e.pt.surjective i
  have he := beq_iff_eq.mp (List.all_eq_true.mp h p (pointList_full p))
  rw [e.mem_push, mem_row, mem_row, he]

theorem Rename.push_inj (e : Rename) {a b : Row} (h : e.push a = e.push b) : a = b := by
  ext i
  rw [← e.mem_push i a, ← e.mem_push i b, h]

def normalized (p : P) (x : ℕ) (e : Rename) : Bool :=
  (e.pt p == 0) && imageTest e x anchor

theorem normalized_spec {p : P} {x : ℕ} {e : Rename}
    (h : normalized p x e = true) : e.pt p = 0 ∧ e.push (row x) = row anchor := by
  rw [normalized, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, image_ok h.2⟩

set_option maxRecDepth 4096 in
def paths : List (ℕ × List ℕ) := [
  (3665,[1,2,1,1,3]),(3715,[1,1,1,0]),(5513,[3,2,3,2,2,0]),(5893,[2,3,2,3,2]),(6307,[1,3,1,1,0]),
  (6801,[1,2,3,2]),(9417,[1,1,1,0,1]),(9605,[2,3,2,3,2,2]),(10345,[2,2,2,2]),(10437,[2,1,2,3,1]),
  (12465,[0,1,3,1,1]),(12579,[2,0,1,3]),(17745,[3,1,2,3,2]),(17987,[1,1,1,3,0]),(18533,[2,2,2,2,0]),
  (18985,[2,0,1,1]),(21029,[2,3,2,3]),(21257,[2,3,2,2,0]),(24881,[2,0,1,3,0]),(24899,[3,1,1,1,0]),
  (45441,[2,3,1,0,1]),(51777,[1,2,3,0]),(72225,[2,2,2,0]),(75073,[1,1,2,1]),(98633,[2,2,1]),
  (98885,[2,2,1,0]),(100881,[1,2,3]),(104453,[2,2,3,1,1]),(106755,[1]),(110601,[2,1,0,1]),
  (134337,[1,2,3,1,3,0]),(151841,[3,1,2,3,0]),(164035,[3,3,3,3,0]),(164241,[3,3,0,1,1]),(165957,[1,2,3,1,3]),
  (168201,[3,1,0,1,0]),(182275,[1,2,0]),(184337,[1,0,1,1,3,0]),(196905,[0,1]),(196933,[0,1,1,2,1]),
  (197713,[1,1,2,1,0]),(199685,[2,2,3,1,1,0]),(200739,[3,1,3]),(202761,[1,2,3,1]),(272545,[2,0,1]),
  (280321,[3,2,2,2,0]),(295299,[3,3,3,0]),(295697,[3,0,1,1]),(303237,[2,3,1,0,1,0]),(305155,[1,2]),
  (311817,[1,0,1,0]),(313361,[1,0,1,1,3]),(328241,[0,1,1]),(328451,[3,3,0]),(328965,[3,2,2,3,2]),
  (329769,[2,2,2]),(336899,[1,1,1,2]),(337937,[2,2,1,3,3,0]),(393385,[0,1,2]),(393509,[3,2,2,1,0]),
  (395395,[3,1]),(396297,[1,2,3,1,0]),(409873,[3,1,2,3]),(410629,[3,2,2,3,1,1]),(530049,[2,3,2,1,0]),
  (548961,[0,1,3,1]),(557641,[3,0,1,2]),(557701,[0,1,2,1,1]),(561297,[2,3,2,1]),(569349,[2,2,3,2,2]),
  (573507,[1,3]),(581641,[2,1,0,1,0]),(589937,[2,2,3,0]),(590371,[3,0]),(594437,[2,2,3,2]),
  (594947,[1,3,2,0]),(598089,[2,2,3,3,0]),(599057,[2,2,1,3,3]),(655459,[0]),(655569,[0,1,2,1]),
  (656521,[1,3,0,1,0]),(660497,[1,3,0,1,1,3]),(671781,[0,1,3,1,0]),(675843,[1,3,2]),(786597,[0,1,1,1]),
  (787081,[3,0,1]),(787971,[1,3,3]),(794673,[2,0,1,0]),(803849,[3,1,2,3,1]),(811013,[2,2,3,2,2,0]),
  (1050833,[1,2,1,0]),(1053321,[3,0,1,0]),(1057093,[2,1,1,0,1]),(1065731,[3,3]),(1124361,[2,2,1,1]),
  (1185795,[1,3,1,1]),(1335313,[1,1,2,0,1,0]),(1442177,[1,2,3,1,0,1]),(1593349,[2,3,2,3,0]),(1638977,[1,1,2,3,0]),
  (2098505,[2,1,1,1]),(2099365,[2,3,1,3]),(2101635,[3,3,3]),(2113649,[2,3]),(2136081,[2,1,0]),
  (2167813,[2,3,1,1,0]),(2377737,[2,3,3,0]),(2425121,[2,2]),(2638851,[1,1,1,3]),(2654401,[2,1,2,0]),
  (3145925,[2,1,3,1,1]),(3146121,[2,3,1,0]),(3152001,[2,3,1,3,0]),(3164177,[2,1,1,3]),(3166211,[1,1,0]),
  (3408131,[1,1]),(3473417,[2,1,1]),(3670097,[1,1,2,3]),(3735557,[2,1,1,0]),(3948545,[2,3,3]),
  (4195523,[3,3,3,3]),(4198961,[3,2,3]),(4202665,[0,1,2,0]),(4211269,[2,1,2,3,2]),(4247561,[2,3,2,2]),
  (4272131,[1,1,3,1]),(4342801,[3,2,1,0]),(4391009,[3,2,1,2,0]),(4465669,[3,2,3,1,1,0]),(4489857,[3,2,2]),
  (5243459,[3,2,0]),(5243537,[3,0,1,1,3]),(5255177,[1,3,1,0,1]),(5263873,[3,2,3,0]),(5267461,[2,3,0,1,0]),
  (5308485,[3,2,1,3,2]),(5439491,[3,1,3,0]),(5505161,[1,3,1,0,1,0]),(5578753,[2,2,3,1,0]),(5636113,[3,2,1,3,0]),
  (6291557,[2,1,3,1,1,0]),(6291657,[2,3,1]),(6296579,[3,1,1,0]),(6308929,[2,1,1,1,0]),(6311953,[2,3,2]),
  (6324355,[3,1,1]),(6357041,[2,2,0]),(6393857,[2,3,1,1]),(6586377,[1,0,1]),(6619141,[2,3,3,3]),
  (8390417,[3,3,2,3]),(8391241,[3,0,1,2,0]),(8392997,[0,1,3,2,0]),(8396899,[]),(8431621,[2,2,1,0,1]),
  (8524809,[3,2,3,2,2]),(8552769,[1,2,0,1]),(8653827,[1,1,1]),(8925201,[3,3,2,1,0]),(9175585,[0,1,3,3,0]),
  (9437507,[1,1,2]),(9437777,[0,1,1,2,3]),(9443337,[1,1,0,1]),(9447489,[1,2,1]),(9449477,[2,1,3,1,0,1]),
  (9568517,[3,2,2,3,2,1]),(9830403,[3,1,0]),(9961993,[1,1,0,1,0]),(10096641,[3,3,2,1]),(10223633,[1,3,0,1,1]),
  (10486051,[2]),(10486097,[2,3,1,3,1,0]),(10488841,[1,2,1,1]),(10491137,[2,1,3,1,0]),(10491909,[2,1,1,3,1]),
  (10518601,[2,1,2]),(10747941,[0,1,3,3]),(10782721,[2,1]),(11042833,[1,0,1,1]),(11272195,[1,3,3,0]),
  (12583017,[0,1,3]),(12583461,[0,1,1,1,3]),(12588049,[3,2,3,2]),(12592131,[1,3,1,0]),(12595233,[0,1,3,2]),
  (12714051,[1,3,1]),(12746761,[3,1,0,1]),(12845585,[3,2,2,0]),(12877829,[3,2,3,3,3]),(12977153,[3,2,3,1,1]),
  (16778885,[0,1,2,1,1,0]),(16779811,[3]),(16785809,[2,1,3,0,1]),(16793897,[0,1,0]),(16834563,[3,1,1,1]),
  (16845841,[1,1,1,2,3]),(16876289,[2,1,0,1,1]),(16926725,[1,2,1,3,2]),(17310729,[1,1,1,0,1,0]),(17432737,[3,1,2,0,1]),
  (17826181,[2,3,3,2,1]),(17826569,[3,0,1,3,0]),(17836049,[1,1,0,1,1]),(17844227,[1,1,3,0]),(17850625,[3,1,2,3,3]),
  (17891843,[1,1,3]),(17957009,[1,2,3,2,1]),(18024449,[2,2,1,1,0]),(18415625,[2,2,3,3]),(18481157,[2,2,3,2,3,0]),
  (18874531,[2,0]),(18874673,[0,1,1,3]),(18877445,[1,2,1,1,0]),(18891785,[2,1,3,3]),(18892833,[2,3,0]),
  (18940169,[2,1,3,3,0]),(18972689,[2,1,3,0]),(19398789,[2,1,3,2]),(19431427,[1,3,0]),(19465217,[3,3,3,2,1]),
  (20971697,[0,1,1,3,0]),(20972163,[3,2]),(20980865,[1,3,3,2,1]),(20988933,[2,2,3,2,1,0]),(20996105,[2,3,0,1]),
  (21004805,[2,2,3,2,1]),(21069827,[1,0]),(21102633,[3,2,1,2]),(21151745,[3,2,1]),(21168145,[3,1,0,1,1]),
  (25166377,[0,1,3,0]),(25166597,[2,3,3,2,1,0]),(25169409,[1,2,3,3]),(25175057,[3,3,2,3,2]),(25176067,[3,1,3,1,0]),
  (25198865,[1,2,0,1,0]),(25329669,[1,0,1,1,1]),(25690147,[3,1,3,1]),(25731073,[0,1,3,0,1]),(25821193,[1,3,0,1])]

def align (x : ℕ) := chain ((paths.lookup x).getD [])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem aligned : catalog.all (fun w => normalized 0 w.1 (align w.1)) = true := by
  decide +kernel

theorem reduce_to_anchor (h : localBound 0 (row anchor))
    (p : P) (s : Row) (hp : p ∈ s) (hs : oval s) : localBound p s := by
  apply (shift p).transport
  rw [shift_ok]
  have h0 : 0 ∈ (shift p).push s := by
    have hh := ((shift p).mem_push p s).mpr hp
    rwa [shift_ok] at hh
  obtain ⟨w,hw,he,_⟩ := origin_catalog ((shift p).oval_push hs) h0
  rw [← he]
  apply (align w.1).transport
  obtain ⟨h1,h2⟩ := normalized_spec (List.all_eq_true.mp aligned w hw)
  rw [h1,h2]
  exact h


/-!
After normalizing a triple, consider its other paid points. A site
lists the two possible completions through a given point and oval.
The site certificate maps the oval to the anchor and pulls back both
possible pairs from the classification above.
-/

structure Site where
  q : P
  path : List ℕ
  pairs : Cat

def siteTest (x : ℕ) (s : Site) :=
  let e := chain s.path
  normalized s.q x e && roots.all (fun r =>
    s.pairs.any (fun t => imageTest e t.1 r.1 && imageTest e t.2 r.2))

theorem site_complete {s : Site} {x : ℕ} {b c : Row}
    (h : siteTest x s = true) (hT : Trip s.q (row x) b c) : PairIn s.pairs b c := by
  simp only [siteTest,Bool.and_eq_true] at h
  obtain ⟨h0,h1⟩ := normalized_spec h.1
  have hh := hT.relabel (chain s.path)
  rw [h0,h1] at hh
  obtain ⟨r,hr,he⟩ := origin_pair hh
  obtain ⟨t,ht,ht'⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 r hr)
  rw [Bool.and_eq_true] at ht'
  have ha := image_ok ht'.1
  have hb := image_ok ht'.2
  refine ⟨t,ht,?_⟩
  rcases he with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact Or.inl ⟨(chain s.path).push_inj (ha.trans hu),(chain s.path).push_inj (hb.trans hv)⟩
  · exact Or.inr ⟨(chain s.path).push_inj (ha.trans hu),(chain s.path).push_inj (hb.trans hv)⟩

def scheduleTest (x : ℕ) (D : List Site) :=
  D.all (siteTest x) && decide (∀ q : P, q ≠ 0 → x.testBit q.val = true →
    D.any (fun s => s.q == q) = true)

structure Event where
  q : P
  x : ℕ
  y : ℕ
  z : ℕ

def events (x : ℕ) (D : List Site) : List Event :=
  D.flatMap (fun s => s.pairs.map (fun w => ⟨s.q,x,w.1,w.2⟩))

def Occurs (R : Family) (v : Event) : Prop :=
  ∀ u : Row, (u = row v.x ∨ u = row v.y ∨ u = row v.z) ↔
    ∃ k, v.q ∈ R k ∧ u = R k

def Covered (R : Family) (k : K) (L : List Event) : Prop :=
  ∀ q ∈ (served R k).erase 0, ∃ v ∈ L, v.q = q ∧ Occurs R v

theorem occurs_of_supp {R : Family} {q : P} {x y z : ℕ} {a b c : K}
    (hs : supp R q = {a,b,c}) (ha : row x = R a) (hb : row y = R b) (hc : row z = R c) :
    Occurs R ⟨q,x,y,z⟩ := by
  intro u
  change (u = row x ∨ u = row y ∨ u = row z) ↔ ∃ k, q ∈ R k ∧ u = R k
  rw [ha,hb,hc]
  constructor
  · rintro (hu|hu|hu)
    · exact ⟨a,mem_supp.mp (by rw [hs]; simp),hu⟩
    · exact ⟨b,mem_supp.mp (by rw [hs]; simp),hu⟩
    · exact ⟨c,mem_supp.mp (by rw [hs]; simp),hu⟩
  · rintro ⟨k,hk,hku⟩
    have hh := mem_supp.mpr hk
    simp only [hs,mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inl hku
    · exact Or.inr (Or.inl hku)
    · exact Or.inr (Or.inr hku)

theorem covered_of_schedule {x : ℕ} {D : List Site} {R : Family} {a : K}
    (h : scheduleTest x D = true) (hR : regular R) (ha : R a = row x) :
    Covered R a (events x D) := by
  intro q hq
  obtain ⟨hn,hq⟩ := mem_erase.mp hq
  obtain ⟨hp,hm⟩ := mem_served.mp hq
  rw [scheduleTest,Bool.and_eq_true] at h
  have hidx : ∀ q : P, q ≠ 0 → x.testBit q.val = true →
      D.any (fun s => s.q == q) = true := of_decide_eq_true h.2
  obtain ⟨s,hs,hsq⟩ := List.any_eq_true.mp
    (hidx q hn (mem_row.mp (ha ▸ hm)))
  rw [beq_iff_eq] at hsq
  subst q
  have hm' := mem_supp.mpr hm
  have hcard : ((supp R s.q).erase a).card = 2 := by rw [card_erase_of_mem hm', hp.1]
  obtain ⟨b,c,_,he⟩ := Finset.card_eq_two.mp hcard
  have he' : supp R s.q = {a,b,c} := by rw [← he,insert_erase hm']
  have ht := trip_of_supp hR hp he'
  rw [ha] at ht
  obtain ⟨w,hw,hpair⟩ := site_complete (List.all_eq_true.mp h.1 s hs) ht
  refine ⟨⟨s.q,x,w.1,w.2⟩,List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,rfl,?_⟩
  rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact occurs_of_supp he' ha.symm h1 h2
  · have he'' : supp R s.q = {a,c,b} := by rw [he']; ext; simp [or_comm]
    exact occurs_of_supp he'' ha.symm h1 h2

def schedule8396899 : List Site := [
  ⟨1, [5,5,5,5,3,2,3], [(3309586,328070),(560146,17105538)]⟩,
  ⟨5, [4,4,4,4,1,1], [(3342496,299060),(593056,295480)]⟩,
  ⟨6, [4,4,4,4,5,5,5,5,1,2,3,2,1], [(167488,327884),(3703360,344148)]⟩,
  ⟨13, [4,4,4,5,5,3,2,3,1,1], [(2631700,320128),(1188884,340608)]⟩,
  ⟨23, [4,5,5,2,3,1,0,1], [(11012736,25460756),(9569920,12910612)]⟩]

def schedule199685 : List Site := [
  ⟨2, [5,5,5,2,1,0,1,0], [(8683684,4203270),(9457700,6816262)]⟩,
  ⟨10, [4,4,4,3,3,3,3,0], [(6034432,10495010),(4768896,9778)]⟩,
  ⟨11, [4,4,4,5,5,5,5,2,2,3,0], [(9181312,10794),(10012672,20982274)]⟩,
  ⟨16, [4,4,5,5,5,5,1,1,3,0], [(340608,8978722),(1171968,13172754)]⟩,
  ⟨17, [4,4,5,5,5,3,3,2,3,2], [(1454112,13238282),(188576,4850242)]⟩]

def schedule4489857 : List Site := [
  ⟨7, [4,4,4,4,5,5,5,2,2,1,0,1], [(10498240,593056),(20690,1248384)]⟩,
  ⟨9, [4,4,4,4,5,2,3,3,0], [(10503712,662080),(9778,16980480)]⟩,
  ⟨15, [4,4,1,3,0,1,0], [(10593280,39012),(115730,170304)]⟩,
  ⟨18, [4,4,5,5,2,2,3,2], [(10899456,265320),(405522,331040)]⟩,
  ⟨22, [4,5,5,5,2,1,3,1,0], [(6504464,5249120),(12787714,20974688)]⟩]

def schedule3735557 : List Site := [
  ⟨2, [5,5,5,1,3,0,1], [(164396,8391046),(299060,12593158)]⟩,
  ⟨16, [4,4,5,5,5,5,2,0,1,1], [(336402,12681504),(208906,8490240)]⟩,
  ⟨19, [4,4,5,2,1,2,3,1], [(657930,25723168),(792594,8970272)]⟩,
  ⟨20, [4,2,0], [(1454112,9455874),(1057336,9472320)]⟩,
  ⟨21, [4,5,5,5,5,0,1,1,2,3], [(2496768,10495010),(2099992,10526880)]⟩]

def schedule295697 : List Site := [
  ⟨4, [5,3,0], [(5234,2631700),(8392920,3801108)]⟩,
  ⟨8, [4,4,4,4,5,5,3,1,1,0], [(9437478,19407168),(1049996,667968)]⟩,
  ⟨9, [4,4,4,4,5,2,1,1,3], [(10486412,5771840),(2098726,602688)]⟩,
  ⟨15, [4,4,3,1,2,3,1], [(10526880,18386948),(2139146,1611840)]⟩,
  ⟨18, [4,4,5,5,2,2,3,1,1], [(1315850,2908224),(9703584,7086084)]⟩]

set_option maxHeartbeats 800000 in
theorem sites8396899 : scheduleTest 8396899 schedule8396899 = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem sites199685 : scheduleTest 199685 schedule199685 = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem sites4489857 : scheduleTest 4489857 schedule4489857 = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem sites3735557 : scheduleTest 3735557 schedule3735557 = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem sites295697 : scheduleTest 295697 schedule295697 = true := by decide +kernel



/-!
Two possible triples are compatible only if every oval of one which
passes through the other point is present in the other triple too.
-/

def sameMask (x y : ℕ) := pointList.all (fun i => x.testBit i.val == y.testBit i.val)

theorem same_iff_of_eq {x y : ℕ} (h : row x = row y) : sameMask x y = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply beq_iff_eq.mpr
  have he : x.testBit i.val = true ↔ y.testBit i.val = true := by
    rw [← mem_row,← mem_row,h]
  cases hx : x.testBit i.val <;> cases hy : y.testBit i.val <;> simp_all

def passes (x : ℕ) (v : Event) :=
  !x.testBit v.q.val || sameMask x v.x || sameMask x v.y || sameMask x v.z

def passesAll (u v : Event) := passes u.x v && passes u.y v && passes u.z v
def compatible (u v : Event) := passesAll u v && passesAll v u

theorem passes_of_occurs {R : Family} {u v : Event} (hu : Occurs R u) (hv : Occurs R v)
    {x : ℕ} (hx : row x = row u.x ∨ row x = row u.y ∨ row x = row u.z) :
    passes x v = true := by
  obtain ⟨k,_,he⟩ := (hu _).mp hx
  by_cases hm : x.testBit v.q.val = true
  · have hh := (hv _).mpr ⟨k,by rw [← he]; exact mem_row.mpr hm,he⟩
    rcases hh with hh | hh | hh <;> simp [passes,same_iff_of_eq hh]
  · simp [passes, hm]

theorem passes_all_of_occurs {R : Family} {u v : Event} (hu : Occurs R u) (hv : Occurs R v) :
    passesAll u v = true := by
  simp only [passesAll, Bool.and_eq_true]
  exact ⟨⟨passes_of_occurs hu hv (Or.inl rfl),passes_of_occurs hu hv (Or.inr (Or.inl rfl))⟩,
    passes_of_occurs hu hv (Or.inr (Or.inr rfl))⟩

theorem comp_of_occurs {R : Family} {u v : Event} (hu : Occurs R u) (hv : Occurs R v) :
    compatible u v = true := by
  rw [compatible,passes_all_of_occurs hu hv,passes_all_of_occurs hv hu]
  rfl

def centers (L : List Event) : Row := (L.map Event.q).toFinset
def mates (v : Event) (L : List Event) := L.filter (compatible v)
def cross (A B : List Event) :=
  A.all (fun v => decide ((centers (mates v B)).card ≤ 3) &&
    A.all (fun w => (v.q == w.q) || decide ((centers (mates w (mates v B))).card ≤ 1)))
def noTriangle (A B C : List Event) :=
  A.all (fun u => (mates u B).all (fun v => (mates v (mates u C)).isEmpty))

theorem Covered.restrict {R : Family} {k : K} {A : List Event} (h : Covered R k A)
    {v : Event} (hv : Occurs R v) : Covered R k (mates v A) := by
  intro q hq
  obtain ⟨w,hw,he,hr⟩ := h q hq
  exact ⟨w,List.mem_filter.mpr ⟨hw,comp_of_occurs hv hr⟩,he,hr⟩

theorem erase_bound (R : Family) (k : K) :
    load R k ≤ ((served R k).erase 0).card + 1 := by
  unfold load
  by_cases h : 0 ∈ served R k
  · rw [card_erase_of_mem h]; omega
  · rw [erase_eq_of_notMem h]; omega

theorem Covered.limit {R : Family} {k : K} {A : List Event} (h : Covered R k A) :
    load R k ≤ (centers A).card + 1 := by
  apply (erase_bound R k).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro q hq
  obtain ⟨w,hw,he,_⟩ := h q hq
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,he⟩)

theorem Covered.one {R : Family} {k : K} {A : List Event} (h : Covered R k A)
    (hk : 2 ≤ load R k) : ∃ v ∈ A, Occurs R v := by
  have he := erase_bound R k
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((served R k).erase 0).card by omega)
  obtain ⟨w,hw,_,hr⟩ := h q hq
  exact ⟨w,hw,hr⟩

theorem Covered.two {R : Family} {k : K} {A : List Event} (h : Covered R k A)
    (hk : 3 ≤ load R k) : ∃ v ∈ A, ∃ w ∈ A, v.q ≠ w.q ∧ Occurs R v ∧ Occurs R w := by
  have he := erase_bound R k
  obtain ⟨q,hq,r,hr,hne⟩ := one_lt_card.mp
    (show 1 < ((served R k).erase 0).card by omega)
  obtain ⟨v,hv,hv',hv''⟩ := h q hq
  obtain ⟨w,hw,hw',hw''⟩ := h r hr
  exact ⟨v,hv,w,hw,by rwa [hv',hw'],hv'',hw''⟩

theorem cross_limits {R : Family} {a b : K} {A B : List Event}
    (ha : Covered R a A) (hb : Covered R b B) (h : cross A B = true) :
    (2 ≤ load R a → load R b ≤ 4) ∧ (3 ≤ load R a → load R b ≤ 2) := by
  simp only [cross,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq] at h
  constructor
  · intro hn
    obtain ⟨v,hv,hv'⟩ := ha.one hn
    have hl := (hb.restrict hv').limit
    have ht := (h v hv).1
    omega
  · intro hn
    obtain ⟨v,hv,w,hw,hneq,hv',hw'⟩ := ha.two hn
    have hl := ((hb.restrict hv').restrict hw').limit
    have ht := ((h v hv).2 w hw).resolve_left hneq
    omega

theorem tri_limit {R : Family} {a b c : K} {A B C : List Event}
    (ha : Covered R a A) (hb : Covered R b B) (hc : Covered R c C)
    (h : noTriangle A B C = true) :
    load R a ≤ 1 ∨ load R b ≤ 1 ∨ load R c ≤ 1 := by
  by_contra! hne
  obtain ⟨u,hu,hu'⟩ := ha.one (by omega)
  obtain ⟨v,hv,hv'⟩ := (hb.restrict hu').one (by omega)
  have he := List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv
  have hnil : mates v (mates u C) = [] := by simpa using he
  obtain ⟨w,hw,_⟩ := ((hc.restrict hu').restrict hv').one (by omega)
  rw [hnil] at hw
  exact List.not_mem_nil hw


/-!
Sharing a second point with one oval leaves at most three other centers
on each of the others. Sharing two leaves at most one. A joint choice
on all three would be a triangle, so at least one oval pays four units.
-/

theorem payment (d e : ℕ) (h : (2 ≤ d → e ≤ 4) ∧ (3 ≤ d → e ≤ 2))
    (h' : (2 ≤ e → d ≤ 4) ∧ (3 ≤ e → d ≤ 2)) : 3 ≤ rate d + rate e := by
  unfold rate
  split_ifs <;> omega

def small (A B C : List Event) :=
  noTriangle A B C && cross A B && cross B A && cross A C &&
    cross C A && cross B C && cross C B

theorem sufficient {R : Family} {a b c : K} {A B C : List Event}
    (ha : Covered R a A) (hb : Covered R b B) (hc : Covered R c C)
    (h : small A B C = true) : enough R a b c := by
  simp only [small,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨ht,hab⟩,hba⟩,hac⟩,hca⟩,hbc⟩,hcb⟩ := h
  have fab := payment _ _ (cross_limits ha hb hab) (cross_limits hb ha hba)
  have fac := payment _ _ (cross_limits ha hc hac) (cross_limits hc ha hca)
  have fbc := payment _ _ (cross_limits hb hc hbc) (cross_limits hc hb hcb)
  have low (d : ℕ) (hd : d ≤ 1) : rate d = 4 := by simp [rate,hd]
  unfold enough
  rcases tri_limit ha hb hc ht with hl | hl | hl
  · have := low _ hl; omega
  · have := low _ hl; omega
  · have := low _ hl; omega

set_option maxHeartbeats 800000 in
theorem first_small : small (events 8396899 schedule8396899) (events 199685 schedule199685)
    (events 4489857 schedule4489857) = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem second_small : small (events 8396899 schedule8396899) (events 3735557 schedule3735557)
    (events 295697 schedule295697) = true := by decide +kernel

theorem enough_swap {R : Family} {a b c : K} (h : enough R a c b) : enough R a b c := by
  unfold enough at *
  omega

theorem anchor_bound : localBound 0 (row anchor) := by
  intro R hR hp a b c hs ha
  have ht := trip_of_supp hR hp hs
  rw [ha] at ht
  have ca := covered_of_schedule sites8396899 hR ha
  obtain ⟨w,hw,hpair⟩ := origin_pair ht
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · rcases hpair with ⟨hb,hc⟩ | ⟨hc,hb⟩
    · exact sufficient ca (covered_of_schedule sites199685 hR hb.symm)
        (covered_of_schedule sites4489857 hR hc.symm) first_small
    · exact enough_swap (sufficient ca (covered_of_schedule sites199685 hR hc.symm)
        (covered_of_schedule sites4489857 hR hb.symm) first_small)
  · rcases hpair with ⟨hb,hc⟩ | ⟨hc,hb⟩
    · exact sufficient ca (covered_of_schedule sites3735557 hR hb.symm)
        (covered_of_schedule sites295697 hR hc.symm) second_small
    · exact enough_swap (sufficient ca (covered_of_schedule sites3735557 hR hc.symm)
        (covered_of_schedule sites295697 hR hb.symm) second_small)



theorem six_full {R : Family} (hR : regular R) : (goods R).card ≤ 6 :=
  count_bound R hR (reduce_to_anchor anchor_bound)

def deg (R : Family) (p : P) := (supp R p).card

theorem normalize (s : Row) (hs : oval s) (p : P) (hp : p ∈ s) :
    ∃ e : Rename, e.pt p = 0 ∧ e.push s = row anchor := by
  have h0 : 0 ∈ (shift p).push s := by
    have hh := ((shift p).mem_push p s).mpr hp
    rwa [shift_ok] at hh
  obtain ⟨w,hw,he,_⟩ := origin_catalog ((shift p).oval_push hs) h0
  obtain ⟨h1,h2⟩ := normalized_spec (List.all_eq_true.mp aligned w hw)
  refine ⟨follow (shift p) (align w.1), ?_, ?_⟩
  · change (align w.1).pt ((shift p).pt p) = 0
    rw [shift_ok,h1]
  · have hh : (follow (shift p) (align w.1)).push s =
        (align w.1).push ((shift p).push s) := by
      ext q
      obtain ⟨q,rfl⟩ := (follow (shift p) (align w.1)).pt.surjective q
      rw [Rename.mem_push]
      change q ∈ s ↔ (align w.1).pt ((shift p).pt q) ∈ (align w.1).push ((shift p).push s)
      rw [Rename.mem_push,Rename.mem_push]
    rw [hh,← he,h2]

theorem Rename.deg_act (e : Rename) (R : Family) (p : P) :
    deg (e.act R) (e.pt p) = deg R p := by rw [deg,deg,e.supp_act]

theorem incidence_sum (R : Family) (D : Row) :
    (∑ p ∈ D, deg R p) = ∑ k : K, #(D ∩ R k) := by
  calc
    _ = ∑ p ∈ D, ∑ k ∈ supp R p, (1 : ℕ) := by simp [deg]
    _ = ∑ k : K, ∑ p ∈ D, if p ∈ R k then (1 : ℕ) else 0 := by
      simp only [supp,sum_filter]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter]
      have hh : D.filter (fun p => p ∈ R k) = D ∩ R k := by ext; simp
      simp [hh]

theorem degree_sum {R : Family} (hR : regular R) : ∑ p : P, deg R p = 72 := by
  rw [incidence_sum]
  simp [fun k => (hR k).1, K]



/-!
Any set of at least six points can be relabeled to contain 0,1,5.
After fixing 0 and 1 we have a point off their line. The words below
are checked in the same generators as the oval normalization.
-/

def toOne (p : P) := chain (([
  [],[],[2,1,3,2],[0,1,0],
  [0,1,1,0],[0],[1,1,2],[0,1,2],
  [3,3,0],[3,0],[1,1,1,0],[1,2],
  [1,3,2],[2,0,1,0],[2,3,0],[1,0],
  [2,2],[3,1,0],[3,2,2],[1,3,0],
  [1,1,0],[2],[3,2],[3,3,2],
  [1,1,3,0]] : List (List ℕ)).getD p.val [])

def toFive (p : P) := chain (([
  [],[],[],[],
  [],[],[3,3,3,3],[3,3,3],
  [3,3],[3],[1,1,1],[1,3,1,1],
  [1,1,3,1],[3,1,1,1],[1,1,1,3],[1],
  [3,1,3],[3,1],[1,3,3],[1,3],
  [1,1],[3,1,1],[1,3,1],[3,1,3,1],
  [1,1,3]] : List (List ℕ)).getD p.val [])

theorem toOne_spec : ∀ p : P, p ≠ 0 → (toOne p).pt 0 = 0 ∧ (toOne p).pt p = 1 := by
  decide +kernel

theorem toFive_spec : ∀ p : P, p ∉ ({0,1,2,3,4} : Row) →
    (toFive p).pt 0 = 0 ∧ (toFive p).pt 1 = 1 ∧ (toFive p).pt p = 5 := by
  decide +kernel

theorem normalize_three {s : Row} (h : 6 ≤ s.card) :
    ∃ e : Rename, (0 : P) ∈ e.push s ∧ (1 : P) ∈ e.push s ∧ (5 : P) ∈ e.push s := by
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  let t := (shift p).pt q
  have ht : t ≠ 0 := by
    intro ht0
    exact hpq ((shift p).pt.injective ((shift_ok p).trans ht0.symm))
  let e := follow (shift p) (toOne t)
  have he0 : e.pt p = 0 := by
    change (toOne t).pt ((shift p).pt p) = 0
    rw [shift_ok,(toOne_spec t ht).1]
  have he1 : e.pt q = 1 := (toOne_spec t ht).2
  have hoff : ∃ r ∈ e.push s, r ∉ ({0,1,2,3,4} : Row) := by
    by_contra! hno
    have hs : e.push s ⊆ ({0,1,2,3,4} : Row) := fun _ h' => hno _ h'
    have hc := card_le_card hs
    rw [Rename.push,card_map] at hc
    have hv : ({0,1,2,3,4} : Row).card = 5 := by decide
    omega
  obtain ⟨r,hr,hf⟩ := hoff
  obtain ⟨hf0,hf1,hf5⟩ := toFive_spec r hf
  obtain ⟨u,hu,heu⟩ := mem_map.mp hr
  change e.pt u = r at heu
  let f := follow e (toFive r)
  have h0 : f.pt p = 0 := by
    change (toFive r).pt (e.pt p) = 0
    rw [he0,hf0]
  have h1 : f.pt q = 1 := by
    change (toFive r).pt (e.pt q) = 1
    rw [he1,hf1]
  have h5 : f.pt u = 5 := by
    change (toFive r).pt (e.pt u) = 5
    rw [heu,hf5]
  refine ⟨f,?_,?_,?_⟩
  · rw [← h0,f.mem_push]; exact hp
  · rw [← h1,f.mem_push]; exact hq
  · rw [← h5,f.mem_push]; exact hu

def triCols : List J := [2,3,4,7,8,12,14,18,19,22,23,24,27,28,29]
def colCode (j : J) : ℕ := ([32472030,31389629,29224827,24895223,16236015,16510910,31973245,31407867,29293047,25032655,25083774,16644861,32241147,30928855,29319087,28833534,25128445,16703451,32358327,31193967,31317502,29081565,24640443,16742263,32435951,33554400,33553439,33522687,32538623,1048575] : List ℕ).getD j.val 0

theorem triCols_full : ∀ j : J, free 0 j → free 1 j → free 5 j → j ∈ triCols := by
  decide +kernel

theorem colCode_spec : ∀ i : P, ∀ j : J, free i j → (colCode j).testBit i.val = true := by
  decide +kernel

def listCard (x : ℕ) := (pointList.filter (fun i => x.testBit i.val)).length

theorem row_le_list (x : ℕ) : (row x).card ≤ listCard x := by
  let L := pointList.filter (fun i => x.testBit i.val)
  have he : row x ⊆ L.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨pointList_full p,mem_row.mp hp⟩)
  exact (card_le_card he).trans (List.toFinset_card_le L)

def areaSweep (limit : ℕ) : List J → ℕ → ℕ → Bool
  | _, 0, x => decide (listCard x ≤ limit)
  | [], _+1, _ => true
  | j :: js, n+1, x =>
    areaSweep limit js (n+1) x && areaSweep limit js n (x &&& colCode j)
termination_by structural js => js

theorem areaSweep_sound (s : Row) (limit : ℕ) (js : List J) (n x : ℕ)
    (D : Finset J) (hD : D ⊆ cols s) (hc : D.card = n) (hl : ∀ j ∈ D, j ∈ js)
    (hx : s ⊆ row x) (h : areaSweep limit js n x = true) : s.card ≤ limit := by
  induction js generalizing n x D with
  | nil =>
    have he : D = ∅ := by
      ext j
      simp only [notMem_empty,iff_false]
      intro hj
      exact List.not_mem_nil (hl _ hj)
    have hz : n = 0 := by rw [he,card_empty] at hc; exact hc.symm
    rw [hz] at h
    simp only [areaSweep,decide_eq_true_eq] at h
    exact (card_le_card hx).trans ((row_le_list x).trans h)
  | cons j js ih =>
    cases n with
    | zero =>
      simp only [areaSweep,decide_eq_true_eq] at h
      exact (card_le_card hx).trans ((row_le_list x).trans h)
    | succ n =>
      simp only [areaSweep,Bool.and_eq_true] at h
      by_cases hj : j ∈ D
      · refine ih n _ (D.erase j) ((erase_subset _ _).trans hD)
          (by rw [card_erase_of_mem hj,hc]; omega) ?_ ?_ h.2
        · intro l hmem
          obtain ⟨hne,hl'⟩ := mem_erase.mp hmem
          exact (List.mem_cons.mp (hl _ hl')).resolve_left hne
        · intro i hi
          rw [mem_row,Nat.testBit_and,Bool.and_eq_true]
          exact ⟨mem_row.mp (hx hi),colCode_spec i j (mem_cols.mp (hD hj) i hi)⟩
      · refine ih _ _ _ hD hc ?_ hx h.1
        intro l hmem
        exact (List.mem_cons.mp (hl l hmem)).resolve_left (by rintro rfl; exact hj hmem)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem no96 : areaSweep 8 triCols 6 33554431 = true := by decide +kernel
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem no87 : areaSweep 7 triCols 7 33554431 = true := by decide +kernel
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem no78 : areaSweep 6 triCols 8 33554431 = true := by decide +kernel

theorem mid_limit {s : Row} (hs : 6 ≤ s.card) (n l : ℕ)
    (h : areaSweep l triCols n 33554431 = true) (hn : n ≤ (cols s).card) : s.card ≤ l := by
  obtain ⟨e,h0,h1,h5⟩ := normalize_three hs
  have hw : n ≤ (cols (e.push s)).card := by rw [e.cols_push,card_map]; exact hn
  obtain ⟨D,_,hD,hc⟩ := exists_subsuperset_card_eq
    (empty_subset _) (by simp : (∅ : Finset J).card ≤ n) hw
  have ht : ∀ i : P, i ∈ row 33554431 := by decide +kernel
  have hrow : (e.push s).card ≤ l := by
    refine areaSweep_sound _ _ _ _ _ D hD hc ?_ (fun i _ => ht i) h
    intro j hj
    have hh := mem_cols.mp (hD hj)
    exact triCols_full j (hh 0 h0) (hh 1 h1) (hh 5 h5)
  rwa [Rename.push,card_map] at hrow


def onLine (j : J) := (univ : Row).filter (fun p => ¬free p j)
def blocked (D : Finset J) := D.biUnion onLine

theorem on_five : ∀ j : J, (onLine j).card = 5 := by decide +kernel
theorem on_pair : ∀ j k : J, j ≠ k → (onLine j ∩ onLine k).card ≤ 1 := by decide +kernel

theorem blocked_bound (D : Finset J) : 11*D.card ≤ 2*(blocked D).card + D.card^2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    have he : blocked D ∩ onLine j = D.biUnion (fun k => onLine k ∩ onLine j) := by
      ext p
      simp only [blocked,mem_inter,mem_biUnion]
      aesop
    have ht : (blocked D ∩ onLine j).card ≤ D.card := by
      rw [he]
      calc
        _ ≤ ∑ k ∈ D, (onLine k ∩ onLine j).card := card_biUnion_le
        _ ≤ ∑ _k ∈ D, 1 := by
          apply sum_le_sum
          intro k hk
          exact on_pair k j (by rintro rfl; exact hj hk)
        _ = _ := by simp
    have hu := card_union_add_card_inter (blocked D) (onLine j)
    rw [on_five] at hu
    have hi : blocked (insert j D) = blocked D ∪ onLine j := by
      simp only [blocked,biUnion_insert,union_comm]
    rw [hi,card_insert_of_notMem hj]
    nlinarith

theorem tall_limit (s : Row) (n : ℕ) (hn : n ≤ (cols s).card) :
    11*n + 2*s.card ≤ 50 + n^2 := by
  obtain ⟨D,_,hD,hc⟩ := exists_subsuperset_card_eq
    (empty_subset _) (by simp : (∅ : Finset J).card ≤ n) hn
  have hs : blocked D ⊆ (univ : Row) \ s := by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_filter.mp hp).2 (mem_cols.mp (hD hj) p hh)⟩
  have hb := blocked_bound D
  have hl := card_le_card hs
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hl
  have h25 : Fintype.card P = 25 := by decide
  have ht := card_le_univ s
  rw [hc] at hb
  omega

theorem tall_width (s : Row) :
    (14 ≤ s.card → (cols s).card ≤ 2) ∧ (12 ≤ s.card → (cols s).card ≤ 3) ∧
    (11 ≤ s.card → (cols s).card ≤ 4) := by
  have h3 := tall_limit s 3
  have h4 := tall_limit s 4
  have h5 := tall_limit s 5
  omega

theorem large_oval (s : Row) (ha : 51 ≤ s.card * (cols s).card) : oval s := by
  by_cases hs : s.card ≤ 6
  · have hb := excess_mono ∅ s (empty_subset s)
    have hm : touched s = univ \ cols s := by ext j; simp [touched]
    rw [hm,card_sdiff_of_subset (subset_univ _),card_univ] at hb
    have h30 : Fintype.card J = 30 := by decide
    rw [h30] at hb
    have hd := card_le_univ (cols s)
    rw [h30] at hd
    have ht : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨
        s.card = 5 ∨ s.card = 6 := by omega
    unfold oval
    simp only [card_empty] at hb
    rcases ht with hh|hh|hh|hh|hh|hh|hh <;> rw [hh] at hb ha ⊢ <;> omega
  · have h6 : 6 ≤ s.card := by omega
    have h96 := mid_limit h6 6 8 no96
    have h87 := mid_limit h6 7 7 no87
    have h78 := mid_limit h6 8 6 no78
    have ht := tall_width s
    have h25 := card_le_univ s
    have hP : Fintype.card P = 25 := by decide
    have bounds : (s.card ≤ 7 ∧ (cols s).card ≤ 7) ∨
        (s.card ≤ 8 ∧ (cols s).card ≤ 6) ∨ (s.card ≤ 10 ∧ (cols s).card ≤ 5) ∨
        (s.card ≤ 11 ∧ (cols s).card ≤ 4) ∨ (s.card ≤ 13 ∧ (cols s).card ≤ 3) ∨
        (s.card ≤ 25 ∧ (cols s).card ≤ 2) := by omega
    rcases bounds with h|h|h|h|h|h <;> have he := Nat.mul_le_mul h.1 h.2 <;> omega


/-!
Degree two forces a deficit in at least seven columns. In a proposed
completion both extra sets must therefore contain every point of
degree two. Counting the ordinary degrees and the fully covered
degree-three points yields a combined extra height of at least 22.
-/

theorem catalog_overlap : ∀ w ∈ catalog, (cols (row anchor) ∩ avoid w.2).Nonempty := by
  decide +kernel

theorem overlap {s t : Row} (hs : oval s) (ht : oval t)
    {p : P} (hp : p ∈ s) (hq : p ∈ t) : (cols s ∩ cols t).Nonempty := by
  obtain ⟨e,he,he'⟩ := normalize s hs p hp
  have hh : 0 ∈ e.push t := by rw [← he,e.mem_push]; exact hq
  obtain ⟨w,hw,_,hw'⟩ := origin_catalog (e.oval_push ht) hh
  have h0 := catalog_overlap w hw
  rw [← he',hw'] at h0
  obtain ⟨l,hl⟩ := h0
  obtain ⟨l,rfl⟩ := e.ln.surjective l
  exact ⟨l,by rwa [mem_inter,e.mem_col,e.mem_col,← mem_inter] at hl⟩

def given (R : Family) (p : P) := (supp R p).biUnion (fun k => cols (R k))
def deficit (R : Family) (p : P) := ((univ : Finset J) \ lines p) \ given R p
def low (R : Family) := (univ : Row).filter (fun p => deg R p = 2)
def Completion (R : Family) (A B : Row) : Prop :=
  ∀ p j, free p j → (∃ i, p ∈ R i ∧ j ∈ cols (R i)) ∨
    p ∈ A ∧ j ∈ cols A ∨ p ∈ B ∧ j ∈ cols B

@[simp] theorem mem_low {R : Family} {p : P} : p ∈ low R ↔ deg R p = 2 := by simp [low]

@[simp] theorem mem_deficit {R : Family} {p : P} {j : J} :
    j ∈ deficit R p ↔ free p j ∧ ∀ k, p ∈ R k → j ∉ cols (R k) := by
  simp [deficit,given]

theorem given_deficit (R : Family) (p : P) :
    (given R p).card + (deficit R p).card = 24 := by
  have hs : given R p ⊆ (univ : Finset J) \ lines p := by
    intro j hj
    obtain ⟨k,hk,hj⟩ := mem_biUnion.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun hh => mem_lines.mp hh
      (mem_cols.mp hj p (mem_supp.mp hk))⟩
  have hh := card_le_card hs
  unfold deficit
  rw [card_sdiff_of_subset hs]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,six] at hh ⊢
  have : Fintype.card J = 30 := by decide
  omega

theorem given_bound {R : Family} (hR : regular R) (p : P) :
    (given R p).card ≤ deg R p * 9 := by
  calc
    _ ≤ ∑ k ∈ supp R p, (cols (R k)).card := card_biUnion_le
    _ = _ := by simp [fun k => (hR k).2, deg]

theorem two_given {R : Family} {p : P} {a b : K} (hs : supp R p = {a,b}) :
    given R p = cols (R a) ∪ cols (R b) := by
  simp only [given,hs,biUnion_insert,singleton_biUnion]

theorem two_miss {R : Family} (hR : regular R) {p : P} (hd : deg R p = 2) :
    7 ≤ (deficit R p).card := by
  obtain ⟨a,b,_,he⟩ := Finset.card_eq_two.mp hd
  have ha : p ∈ R a := mem_supp.mp (by rw [he]; simp)
  have hb : p ∈ R b := mem_supp.mp (by rw [he]; simp)
  have hi := card_pos.mpr (overlap (hR a) (hR b) ha hb)
  have hu := card_union_add_card_inter (cols (R a)) (cols (R b))
  rw [(hR a).2,(hR b).2] at hu
  have hh := given_deficit R p
  rw [two_given he] at hh
  omega

theorem Completion.sides {R : Family} {A B : Row} (h : Completion R A B)
    {p : P} {j : J} (hj : j ∈ deficit R p) :
    p ∈ A ∧ j ∈ cols A ∨ p ∈ B ∧ j ∈ cols B := by
  obtain ⟨hf,hn⟩ := mem_deficit.mp hj
  apply (h p j hf).resolve_left
  rintro ⟨k,hk,hk'⟩
  exact hn k hk hk'

theorem Completion.bound {R : Family} {A B : Row} (h : Completion R A B) (p : P) :
    deficit R p ⊆ cols A ∪ cols B := by
  intro j hj
  rcases h.sides hj with h' | h'
  · exact mem_union_left _ h'.2
  · exact mem_union_right _ h'.2

theorem sum_indicator (s : Row) :
    (∑ p : P, if p ∈ s then (1 : ℕ) else 0) = s.card := by
  rw [← sum_filter]
  have he : univ.filter (fun p => p ∈ s) = s := by ext; simp
  simp [he]

structure Restricted (R : Family) (G : Finset J) : Prop where
  reg : regular R
  narrow : G.card ≤ 8
  outside : ∀ p, deficit R p ⊆ G
  avoidLow : ∀ p ∈ low R, ∀ j ∈ G, free p j

theorem width_six {s : Row} (hs : 8 ≤ s.card) (ha : s.card * (cols s).card ≤ 50) :
    (cols s).card ≤ 6 := by
  by_contra! h
  have := Nat.mul_le_mul hs (show 7 ≤ (cols s).card by omega)
  omega

theorem restrict_cover {R : Family} {A B : Row} (hR : regular R) (h : Completion R A B)
    (h8 : 8 ≤ A.card) (hab : A.card ≤ B.card)
    (ha : A.card * (cols A).card ≤ 50) (hb : B.card * (cols B).card ≤ 50) :
    Restricted R (cols A ∪ cols B) := by
  have hwa := width_six h8 ha
  have hwb := width_six (h8.trans hab) hb
  have hlow (p : P) (hp : deg R p = 2) : p ∈ A ∧ p ∈ B := by
    have hm := two_miss hR hp
    constructor
    · by_contra hno
      have hh : deficit R p ⊆ cols B :=
        fun _ hj => ((h.sides hj).resolve_left (fun hn => hno hn.1)).2
      have := card_le_card hh
      omega
    · by_contra hno
      have hh : deficit R p ⊆ cols A :=
        fun _ hj => ((h.sides hj).resolve_right (fun hn => hno hn.1)).2
      have := card_le_card hh
      omega
  have hmin (p : P) : 2 ≤ deg R p := by
    have hl := (card_le_card (h.bound p)).trans (card_union_le _ _)
    have hg := given_bound hR p
    have hd := given_deficit R p
    omega
  have hsize : 22 ≤ A.card + B.card := by
    have hh : (∑ _p : P, (4 : ℕ)) ≤ ∑ p : P, (deg R p +
        (if p ∈ goods R then 1 else 0) + (if p ∈ A then 1 else 0) + if p ∈ B then 1 else 0) := by
      apply sum_le_sum
      intro p _
      have h2 := hmin p
      by_cases hp : deg R p = 2
      · obtain ⟨hpa,hpb⟩ := hlow p hp
        rw [ite_eq_left hpa,ite_eq_left hpb]
        omega
      by_cases hm : p ∈ A
      · rw [ite_eq_left hm]; omega
      by_cases hn : p ∈ B
      · rw [ite_eq_left hn]; omega
      by_cases h3 : deg R p = 3
      · have hg : p ∈ goods R := by
          refine mem_goods.mpr ⟨h3,?_⟩
          intro j hj
          exact (h p j hj).resolve_right (by rintro (h'|h'); exact hm h'.1; exact hn h'.1)
        rw [ite_eq_left hg]; omega
      · omega
    simp only [sum_add_distrib,degree_sum hR,sum_indicator] at hh
    have hl := six_full hR
    simp [P] at hh
    omega
  refine ⟨hR,?_,h.bound,?_⟩
  · apply (card_union_le _ _).trans
    have ht := tall_width B
    have ht' := tall_width A
    have h9 : 9 ≤ A.card → (cols A).card ≤ 5 := by
      intro h9
      by_contra! hw
      have := Nat.mul_le_mul h9 (show 6 ≤ (cols A).card by omega)
      omega
    omega
  · intro p hp j hj
    obtain ⟨h1,h2⟩ := hlow p (mem_low.mp hp)
    rcases mem_union.mp hj with hj | hj
    · exact mem_cols.mp hj p h1
    · exact mem_cols.mp hj p h2


theorem Restricted.relabel {R : Family} {G : Finset J} (h : Restricted R G) (e : Rename) :
    Restricted (e.act R) (G.map e.ln.toEmbedding) := by
  refine ⟨e.regular_act h.reg,by rw [card_map]; exact h.narrow,?_,?_⟩
  · intro p j hj
    obtain ⟨p,rfl⟩ := e.pt.surjective p
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    apply (Finset.mem_map' e.ln.toEmbedding).mpr
    apply h.outside p
    simp only [mem_deficit,Rename.act,e.geom,e.mem_push,e.mem_col] at hj ⊢
    exact hj
  · intro p hp j hj
    obtain ⟨p,rfl⟩ := e.pt.surjective p
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    rw [mem_low,e.deg_act] at hp
    exact (e.geom p j).mpr (h.avoidLow p (mem_low.mpr hp) j
      ((Finset.mem_map' e.ln.toEmbedding).mp hj))

theorem Restricted.minimum {R : Family} {G : Finset J} (h : Restricted R G) (p : P) :
    2 ≤ deg R p := by
  have hc := (card_le_card (h.outside p)).trans h.narrow
  have hd := given_deficit R p
  have hg := given_bound h.reg p
  omega

theorem Restricted.has_low {R : Family} {G : Finset J} (h : Restricted R G) :
    (low R).Nonempty := by
  by_contra hn
  have hh : (∑ _p : P, (3 : ℕ)) ≤ ∑ p : P, deg R p := by
    apply sum_le_sum
    intro p _
    have hl := h.minimum p
    by_contra! hno
    exact hn ⟨p,mem_low.mpr (by omega)⟩
  rw [degree_sum h.reg] at hh
  simp [P] at hh

theorem Restricted.slot_limit {R : Family} {G : Finset J} (h : Restricted R G)
    {p : P} (hp : p ∈ low R) {k : K} (hk : p ∈ R k) : (G ∩ cols (R k)).card ≤ 1 := by
  have hd : Disjoint (deficit R p) (G ∩ cols (R k)) := by
    apply disjoint_left.mpr
    intro j hj hj'
    exact (mem_deficit.mp hj).2 k hk (mem_inter.mp hj').2
  have hs : deficit R p ∪ (G ∩ cols (R k)) ⊆ G :=
    union_subset (h.outside p) inter_subset_left
  have hl := (card_le_card hs).trans h.narrow
  rw [card_union_of_disjoint hd] at hl
  have hm := two_miss h.reg (mem_low.mp hp)
  omega

def contributes (R : Family) (r : P) (j : J) (p : P) : Prop :=
  ∃ k, r ∈ R k ∧ j ∉ cols (R k) ∧ p ∈ R k ∧ ∀ q ∈ low R, q ∈ R k → q = p

theorem Restricted.no_cost {R : Family} {G : Finset J} (h : Restricted R G)
    {r : P} {j : J} (hf : free r j) (hn : j ∉ G)
    (hall : ∀ p ∈ low R, contributes R r j p) : False := by
  let L := (supp R r).filter (fun k => j ∉ cols (R k) ∧ (low R ∩ R k).card ≤ 1)
  have hlo : low R ⊆ L.biUnion (fun k => low R ∩ R k) := by
    intro p hp
    obtain ⟨k,hr,hj,hpk,hu⟩ := hall p hp
    have hc : low R ∩ R k ⊆ {p} := by
      intro q hq
      obtain ⟨ha,hb⟩ := mem_inter.mp hq
      exact mem_singleton.mpr (hu q ha hb)
    have hl : k ∈ L := mem_filter.mpr ⟨mem_supp.mpr hr,hj,by
      have := card_le_card hc
      simpa only [card_singleton] using this⟩
    exact mem_biUnion.mpr ⟨k,hl,mem_inter.mpr ⟨hp,hpk⟩⟩
  have hcnt : (low R).card ≤ L.card := by
    calc
      _ ≤ _ := card_le_card hlo
      _ ≤ ∑ k ∈ L, (low R ∩ R k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ L, 1 := sum_le_sum (fun _ hk => (mem_filter.mp hk).2.2)
      _ = _ := by simp
  have hex : ∃ k, r ∈ R k ∧ j ∈ cols (R k) := by
    by_contra! hno
    exact hn (h.outside r (mem_deficit.mpr ⟨hf,hno⟩))
  obtain ⟨k,hk,hkj⟩ := hex
  have hk' : k ∉ L := fun hh => (mem_filter.mp hh).2.1 hkj
  have hL : insert k L ⊆ supp R r := insert_subset (mem_supp.mpr hk) (filter_subset _ _)
  have hdeg : (low R).card + 1 ≤ deg R r := by
    have hh := card_le_card hL
    rw [card_insert_of_notMem hk'] at hh
    unfold deg
    omega
  have hsum : (∑ p : P, (3 + if p = r then (low R).card else 0)) ≤
      ∑ p : P, (deg R p + (if p ∈ low R then 1 else 0) + if p = r then 2 else 0) := by
    apply sum_le_sum
    intro p _
    have hm := h.minimum p
    by_cases he : p = r
    · subst p
      simp only [ite_true]
      omega
    · rw [ite_eq_right he,ite_eq_right he]
      by_cases hl : p ∈ low R
      · rw [ite_eq_left hl]; omega
      · have : deg R p ≠ 2 := fun hh => hl (mem_low.mpr hh)
        omega
  have hsingle (z : ℕ) : (∑ p : P, if p = r then z else 0) = z := by
    rw [← sum_filter]
    have he : univ.filter (fun p => p = r) = ({r} : Row) := by ext; simp
    rw [he,sum_singleton]
  simp only [sum_add_distrib,degree_sum h.reg,sum_indicator,hsingle] at hsum
  simp [P] at hsum
  omega


/-!
After normalization choose a point of degree two as the origin and
one of its two ovals as the anchor. The other oval fixes at least
seven of the at most eight exceptional columns. We keep all possible
masks, including redundant masks.

For each such mask the certificate singles out a free cell off the
exceptional columns. For every candidate pair through a low point,
one of the two ovals contains the distinguished row but misses the
cell, and that oval contains no other low point.
-/

def bucket : ℕ → Cat
  | 0 => [
  (12714051,913690479),(4272131,993258863),(3145925,668923111),(557701,383514101),(3735557,861844983),
  (5513,266186221),(16845841,1004199731),(4342801,998035381),(75073,526306795),(6438,266582767),
  (25428102,921378558),(8544262,980901598),(6291850,666758606),(11026,263969754),(9454610,728588251),
  (70818,535506791),(150146,515743702),(12876,265777662),(12583700,662429596),(1188884,996039645),
  (141636,534174446),(283272,532493820),(5899280,998046549),(17846432,766459637),(176416,498592493),
  (2402336,1018950379),(206016,501108591),(352832,494884346),(2266176,1037921191),(4804672,1030219254),
  (412032,498900734),(4532352,1035655022),(9064704,1031122684),(5645312,964615021),(6592512,968487855),
  (11290624,956151546),(13185024,963897214)]
  | 1 => [
  (675843,460697335),(393385,381599597),(202761,462929711),(581641,452453881),(10486097,660467387),
  (8390417,794419129),(21168145,868142903),(72225,531871543),(8391046,803970766),(12648710,929292238),
  (174086,452451023),(2371590,997947630),(393866,381501310),(18907186,935029491),(18834,263053022),
  (21037202,934006646),(6476,264764334),(2631700,1004204766),(12683268,1004787599),(590040,399435646),
  (25231448,936341306),(346136,464451514),(6029336,871166845),(542088,535604701),(3704848,1004401363),
  (307360,498824941),(9703584,1039087213),(331040,501923755),(567840,485749723),(6326816,1018950551),
  (19202816,901496250),(10687488,962539439)]
  | 2 => [
  (295299,398056687),(328451,389783035),(104453,466876327),(16926725,989241015),(9961993,936753017),
  (12746761,854978477),(3665,266198835),(9437777,660461435),(17432737,922660469),(786770,393083642),
  (405522,457144958),(3163650,796736979),(16782092,802666940),(25297420,920076220),(17056780,988691901),
  (348172,468661694),(4743180,989263324),(1147076,936334823),(16941636,920083383),(12952,262109052),
  (25366536,1003958078),(18352224,1038547571),(17961504,1035418485),(614720,494333434),(19407168,1038018810),
  (662080,500562806),(792320,494516733),(3671808,1029552603),(21374976,952032126)]
  | 3 => [
  (6291557,645855143),(10437,249485039),(1057093,794221807),(4211269,779605431),(410629,444506045),
  (25821193,852995965),(655569,400354935),(184337,465432245),(272545,515569263),(4335626,985135950),
  (25166034,669994622),(8405330,795725562),(560146,468319187),(18894978,801058038),(3154956,736000463),
  (21757964,854522364),(6881300,863696854),(3155992,731837403),(18883656,786328059),(9044616,920502108),
  (9442440,801980269),(17072432,934017721),(17566752,1022016379),(12779840,897044398),(4768896,1022225877)]
  | 4 => [
  (655459,376958583),(5243459,662035831),(10491909,735819439),(16793897,800501689),(18985,246921147),
  (18892833,784252595),(5578753,993973615),(590598,393461214),(208906,465006446),(25493522,871063418),
  (19177474,985364731),(42628,517692893),(140456,519991117),(2294152,933146574),(6423648,1014950823),
  (5249120,770175847),(10780768,889157291),(25171104,770387837),(12592288,754708301),(17844512,765902587),
  (10503712,746536859),(1656864,1038530515),(320128,482301437),(1248384,1037999943),(3497984,960394747)]
  | 5 => [
  (17987,243129843),(1053321,798864765),(5505161,935130477),(1124361,999749483),(3473417,868136427),
  (45441,530312429),(19660806,855357694),(17826346,666319739),(10616970,922562510),(19137034,918501882),
  (17831970,799521399),(17580,250494941),(3372,267303823),(164396,385317789),(565772,517468637),
  (10486360,668825530),(168984,467495869),(10504712,788379546),(402528,478051183),(18891872,754872243),
  (5382432,1027013581),(3804160,970767319)]
  | 6 => [
  (17826569,664255993),(2377737,985446331),(99462,535518663),(12583114,653127534),(20874,263040510),
  (2114186,784154078),(1099794,1001250515),(8978722,929279963),(545090,526773502),(9455874,803577563),
  (165396,534731669),(563220,466350839),(8671252,997160636),(8683684,921401069),(664600,467594077),
  (6309912,733804446),(2392648,922579387),(3252232,1000306123),(18884880,798685946),(3164320,767473367),
  (19138848,1035647675),(25559680,889134972)]
  | 7 => [
  (573507,519433459),(16834563,985124091),(10488841,719175595),(6586377,851309999),(561297,534374133),
  (10096641,995475069),(3276838,931084999),(4198730,803596782),(19210,263569370),(606474,535277018),
  (20690,267218678),(1343810,938334443),(12601356,719845278),(3343364,996032455),(16778360,804154171),
  (24760,264136669),(114744,531589019),(3170352,792622811),(3182784,1037923559),(667968,492301054),
  (17442880,1020721790),(5292672,1035851221),(18023040,899620727),(21267200,901503421)]
  | 8 => [
  (8396899,779611755),(20972163,649846135),(8653827,989437803),(18877445,718978999),(110601,462939631),
  (5243537,666752885),(313361,465426107),(3152001,798865127),(3150854,729758183),(789514,451787643),
  (20983818,733473150),(590898,527167315),(9699410,929914491),(43298,531888843),(11157506,981315294),
  (9535500,868710351),(417812,461266684),(1704228,930527965),(17843332,804134389),(21267460,988535229),
  (274992,523989885),(280912,535617210),(4588304,926800828),(6300960,763030479),(3156256,767490763),
  (12847296,1022220142),(10498240,769615598),(10649792,886927087),(21561536,904850806),(25184576,770170554),
  (6849152,888796631),(2207872,1033594351),(10093312,894812125),(1852672,1030536697),(2496768,1035844270),
  (2657792,1020918739),(21090304,967306679)]
  | 9 => [
  (25176067,720625275),(671781,511098613),(8524809,1004384045),(589937,394192755),(280321,528326073),
  (10491137,794406831),(17825906,670005875),(18120722,867130107),(143458,527919727),(12586114,787078991),
  (25186316,736575420),(786740,392887037),(267556,527154093),(10496132,786167502),(204952,530476894),
  (4462616,1001255742),(9994264,869136345),(6316168,784262622),(533808,528149465),(12652640,1030219567),
  (5832800,895940471),(672928,486453205),(3932480,897382651),(21105216,1022876470),(9511488,1029134203),
  (1611840,1036382967),(11053056,953939675)]
  | 10 => [
  (106755,531877355),(3166211,725466359),(5439491,859299687),(5893,257670589),(9449477,727185133),
  (811013,444527869),(660497,459140981),(18024449,999726967),(5243206,661117423),(25165930,652701563),
  (296010,518879723),(5275914,933624271),(9778,259750747),(11010322,930737882),(5374482,926800727),
  (2248722,993881846),(3309586,868055767),(6946834,863890390),(2261154,918515399),(90882,523754970),
  (1049996,802078157),(21233940,938138556),(20971832,665775037),(6744,266203966),(796768,486470267),
  (10526880,1023108815),(5255712,758641533),(17892544,1036934519),(9443520,768472687),(805056,485291774),
  (577728,502129911),(298304,502127531),(10764864,1014855610),(9455360,763207641),(6964224,947711959)]
  | 11 => [
  (25690147,921939579),(2638851,981315059),(25166597,668180413),(8391241,785774395),(3146121,664583663),
  (20996105,716631549),(18874673,666562235),(3164177,733804275),(25169409,786145083),(655910,376945623),
  (6816262,914094550),(1050922,799521739),(16863242,1000812030),(300044,468679085),(344148,527325118),
  (663828,526318300),(5253160,800518991),(13156360,988145629),(19218440,1002323386),(2752848,928836350),
  (19042320,1000303287),(6832320,1023206902),(18944640,1033584118),(17372288,1036758391),(18977792,970681783),
  (12764160,956157853),(19091456,968830902)]
  | 12 => [
  (17891843,934780275),(165957,517463719),(9443337,735426415),(6311953,725477303),(17850625,800513273),
  (2098726,779828183),(196778,398405455),(9440266,737001291),(574474,451800539),(394284,519977901),
  (198924,534167438),(25166228,667672316),(3416,265092027),(17367368,935783930),(17838600,798456189),
  (6504464,993980310),(575584,484964083),(1454112,1027570285),(562560,499772925),(107904,500944335),
  (5260672,770498013),(18104704,1034853629),(5407488,901110749),(12880896,954851247)]
  | 13 => [
  (395395,515743343),(182275,448126711),(21029,259504053),(25166377,653770553),(2098505,803007915),
  (1052774,795310823),(122890,465006043),(659538,528345718),(297234,531225339),(50370,518868471),
  (18350348,935770621),(5799948,870838749),(6294564,788200327),(18874712,668920762),(8716880,931092282),
  (17828944,802085747),(12681504,904130447),(19169824,884702139),(4298784,1034155943),(345408,493804987),
  (16892992,1039093171),(10492288,769244910),(2445824,1027552702),(3752960,964607443),(13262848,947384284)]
  | 14 => [
  (200739,523743079),(164035,385732327),(336899,461102443),(786597,385529597),(393509,394182317),
  (16778885,786144757),(557641,383120891),(328241,389805883),(17836049,731831931),(18972689,865857459),
  (5636113,859627389),(51777,519428019),(4230150,988535751),(4723730,996797303),(20977682,732691318),
  (13172754,862711646),(1245730,926367575),(6553676,922677678),(8397460,802904028),(10004,257678301),
  (39012,535294631),(2687620,937145814),(18880004,802896311),(6686728,985463726),(9446928,794779481),
  (25265168,1003179963),(5310624,1034876743),(6296896,763226543),(18383168,902297851),(12617088,1038733261),
  (6365568,1035660750),(109312,496230363),(18418688,969850739),(18001920,966228733),(3452928,968847599)]
  | 15 => [
  (16779811,783531891),(3715,251240311),(17844227,733454067),(25198865,937152185),(10223633,863893113),
  (20980865,788188541),(25731073,986967801),(10485926,653999823),(8389802,787427151),(9502762,937901899),
  (13238282,854978398),(25190466,787959546),(20974612,736811959),(4211096,799862748),(6422808,935127966),
  (84264,531021723),(25178256,802909820),(403648,486465134),(3155264,761199083),(17195136,1019109116),
  (567040,500955609)]
  | 16 => [
  (305155,448519915),(21004805,921951669),(12877829,855365549),(21102633,917958461),(4198961,792459061),
  (337937,465229691),(3948545,998028539),(16793798,787438838),(17307654,1004780278),(221202,457134046),
  (6304002,792455662),(6301708,721351630),(557236,401340117),(101396,466345879),(86596,527922614),
  (5243064,665778013),(25170968,735014717),(10584088,870279067),(19071000,866021310),(1606408,936770009),
  (25215072,1021800123),(6301856,750450639),(301344,497810095),(680224,494333661),(3228192,1027553235),
  (103616,500133351),(12601920,754309054),(6312512,763229622),(9440640,768450511),(25694592,1036758780),
  (20996480,767479292),(5538176,900586989),(21299584,900390398),(5268224,758635997),(4415744,1027002334),
  (4993536,1031532924)]
  | 17 => [
  (6307,263962215),(18874531,649834231),(20988933,721345973),(787081,385725821),(18940169,933146043),
  (24881,255782649),(5234,258960247),(2105650,792455899),(792594,468318846),(268674,531218158),
  (12910612,862705598),(327800,401504059),(655768,400355292),(18227216,1002330749),(20974688,753859383),
  (607520,493793243),(18899136,754871550),(6684992,897383342),(1364096,1034777853),(4494592,1038743981),
  (10244096,963491581)]
  | 18 => [
  (1593349,997700853),(311817,515765689),(4489857,918148605),(5341190,870833607),(557386,400943611),
  (17049618,1002166906),(17334370,921168627),(20982274,783539070),(5260308,728686549),(286916,519984382),
  (25172228,801357502),(535112,517469050),(20992264,799534524),(25305280,1021267582),(9569920,1037901661),
  (3166848,767374839),(6458368,956169095),(25478144,955211705),(5359616,967301079)]
  | 19 => [
  (4195523,788385127),(6324355,918154727),(787971,511294843),(1185795,1001766503),(196933,391569327),
  (9417,249490799),(10518601,920512427),(21257,263568829),(16785809,798674685),(100881,530306995),
  (3238,250331079),(18875014,653999606),(16785994,787970426),(1315850,1005402479),(8931338,988135386),
  (393810,394091390),(197266,398417750),(2884354,930724346),(295020,384791471),(12615724,921171853),
  (802956,518960636),(656140,400014300),(173068,450853837),(665612,450296798),(4278292,1005508502),
  (9457700,795293437),(164632,396229533),(1575960,1003289435),(16920600,1000303484),(137992,529906622),
  (4784304,938141527),(20976688,803990325),(156048,532598492),(8946064,935980765),(5261456,799856599),
  (20989120,753847799),(9601408,903732941),(11012736,1020901342),(21242496,1018944892)]
  | 20 => [
  (1065731,792043003),(12583461,645134269),(2167813,995868071),(12583017,653780783),(4202665,784263021),
  (17310729,987688313),(12588049,729411389),(1335313,993974009),(9447489,802674283),(213510,527900630),
  (10878982,847199982),(18898954,717188602),(3440650,868055531),(10486412,652163038),(592020,533395414),
  (10551828,928741278),(25460756,871063229),(542884,518960855),(4522308,930012590),(18386948,1002961141),
  (2099992,798882714),(12600592,795725725),(593056,501923671),(6389920,901507015),(398880,494877501),
  (21053760,1038536126),(18887040,765193470),(596608,500938614),(1709568,1029553013),(5820416,971372021)]
  | 21 => [
  (9830403,863870575),(98885,400020919),(5308485,930534887),(9568517,928489197),(598089,534177147),
  (17957009,933158517),(2654401,920511735),(20972102,653777398),(21528582,853801463),(12583314,669634526),
  (5243180,669449165),(1065140,804157141),(4195636,795540381),(798740,461107964),(10498068,727414526),
  (5252356,796842445),(5849092,996603351),(9978144,1030209241),(17836352,769055483),(9181312,1038726782),
  (17123584,1034854330)]
  | 22 => [
  (2099365,788182759),(9605,266001901),(303237,519820525),(19398789,920304887),(10345,251066219),
  (18415625,869711227),(17745,259837883),(197713,526307127),(6308929,779939255),(6300678,712767951),
  (6292242,658111454),(6292020,662434711),(2101844,794784694),(600088,467597146),(10506320,796747454),
  (333984,497792879),(13140128,887875549),(20978208,766769975),(5898784,897055573),(8721440,1030438703),
  (17924672,903306739)]
  | 23 => [
  (20971697,666562421),(12593158,720625614),(1050194,796744563),(10510354,729771738),(4850242,913701750),
  (5248066,795736423),(102476,533165487),(2231308,987675535),(5684,259750837),(3158084,794783983),
  (530640,533591670),(16974032,937316214),(10552608,1031516043),(3151424,761100791),(8702016,1022219963),
  (19464576,903523838),(340608,498824574)]
  | 24 => [
  (3408131,926792939),(594947,461090167),(8431621,986961647),(25329669,853008061),(803849,452771321),
  (2113649,796845747),(794673,528152185),(409873,524082877),(8925201,995878525),(530049,534363509),
  (172074,515337167),(331914,531578222),(18153482,867122555),(18886674,733702910),(6849538,989456855),
  (20596,258963127),(393556,394189502),(9470100,936335069),(18880532,735836854),(3801108,861862615),
  (9609220,1003970253),(1057336,801076057),(18087992,934181753),(788568,535622522),(397848,532511548),
  (1376424,934164335),(17170984,918502205),(3416160,1031697131),(188576,482307805),(25952416,887864957),
  (21135904,884472757),(9472320,1036377835),(312896,486366651),(2908224,1014953210),(215808,498573214),
  (25496576,971743035),(25761792,969129854),(18487296,970439287),(9545728,970446795)]
  | 25 => [
  (17826181,668900605),(329769,532592427),(1638977,928511347),(17858630,937908471),(10503178,721235931),
  (98482,397111255),(271938,511662459),(9437356,669988813),(608268,468105182),(10644,266002142),
  (17564036,938130684),(8392920,801990526),(4358440,934800269),(6298128,800715702),(19021984,1019096823),
  (5246144,770498407),(19529920,887025398),(5771840,1031139703),(1222912,1033362127),(4377088,1018552215),
  (19286016,952024766),(6631424,960230894)]
  | 26 => [
  (19431427,855370995),(6619141,863696303),(12595233,796125037),(790790,527153406),(3146506,666745307),
  (4197010,800710486),(2105548,786331118),(3211404,937309647),(299060,535524029),(98964,400250839),
  (12589128,803600174),(201824,494890791),(25186592,770158269),(796192,477887353),(167488,484301751),
  (25363008,903307070),(8597568,1029140334),(10489600,769245083),(20984576,766769660),(19440640,953936379)]
  | 27 => [
  (18481157,869711605),(396297,452771631),(599057,458944379),(134337,517791591),(25184262,719822590),
  (10794,246938459),(6455306,851307471),(527906,519813971),(25954306,988528250),(327884,401503726),
  (8585988,928489374),(76432,530306910),(1213072,933060565),(9449568,762803823),(10510432,746546939),
  (3342496,901660615),(117280,498595731),(25176640,752344954),(12976704,880664382),(11141504,903720670),
  (414464,490586044),(19671040,955972346),(21186560,968286134),(25354240,955731709)]
  | 28 => [
  (9437507,662036203),(8392997,796114605),(4465669,981130733),(196905,397848495),(98633,400027051),
  (1442177,935108333),(401478,511662830),(328070,401317358),(332806,460013039),(673798,452443862),
  (787018,385743226),(2139146,989817291),(8460300,1002944430),(214036,461266839),(68996,533372879),
  (13107352,938338140),(315416,464353213),(57896,515340249),(78024,534734190),(83056,527331251),
  (13373456,996800380),(19038304,889154231),(25723168,904130297),(25429536,1023098681),(13115936,1014232925),
  (16961568,1035431605),(5506368,1030543855),(10621248,1029566126),(659072,484294487),(12593792,754702174),
  (25234176,1037279162),(12731136,1031135132),(6034432,963508605),(10012672,971372251),(6905856,964617694)]
  | 29 => [
  (10486051,662417131),(21069827,867421687),(6291657,654108143),(18891785,721333691),(548961,511108859),
  (9175585,914077561),(21151745,985124789),(1131526,997137879),(21495882,921168254),(399370,465419118),
  (5249034,732298095),(16781490,799764087),(21565442,1004793206),(9461780,729765597),(149028,511655829),
  (7086084,981135870),(25575428,989798076),(3179032,933065691),(10029064,1002944347),(2196016,935032723),
  (21496992,1022029685),(18877984,754695091),(8970272,1022879449),(4590656,1023204143),(25175680,752574333),
  (8561792,1021267917),(6558464,1027209662),(17081856,1023105529),(21533696,971762165)]
  | 30 => [
  (6296579,729411047),(569349,466875645),(5267461,729208317),(656521,517779325),(5255177,733476205),
  (3670097,928839411),(6801,261748599),(295697,398057401),(151841,523742909),(2425121,926597035),
  (20971852,669448638),(3145844,662598391),(5767220,930018261),(16779604,802085566),(19005524,937327286),
  (16815124,1003191221),(17989652,870275829),(558360,533588953),(265320,518978347),(8487016,937912235),
  (9732288,904746735),(170304,500562607),(17835584,769612155),(3703360,903737843),(807296,502119676),
  (6310528,750647254),(1171968,1035425243)]
  | 31 => [
  (5263873,792065525),(304134,452680175),(17846278,736574711),(5322,267218287),(557362,401337051),
  (115730,468668371),(8782018,922574446),(17105538,935009662),(4196460,786887599),(25228,251622876),
  (19267596,855522238),(197204,392126390),(20990020,786882486),(3149064,802995147),(1835120,930017915),
  (36624,534371227),(21301264,1001054014),(9764960,896497515),(10813984,897267643),(7078464,880669182),
  (17831552,769604981),(3244672,899642839),(2771072,1023196886),(9643008,962551631),(21767168,955971965),
  (3315712,966654695)]
  | 32 => [
  (12592131,712757103),(594437,525579767),(12977153,981327661),(163942,385317607),(610310,459783670),
  (25755658,870821754),(3146290,658471891),(180370,532500183),(4292994,934006223),(17830924,735001085),
  (12608004,779605980),(12603416,737011644),(38216,533588399),(136784,526220087),(9748496,1005410041),
  (21626976,888597367),(12588320,762048429),(6488352,893317007),(18612512,904837881),(2311200,1031679895),
  (5570752,904844655),(12603712,761655230),(602688,492303742),(207232,496951246),(18881280,765180862),
  (11076352,895205338),(17346816,1037297917),(9835520,964509549),(10593280,970682315),(18170880,971906555)]
  | 33 => [
  (18533,251066039),(10747941,914077359),(199685,467574695),(12465,263972477),(1050833,803001975),
  (10782721,989460139),(4203270,796121566),(657930,519420766),(3543042,993868527),(12787714,997707598),
  (17940482,1000824307),(590220,399424990),(18644,267310838),(17826004,667836151),(17835032,736000889),
  (8438808,1005416345),(2187288,1002334170),(4980936,921499006),(21635080,989260668),(53424,531588853),
  (3279232,1033682639),(181888,486367189),(16980480,1033355062),(10899456,964509374)]
  | 34 => [
  (11272195,846839547),(6357041,926607287),(2136081,999945911),(4391009,930541351),(8552769,936758959),
  (16876289,932437435),(12614,259520750),(9633798,863444943),(98602,396881867),(10495010,779841483),
  (537348,525597180),(17720,267317145),(10650632,987590543),(3539232,893303535),(10027552,897038171),
  (25264448,902287291),(18908736,1021278643),(1385536,1031691627),(13369984,888797052),(8799744,1014833085),
  (8989184,1037301594)]
  | 35 => [
  (24899,259509499),(2101635,800697583),(328965,528129455),(4247561,1001776573),(164241,396218109),
  (25175057,735825785),(11042833,869918459),(19465217,1004187123),(6393857,1002169767),(559142,518257367),
  (295110,384785647),(25158,242703870),(18054,251600343),(9322,251620203),(336402,523984762),
  (8463378,997936987),(18874956,652179902),(1093644,1003975149),(2490468,914258607),(4751908,921957333),
  (19531780,987675382),(10817540,997930926),(295480,398422969),(21364760,868154172),(11083792,995878874),
  (18219168,901660285),(21008672,1034152893),(217632,490160055),(9462304,762804185),(4858912,1014950749),
  (17867520,1033361913),(8490240,1036771211),(5449728,968286031),(25833472,970452604)]
  | 36 => [
  (12579,255061743),(590371,393461619),(168201,529919917),(12845585,930731837),(9437478,661110479),
  (5245970,737008471),(9765890,997138283),(5408770,1001774023),(8405548,787953565),(10682380,870268814),
  (9437848,668825437),(25183272,787427257),(18613256,1005500793),(5541896,1001255405),(118880,501704631),
  (2696448,1029369307),(12916736,971765550),(18145280,968842489)]
  | _ => []

def allOvals : Cat := (List.range 37).flatMap bucket

theorem bucket_sub : ∀ n : ℕ, n < 37 → bucket n ⊆ allOvals := by
  intro n hn t ht
  exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,ht⟩

structure Watch where
  g : ℕ
  pts : ℕ
  r : P
  j : J

def watchBatch0 : List Watch := [
  ⟨67455560,2162693,1,0⟩,
  ⟨69290058,5,1,0⟩,
  ⟨69290504,3735557,1,5⟩,
  ⟨69290506,1572869,1,0⟩,
  ⟨69290508,3735553,1,5⟩,
  ⟨69290520,3211269,1,5⟩,
  ⟨69290568,2162693,1,5⟩,
  ⟨69290632,1638401,1,5⟩]

def watchBatch1 : List Watch := [
  ⟨69290760,3670021,1,0⟩,
  ⟨69294600,2686977,5,10⟩,
  ⟨69298696,1114117,1,5⟩,
  ⟨69404746,17,1,0⟩,
  ⟨69421576,3670017,1,0⟩,
  ⟨69552648,2686981,1,5⟩,
  ⟨69814792,1638405,1,5⟩,
  ⟨71524416,411649,1,0⟩]

def watchBatch2 : List Watch := [
  ⟨71524418,409601,1,0⟩,
  ⟨71524420,280577,1,0⟩,
  ⟨71524424,149505,1,0⟩,
  ⟨71524432,395265,1,0⟩,
  ⟨71524544,395265,1,0⟩,
  ⟨71524672,411649,2,5⟩,
  ⟨71524928,278529,1,0⟩,
  ⟨71526464,280577,1,0⟩]

def watchBatch3 : List Watch := [
  ⟨71528512,147457,1,0⟩,
  ⟨71778306,262145,1,0⟩,
  ⟨71778310,262145,1,0⟩,
  ⟨71778314,1,1,0⟩,
  ⟨71778322,262145,1,0⟩,
  ⟨71778370,262145,1,0⟩,
  ⟨71778434,262145,1,0⟩,
  ⟨71778562,262145,1,0⟩]

def watchBatch4 : List Watch := [
  ⟨71778818,262145,1,0⟩,
  ⟨71780354,262145,1,0⟩,
  ⟨71782402,1,1,0⟩,
  ⟨71786498,262145,1,0⟩,
  ⟨71786560,264193,1,0⟩,
  ⟨72048704,149505,1,0⟩,
  ⟨72302594,1,1,0⟩,
  ⟨73484808,3211265,1,5⟩]

def watchBatch5 : List Watch := [
  ⟨73540168,32769,1,0⟩,
  ⟨73621568,133121,1,0⟩,
  ⟨73736264,16844817,1,10⟩,
  ⟨73875458,1,1,0⟩,
  ⟨77679112,3735557,1,27⟩,
  ⟨79913024,409601,1,0⟩,
  ⟨80166914,262145,1,0⟩,
  ⟨86067720,2621445,1,0⟩]

def watchBatch6 : List Watch := [
  ⟨88301632,411649,2,0⟩,
  ⟨88555522,262145,1,0⟩,
  ⟨136462922,513,1,0⟩,
  ⟨136659466,17301637,1,5⟩,
  ⟨136669696,65669,1,0⟩,
  ⟨138633288,131073,1,0⟩,
  ⟨138633730,1311105,1,0⟩,
  ⟨138807810,4489857,1,3⟩]

def watchBatch7 : List Watch := [
  ⟨138807814,295425,1,0⟩,
  ⟨138807818,4227713,1,10⟩,
  ⟨138807826,4489345,1,3⟩,
  ⟨138807874,4489729,1,3⟩,
  ⟨138807938,4457089,1,3⟩,
  ⟨138808066,295041,1,0⟩,
  ⟨138811906,4227201,1,3⟩,
  ⟨138816002,4489857,6,15⟩]

def watchBatch8 : List Watch := [
  ⟨138824194,262785,1,0⟩,
  ⟨138873346,4456577,10,12⟩,
  ⟨139332098,4227585,1,3⟩,
  ⟨140781640,98833,1,0⟩,
  ⟨140904962,33409,1,0⟩,
  ⟨140904968,2130561,1,0⟩,
  ⟨147196418,4456961,1,3⟩,
  ⟨155585026,4489857,1,10⟩]

def watchBatch9 : List Watch := [
  ⟨201417282,17039365,1,0⟩,
  ⟨201540098,1835017,1,0⟩,
  ⟨201540102,1835017,4,8⟩,
  ⟨201540106,1572865,1,0⟩,
  ⟨201540114,1310729,1,0⟩,
  ⟨201540162,262153,1,0⟩,
  ⟨201540226,1835017,4,5⟩,
  ⟨201540354,1835009,1,0⟩]

def watchBatch10 : List Watch := [
  ⟨201542146,1835017,1,0⟩,
  ⟨201544194,524297,1,0⟩,
  ⟨201548290,1310721,1,0⟩,
  ⟨201802242,786433,1,0⟩,
  ⟨202064386,1572873,1,0⟩,
  ⟨203508232,3735557,1,10⟩,
  ⟨203629058,1048577,1,0⟩,
  ⟨203637250,1572873,1,0⟩]

def watchBatch11 : List Watch := [
  ⟨203704840,2686981,1,0⟩,
  ⟨203761672,65557,1,0⟩,
  ⟨203776008,16842757,1,0⟩,
  ⟨205596736,4522001,1,0⟩,
  ⟨205596738,4456465,1,0⟩,
  ⟨205596740,327697,1,0⟩,
  ⟨205596744,4259857,1,5⟩,
  ⟨205596752,4521985,1,0⟩]

def watchBatch12 : List Watch := [
  ⟨205596864,4522001,1,5⟩,
  ⟨205596992,262161,1,0⟩,
  ⟨205597248,4521985,1,0⟩,
  ⟨205600832,4259857,1,0⟩,
  ⟨205611584,17104897,1,0⟩,
  ⟨205613120,327681,1,0⟩,
  ⟨205670472,2097153,1,0⟩,
  ⟨205725762,4587537,1,0⟩]

def watchBatch13 : List Watch := [
  ⟨205727752,5242897,1,0⟩,
  ⟨205727808,4456465,1,0⟩,
  ⟨205734402,1310729,1,0⟩,
  ⟨205742144,393217,1,0⟩,
  ⟨205858880,4522001,1,0⟩,
  ⟨205916674,4489217,1,3⟩,
  ⟨205996034,262145,1,0⟩,
  ⟨206121024,4259841,1,0⟩]

def watchBatch14 : List Watch := [
  ⟨207693888,65553,1,0⟩,
  ⟨207751178,1081361,1,0⟩,
  ⟨207947784,2162705,1,0⟩,
  ⟨209928706,1835009,1,0⟩,
  ⟨213985344,4522001,1,0⟩,
  ⟨218317314,786441,4,5⟩,
  ⟨222373952,4456449,1,0⟩,
  ⟨337725960,3145733,1,0⟩]

def watchBatch15 : List Watch := [
  ⟨339959872,18433,1,0⟩,
  ⟨340213762,1,1,0⟩,
  ⟨407243266,4194945,1,3⟩,
  ⟨469975554,1048585,1,0⟩,
  ⟨474032192,4194321,1,0⟩,
  ⟨537094658,278657,1,0⟩,
  ⟨539183170,9,1,0⟩,
  ⟨539249224,70149,1,10⟩]

def watchBatch16 : List Watch := [
  ⟨539320330,1157,1,0⟩,
  ⟨539369546,34321,1,0⟩,
  ⟨539380226,529025,1,0⟩,
  ⟨541466690,295697,1,0⟩,
  ⟨541466694,295697,6,27⟩,
  ⟨541466698,33297,2,4⟩,
  ⟨541466706,295169,1,0⟩,
  ⟨541466818,262673,1,0⟩]

def watchBatch17 : List Watch := [
  ⟨541466946,295185,1,0⟩,
  ⟨541467202,295681,1,0⟩,
  ⟨541468738,295441,1,0⟩,
  ⟨541469248,295425,1,0⟩,
  ⟨541470786,33041,1,0⟩,
  ⟨541483074,262913,1,0⟩,
  ⟨541532226,262417,19,7⟩,
  ⟨541990978,33537,1,0⟩]

def watchBatch18 : List Watch := [
  ⟨543318026,131713,1,0⟩,
  ⟨543375880,129,1,0⟩,
  ⟨543563842,33553,1,0⟩,
  ⟨549855298,262929,1,0⟩,
  ⟨558243906,295425,1,0⟩,
  ⟨604194826,540673,1,0⟩,
  ⟨604252234,32789,1,0⟩,
  ⟨604383242,32785,1,0⟩]

def watchBatch19 : List Watch := [
  ⟨604392000,266241,1,0⟩,
  ⟨606158920,199685,1,15⟩,
  ⟨606158922,132101,1,15⟩,
  ⟨606158924,68609,1,0⟩,
  ⟨606158936,199685,1,15⟩,
  ⟨606159048,199681,1,0⟩,
  ⟨606159176,133125,1,15⟩,
  ⟨606159432,66565,1,15⟩]

def watchBatch20 : List Watch := [
  ⟨606160968,67589,1,15⟩,
  ⟨606161416,589829,1,5⟩,
  ⟨606163016,197633,1,5⟩,
  ⟨606167112,199685,1,20⟩,
  ⟨606233090,1025,1,0⟩,
  ⟨606289992,134145,1,0⟩,
  ⟨606341704,102405,1,0⟩,
  ⟨606363720,68613,1,0⟩]

def watchBatch21 : List Watch := [
  ⟨606421064,68613,1,15⟩,
  ⟨606421568,66565,1,0⟩,
  ⟨606683208,198661,1,15⟩,
  ⟨608315458,311313,1,0⟩,
  ⟨608373256,16385,1,0⟩,
  ⟨608395328,411649,2,10⟩,
  ⟨608569416,38929,6,0⟩,
  ⟨608575554,294929,1,0⟩]

def watchBatch22 : List Watch := [
  ⟨608649218,262145,1,0⟩,
  ⟨610353224,198657,1,0⟩,
  ⟨610353672,65537,4,5⟩,
  ⟨610486272,2057,1,0⟩,
  ⟨614547528,197637,1,15⟩,
  ⟨622936136,134149,1,15⟩,
  ⟨671179266,262533,1,0⟩,
  ⟨671179270,262401,1,0⟩]

def watchBatch23 : List Watch := [
  ⟨671179274,133,1,0⟩,
  ⟨671179282,262533,1,0⟩,
  ⟨671179330,262405,1,0⟩,
  ⟨671179394,262273,1,0⟩,
  ⟨671179522,262533,1,0⟩,
  ⟨671181314,262277,1,0⟩,
  ⟨671183362,385,1,0⟩,
  ⟨671310338,262529,1,0⟩]

def watchBatch24 : List Watch := [
  ⟨671441410,262533,1,0⟩,
  ⟨671484482,295425,1,0⟩,
  ⟨671703554,261,1,0⟩,
  ⟨673276418,389,1,0⟩,
  ⟨673406978,131457,1,0⟩,
  ⟨673456650,33413,1,0⟩,
  ⟨673538056,65669,1,0⟩,
  ⟨675373570,262529,1,0⟩]

def watchBatch25 : List Watch := [
  ⟨675424322,295441,1,3⟩,
  ⟨675424770,295553,5,3⟩,
  ⟨675432962,262793,1,0⟩,
  ⟨675489794,262289,1,0⟩,
  ⟨675678722,295553,1,0⟩,
  ⟨675684418,295697,1,0⟩,
  ⟨677661184,66177,1,0⟩,
  ⟨677791744,641,1,0⟩]

def watchBatch26 : List Watch := [
  ⟨679567874,262405,1,0⟩,
  ⟨687956482,262277,1,0⟩,
  ⟨738288130,262149,1,0⟩,
  ⟨738411010,786441,1,0⟩,
  ⟨738533448,65557,1,0⟩,
  ⟨740376648,196613,1,15⟩,
  ⟨742467648,327697,1,0⟩,
  ⟨742590528,262169,1,0⟩]

def watchBatch27 : List Watch := [
  ⟨809902146,785,1,0⟩,
  ⟨874594376,3077,1,17⟩,
  ⟨939614722,389,1,0⟩]

def watches : List Watch :=
  watchBatch0 ++
  watchBatch1 ++
  watchBatch2 ++
  watchBatch3 ++
  watchBatch4 ++
  watchBatch5 ++
  watchBatch6 ++
  watchBatch7 ++
  watchBatch8 ++
  watchBatch9 ++
  watchBatch10 ++
  watchBatch11 ++
  watchBatch12 ++
  watchBatch13 ++
  watchBatch14 ++
  watchBatch15 ++
  watchBatch16 ++
  watchBatch17 ++
  watchBatch18 ++
  watchBatch19 ++
  watchBatch20 ++
  watchBatch21 ++
  watchBatch22 ++
  watchBatch23 ++
  watchBatch24 ++
  watchBatch25 ++
  watchBatch26 ++
  watchBatch27

def symbols (m : ℕ) := (univ : Finset J).filter (fun j => m.testBit j.val = true)
def subsetMask (x y : ℕ) := (x &&& y == x)
def thinBits (x : ℕ) := (x &&& (x - 1) == 0)
def absent (p : P) := 1073741823 ^^^ hit p
def missingMask (p : P) (u v : ℕ × ℕ) := absent p &&& (u.2 &&& v.2)

def watchTest (t : Watch) :=
  decide (t.g < 2 ^ 30) && decide (free t.r t.j) && !t.g.testBit t.j.val &&
    pointList.all (fun p => (hit p &&& t.g != 0) || t.pts.testBit p.val)
def usable (g : ℕ) (u : ℕ × ℕ) := thinBits (g &&& (1073741823 ^^^ u.2))
def pays (t : Watch) (p : P) (u : ℕ × ℕ) :=
  u.1.testBit t.r.val && u.2.testBit t.j.val && (u.1 &&& t.pts == 2 ^ p.val)
def pairOK (t : Watch) (p : P) (u v : ℕ × ℕ) :=
  (!subsetMask (missingMask p u v) t.g || pays t p u) || pays t p v
def checkPoint (t : Watch) (L : Cat) (p : P) :=
  let Z := L.filter (fun u => u.1.testBit p.val)
  !t.pts.testBit p.val || Z.all (fun u => Z.all (pairOK t p u))
def checkPairs (t : Watch) :=
  pointList.all (checkPoint t (allOvals.filter (usable t.g)))

def present (g : ℕ) := watches.any (fun t => t.g == g)
def checkGuess (w : ℕ × ℕ) :=
  let m := required &&& w.2
  if (symbols m).card > 8 then true
  else if (symbols m).card = 8 then present m
  else (List.finRange 30).all (fun j =>
    !decide (free 0 j) || present (m ||| 2 ^ j.val))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem everything_scanned : scan bucket pointList 6 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem guesses_ok : catalog.all checkGuess = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem watch_ok : watches.all watchTest = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch0 : watchBatch0.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch1 : watchBatch1.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch2 : watchBatch2.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch3 : watchBatch3.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch4 : watchBatch4.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch5 : watchBatch5.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch6 : watchBatch6.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch7 : watchBatch7.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch8 : watchBatch8.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch9 : watchBatch9.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch10 : watchBatch10.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch11 : watchBatch11.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch12 : watchBatch12.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch13 : watchBatch13.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch14 : watchBatch14.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch15 : watchBatch15.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch16 : watchBatch16.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch17 : watchBatch17.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch18 : watchBatch18.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch19 : watchBatch19.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch20 : watchBatch20.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch21 : watchBatch21.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch22 : watchBatch22.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch23 : watchBatch23.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch24 : watchBatch24.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch25 : watchBatch25.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch26 : watchBatch26.all checkPairs = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pairBatch27 : watchBatch27.all checkPairs = true := by decide +kernel

theorem pairs_ok : watches.all checkPairs = true := by
  simp only [watches,List.all_append,
    pairBatch0,pairBatch1,pairBatch2,pairBatch3,pairBatch4,pairBatch5,pairBatch6,pairBatch7,pairBatch8,pairBatch9,pairBatch10,pairBatch11,pairBatch12,pairBatch13,pairBatch14,pairBatch15,pairBatch16,pairBatch17,pairBatch18,pairBatch19,pairBatch20,pairBatch21,pairBatch22,pairBatch23,pairBatch24,pairBatch25,pairBatch26,pairBatch27,Bool.true_and]


@[simp] theorem mem_symbols {m : ℕ} {j : J} :
    j ∈ symbols m ↔ m.testBit j.val = true := by simp [symbols]

theorem required_spec : ∀ j : J, required.testBit j.val = true ↔
    free 0 j ∧ j ∉ cols (row anchor) := by decide +kernel

theorem symbols_more (m : ℕ) (j : J) :
    symbols (m ||| 2 ^ j.val) = insert j (symbols m) := by
  ext i
  rw [mem_insert,mem_symbols,mem_symbols,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq,← Fin.ext_iff,eq_comm (a := j),or_comm]

theorem classify_watch {R : Family} {G : Finset J} (h : Restricted R G)
    {a b : K} (ha : R a = row anchor) (hs : supp R 0 = {a,b}) (hp : 0 ∈ low R) :
    ∃ t ∈ watches, G = symbols t.g := by
  have hb : 0 ∈ R b := mem_supp.mp (by rw [hs]; simp)
  obtain ⟨w,hw,_,hw'⟩ := origin_catalog (h.reg b) hb
  let m := required &&& w.2
  have he : symbols m = deficit R 0 := by
    ext j
    rw [mem_symbols,deficit,two_given hs,ha,← hw']
    unfold m
    rw [Nat.testBit_and,Bool.and_eq_true,required_spec]
    simp [and_assoc]
  have hsub : symbols m ⊆ G := by rw [he]; exact h.outside 0
  have hlt : 7 ≤ (symbols m).card := by rw [he]; exact two_miss h.reg (mem_low.mp hp)
  have hle := (card_le_card hsub).trans h.narrow
  have ht := List.all_eq_true.mp guesses_ok w hw
  change (if (symbols m).card > 8 then true
    else if (symbols m).card = 8 then present m
    else (List.finRange 30).all (fun j => !decide (free 0 j) || present (m ||| 2 ^ j.val))) = true at ht
  rw [ite_eq_right (not_lt.mpr hle)] at ht
  by_cases hn : (symbols m).card = 8
  · rw [ite_eq_left hn] at ht
    obtain ⟨t,hmem,htg⟩ := List.any_eq_true.mp ht
    rw [beq_iff_eq] at htg
    exact ⟨t,hmem,by rw [htg]; exact (eq_of_subset_of_card_le hsub (hn.symm ▸ h.narrow)).symm⟩
  · rw [ite_eq_right hn] at ht
    have hex : ∃ j ∈ G, G = insert j (symbols m) := by
      by_cases hg : G ⊆ symbols m
      · obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (symbols m).card by omega)
        exact ⟨j,hsub hj,by rw [insert_eq_of_mem hj]; exact Subset.antisymm hg hsub⟩
      · have hm : ∃ j ∈ G, j ∉ symbols m := by
          by_contra! hno
          exact hg (fun _ hj => hno _ hj)
        obtain ⟨j,hj,hno⟩ := hm
        have hg8 := h.narrow
        exact ⟨j,hj,(eq_of_subset_of_card_le (insert_subset hj hsub)
          (by rw [card_insert_of_notMem hno]; omega)).symm⟩
    obtain ⟨j,hj,hg⟩ := hex
    have hfj := h.avoidLow 0 hp j hj
    have hj' := List.all_eq_true.mp ht j (by simp)
    simp only [hfj,decide_true,Bool.not_true,Bool.false_or] at hj'
    obtain ⟨t,hmem,htg⟩ := List.any_eq_true.mp hj'
    rw [beq_iff_eq] at htg
    exact ⟨t,hmem,by rw [htg,symbols_more]; exact hg⟩

theorem symbols_inj {x y : ℕ} (hx : x < 2 ^ 30) (hy : y < 2 ^ 30)
    (he : symbols x = symbols y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 30
  · have hh : x.testBit i = true ↔ y.testBit i = true := by
      change x.testBit (⟨i,hi⟩ : J).val = true ↔ y.testBit (⟨i,hi⟩ : J).val = true
      rw [← mem_symbols,← mem_symbols,he]
    cases h1 : x.testBit i <;> cases h2 : y.testBit i <;> simp_all
  · have ht : 2 ^ 30 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le ht),Nat.testBit_lt_two_pow (hy.trans_le ht)]

theorem thin_correct {x : ℕ} (hx : x < 2 ^ 30) (hl : (symbols x).card ≤ 1) :
    thinBits x = true := by
  by_cases he : (symbols x).card = 0
  · have hh : symbols x = symbols 0 := by rw [card_eq_zero.mp he]; decide
    rw [symbols_inj hx (by decide) hh]; decide
  · obtain ⟨j,hj⟩ := card_eq_one.mp (show (symbols x).card = 1 by omega)
    have hsing : ∀ k : J, symbols (2 ^ k.val) = {k} := by decide +kernel
    have hpow : ∀ k : J, 2 ^ k.val < (2 : ℕ) ^ 30 := by decide +kernel
    have htest : ∀ k : J, thinBits (2 ^ k.val) = true := by decide +kernel
    rw [symbols_inj hx (hpow j) (hj.trans (hsing j).symm)]
    exact htest j

theorem flipped (m : ℕ) (j : J) :
    (1073741823 ^^^ m).testBit j.val = true ↔ m.testBit j.val = false := by
  have full : ∀ i : J, (1073741823 : ℕ).testBit i.val = true := by decide +kernel
  rw [Nat.testBit_xor,full]
  cases m.testBit j.val <;> decide

theorem listed_all {s : Row} (h : oval s) : Listed allOvals s := by
  have init : State ∅ 0 0 0 := by unfold State; decide +kernel
  exact scan_sound allOvals bucket bucket_sub s h pointList ∅ (empty_subset _) (fun q _ _ => pointList_full q)
    6 (by simp) _ _ _ init everything_scanned

theorem pool_mem {R : Family} {t : Watch} (h : Restricted R (symbols t.g))
    (hbound : t.g < 2 ^ 30) {p : P} (hp : p ∈ low R) {k : K} (hk : p ∈ R k)
    {u : ℕ × ℕ} (hu : u ∈ allOvals) (hx : row u.1 = R k) (hy : avoid u.2 = cols (R k)) :
    u ∈ (allOvals.filter (usable t.g)).filter (fun z => z.1.testBit p.val) := by
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu,?_⟩,mem_row.mp (by rwa [hx])⟩
  have he : symbols (t.g &&& (1073741823 ^^^ u.2)) = symbols t.g ∩ cols (R k) := by
    ext j
    rw [mem_symbols,Nat.testBit_and,Bool.and_eq_true,flipped,mem_inter,mem_symbols,
      ← hy,mem_avoid]
  exact thin_correct (lt_of_le_of_lt Nat.and_le_left hbound)
    (by rw [he]; exact h.slot_limit hp hk)

theorem subsetMask_of_bits {x y : ℕ} (hx : x < 2 ^ 30)
    (h : ∀ j : J, x.testBit j.val = true → y.testBit j.val = true) :
    subsetMask x y = true := by
  rw [subsetMask,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 30
  · have hh := h ⟨i,hi⟩
    change x.testBit i = true → y.testBit i = true at hh
    cases ex : x.testBit i
    · rfl
    · rw [hh ex]
      rfl
  · have hlt : x < 2 ^ i := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]


theorem low_missed {R : Family} {t : Watch} (h : Restricted R (symbols t.g))
    {p : P} {a b : K} (hs : supp R p = {a,b}) {u v : ℕ × ℕ}
    (hu : avoid u.2 = cols (R a)) (hv : avoid v.2 = cols (R b)) :
    subsetMask (missingMask p u v) t.g = true := by
  have hb : ∀ q : P, absent q < 2 ^ 30 := by decide +kernel
  apply subsetMask_of_bits (lt_of_le_of_lt Nat.and_le_left (hb p))
  intro j hj
  change (absent p &&& (u.2 &&& v.2)).testBit j.val = true at hj
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,absent,flipped] at hj
  obtain ⟨hf,h1,h2⟩ := hj
  apply mem_symbols.mp
  apply h.outside p
  rw [deficit,two_given hs,← hu,← hv]
  have hz : free p j := hf
  simp [hz,h1,h2]

theorem low_bits {R : Family} {t : Watch} (h : Restricted R (symbols t.g))
    (hv : watchTest t = true) {p : P} (hp : p ∈ low R) : t.pts.testBit p.val = true := by
  have hb : ∀ q : P, hit q < 2 ^ 30 := by decide +kernel
  have he : hit p &&& t.g = 0 := by
    apply disjoint_mask (hb p)
    intro j hj hg
    have hz := h.avoidLow p hp j (mem_symbols.mpr hg)
    change (hit p).testBit j.val = false at hz
    simp [hj] at hz
  rw [watchTest,Bool.and_eq_true] at hv
  have hx := List.all_eq_true.mp hv.2 p (pointList_full p)
  simpa [he] using hx

theorem pays_cost {R : Family} {t : Watch} (h : Restricted R (symbols t.g))
    (hv : watchTest t = true) {p : P} {a : K} (ha : p ∈ R a) {u : ℕ × ℕ}
    (hx : row u.1 = R a) (hy : avoid u.2 = cols (R a)) (hu : pays t p u = true) :
    contributes R t.r t.j p := by
  simp only [pays,Bool.and_eq_true,beq_iff_eq] at hu
  obtain ⟨⟨h1,h2⟩,h3⟩ := hu
  refine ⟨a,?_,?_,ha,?_⟩
  · rw [← hx,mem_row]; exact h1
  · rw [← hy,mem_avoid]; simp [h2]
  · intro q hq hqa
    have hb : (u.1 &&& t.pts).testBit q.val = true := by
      rw [Nat.testBit_and,Bool.and_eq_true,← mem_row,hx]
      exact ⟨hqa,low_bits h hv hq⟩
    rw [h3,Nat.testBit_two_pow,decide_eq_true_eq] at hb
    exact Fin.ext hb.symm

theorem watch_impossible {R : Family} {t : Watch} (h : Restricted R (symbols t.g))
    (ht : t ∈ watches) : False := by
  have hv := List.all_eq_true.mp watch_ok t ht
  have hc := List.all_eq_true.mp pairs_ok t ht
  have hs := hv
  simp only [watchTest,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hb,hf⟩,hn⟩,_⟩ := hs
  apply h.no_cost hf (by rw [mem_symbols]; simp [hn])
  intro p hp
  obtain ⟨a,b,_,he⟩ := Finset.card_eq_two.mp (mem_low.mp hp)
  have ha : p ∈ R a := mem_supp.mp (by rw [he]; simp)
  have hbp : p ∈ R b := mem_supp.mp (by rw [he]; simp)
  obtain ⟨u,hu,hx,hy⟩ := listed_all (h.reg a)
  obtain ⟨v,hv',hx',hy'⟩ := listed_all (h.reg b)
  have huL := pool_mem h hb hp ha hu hx hy
  have hvL := pool_mem h hb hp hbp hv' hx' hy'
  have hz := List.all_eq_true.mp hc p (pointList_full p)
  simp only [checkPoint,low_bits h hv hp,Bool.not_true,Bool.false_or] at hz
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp hz u huL) v hvL
  have hmiss := low_missed h he hy hy'
  simp only [pairOK,hmiss,Bool.not_true,Bool.false_or,Bool.or_eq_true] at hpair
  rcases hpair with hpay | hpay
  · exact pays_cost h hv ha hx hy hpay
  · exact pays_cost h hv hbp hx' hy' hpay

theorem restricted_impossible {R : Family} {G : Finset J} (h : Restricted R G) : False := by
  obtain ⟨p,hp⟩ := h.has_low
  obtain ⟨a,b,_,hs⟩ := Finset.card_eq_two.mp (mem_low.mp hp)
  have ha : p ∈ R a := mem_supp.mp (by rw [hs]; simp)
  obtain ⟨e,he,he'⟩ := normalize (R a) (h.reg a) p ha
  have hh := h.relabel e
  have h0 : 0 ∈ low (e.act R) := by
    rw [← he,mem_low,e.deg_act]
    exact mem_low.mp hp
  have hs' : supp (e.act R) 0 = {a,b} := by rw [← he,e.supp_act,hs]
  obtain ⟨t,ht,hte⟩ := classify_watch hh he' hs' h0
  rw [hte] at hh
  exact watch_impossible hh ht

set_option maxHeartbeats 3200000 in
theorem solution :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let z := fun (x : Fin 25) (j : Fin 30) => (M.getD x.val 0).testBit j.val = false
    let C := fun A : Finset (Fin 25) => Finset.univ.filter fun j => ∀ x ∈ A, z x j
    let a := fun A : Finset (Fin 25) => A.card * (C A).card
    ∀ R : Fin 12 → Finset (Fin 25), (∀ i, 51 ≤ a (R i)) →
      let ok := fun x j => ∃ i, x ∈ R i ∧ j ∈ C (R i)
      ∀ A B : Finset (Fin 25), 6 ≤ A.card → A.card ≤ B.card → a A ≤ 50 → a B ≤ 50 →
        (∀ x j, z x j → ok x j ∨ x ∈ A ∧ j ∈ C A ∨ x ∈ B ∧ j ∈ C B) → ¬ (9 ≤ (C A ∪ C B).card ∧ 3 ≤ (A ∩ B).card ∧ 22 ≤ A.card + B.card ∧
        A.card ≤ 7 ∧ 15 ≤ B.card ∧ 7 ≤ (C A).card ∧ (C B).card ≤ 2) → ¬ (A.card ≤ 7) → False := by
  intro M z C a R hbig ok A B _h6 hab ha hb hfull _hfirst hlast
  have hc : ∀ S, C S = cols S := by
    intro S
    ext j
    rw [mem_cols]
    exact (mem_filter.trans (and_iff_right (mem_univ j)))
  have hr : regular R := by
    intro k
    apply large_oval
    rw [← hc]
    exact hbig k
  have h : Completion R A B := by
    intro p j hj
    rcases hfull p j hj with ⟨k,hp,hj'⟩ | ⟨hp,hj'⟩ | ⟨hp,hj'⟩
    · exact Or.inl ⟨k,hp,by rw [← hc]; exact hj'⟩
    · exact Or.inr (Or.inl ⟨hp,by rw [← hc]; exact hj'⟩)
    · exact Or.inr (Or.inr ⟨hp,by rw [← hc]; exact hj'⟩)
  exact restricted_impossible (restrict_cover hr h (by omega) hab
    (by rw [← hc]; exact ha) (by rw [← hc]; exact hb))

end Dozen

set_option maxHeartbeats 3200000 in
theorem OG.S467f15e0a9db263870aa4ba4f769821d : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z := fun (x : Fin 25) (j : Fin 30) => (M.getD x.val 0).testBit j.val = false
let C := fun A : Finset (Fin 25) => Finset.univ.filter fun j => ∀ x ∈ A, z x j
let a := fun A : Finset (Fin 25) => A.card * (C A).card
∀ R : Fin 12 → Finset (Fin 25), (∀ i, 51 ≤ a (R i)) →
  let ok := fun x j => ∃ i, x ∈ R i ∧ j ∈ C (R i)
  ∀ A B : Finset (Fin 25), 6 ≤ A.card → A.card ≤ B.card → a A ≤ 50 → a B ≤ 50 →
    (∀ x j, z x j → ok x j ∨ x ∈ A ∧ j ∈ C A ∨ x ∈ B ∧ j ∈ C B) → ¬ (9 ≤ (C A ∪ C B).card ∧ 3 ≤ (A ∩ B).card ∧ 22 ≤ A.card + B.card ∧
    A.card ≤ 7 ∧ 15 ≤ B.card ∧ 7 ≤ (C A).card ∧ (C B).card ≤ 2) → ¬ (A.card ≤ 7) → False := by
  exact Dozen.solution
