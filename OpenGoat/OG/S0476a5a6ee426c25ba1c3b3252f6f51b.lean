import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
The accounting is local to a point of degree three. A set of six points
with nine free columns will be called an oval. Each of the thirteen ovals
has a budget of four units and pays the same integral amount to all its
fully covered points of degree three. We show that each such point receives
at least seven units.
-/

namespace Oval13

open Finset

abbrev P := Fin 25
abbrev J := Fin 30
abbrev K := Fin 13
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
    (localProof : ∀ p s, p ∈ s → oval s → localBound p s) : (goods R).card ≤ 7 := by
  have point : ∀ p ∈ goods R, 7 ≤ ∑ k ∈ supp R p, rate (load R k) := by
    intro p hp
    have hg := mem_goods.mp hp
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hg.1
    have ha : p ∈ R a := mem_supp.mp (by rw [he]; simp)
    have h := localProof p (R a) ha (hR a) R hR hg a b c he rfl
    rw [he, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
    simpa only [enough, Nat.add_assoc] using h
  have total : (goods R).card * 7 ≤ 52 := by
    calc
      _ = ∑ _p ∈ goods R, 7 := by simp
      _ ≤ ∑ p ∈ goods R, ∑ k ∈ supp R p, rate (load R k) := sum_le_sum point
      _ = ∑ k : K, ∑ p ∈ served R k, rate (load R k) := by
        simp only [supp, served, sum_filter]
        rw [sum_comm]
      _ = ∑ k : K, load R k * rate (load R k) := by simp [load]
      _ ≤ ∑ _k : K, 4 := sum_le_sum (fun k _ => budget (load R k))
      _ = 52 := by simp [K]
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

def scan (cat : Cat) : List P → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, x, y, _ => cat.contains (x,y)
  | [], _+1, _, _, _ => true
  | p :: ps, n+1, x, y, d =>
    scan cat ps (n+1) x y d &&
      (hit p &&& d != 0 ||
        scan cat ps n (x ||| 2 ^ p.val) (y ||| hit p) (d ||| (hit p &&& y)))
termination_by structural ps => ps

def Listed (cat : Cat) (A : Row) : Prop :=
  ∃ w ∈ cat, row w.1 = A ∧ avoid w.2 = cols A

theorem scan_sound (cat : Cat) (A : Row) (hA : oval A)
    (ps : List P) (s : Row) (hs : s ⊆ A) (hl : ∀ q ∈ A, q ∉ s → q ∈ ps)
    (n : ℕ) (hn : n + s.card = 6) (x y d : ℕ) (hst : State s x y d)
    (h : scan cat ps n x y d = true) : Listed cat A := by
  have finish (s : Row) (hs : s ⊆ A) (hn : 0 + s.card = 6)
      (x y d : ℕ) (hst : State s x y d) (ps : List P)
      (h : scan cat ps 0 x y d = true) : Listed cat A := by
    have he : s = A := eq_of_subset_of_card_le hs (by rw [hA.1]; omega)
    simp only [scan, List.contains_iff_mem] at h
    exact ⟨(x,y),h,hst.1.trans he,hst.2.1.trans (congrArg cols he)⟩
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
theorem scanned : scan catalog rest 5 1 34636833 0 = true := by
  decide +kernel

theorem origin_catalog {A : Row} (ha : oval A) (h0 : 0 ∈ A) : Listed catalog A := by
  have hr : ∀ i : P, i ≠ 0 → i ∈ rest := by decide +kernel
  have init : State {0} 1 34636833 0 := by
    unfold State
    decide +kernel
  exact scan_sound catalog A ha rest {0} (singleton_subset_iff.mpr h0)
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



/-!
With thirteen ovals the same accounting proves that at most seven
points of degree three can be fully covered.
-/

theorem seven {R : Family} (hR : regular R) : (goods R).card ≤ 7 :=
  count_bound R hR (reduce_to_anchor anchor_bound)

def deg (R : Family) (p : P) := (supp R p).card
def light (R : Family) := (univ : Row).filter (fun p => deg R p = 3)
def gap (R : Family) (p : P) (j : J) : Prop :=
  free p j ∧ ∀ k, p ∈ R k → j ∉ cols (R k)
instance (R : Family) (p : P) (j : J) : Decidable (gap R p j) := by
  unfold gap
  infer_instance

def badCols (R : Family) := (univ : Finset J).filter (fun j => ∃ p, gap R p j)
def badRows (R : Family) := (univ : Row).filter (fun p => ∃ j, gap R p j)
def rectangle (R : Family) : Prop :=
  ∀ p j q l, gap R p j → gap R q l → free p l

@[simp] theorem mem_light {R : Family} {p : P} :
    p ∈ light R ↔ deg R p = 3 := by simp [light]

@[simp] theorem mem_badCols {R : Family} {j : J} :
    j ∈ badCols R ↔ ∃ p, gap R p j := by simp [badCols]

@[simp] theorem mem_badRows {R : Family} {p : P} :
    p ∈ badRows R ↔ ∃ j, gap R p j := by simp [badRows]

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

theorem Rename.gap_act (e : Rename) (R : Family) (p : P) (j : J) :
    gap (e.act R) (e.pt p) (e.ln j) ↔ gap R p j := by
  simp only [gap,act,e.geom,e.mem_push,e.mem_col]

theorem Rename.ln_mem (e : Rename) (j : J) (s : Finset J) :
    e.ln j ∈ s.map e.ln.toEmbedding ↔ j ∈ s := Finset.mem_map' e.ln.toEmbedding

theorem Rename.badCols_act (e : Rename) (R : Family) :
    badCols (e.act R) = (badCols R).map e.ln.toEmbedding := by
  ext j
  obtain ⟨j,rfl⟩ := e.ln.surjective j
  rw [mem_badCols,e.ln_mem,mem_badCols]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨p,rfl⟩ := e.pt.surjective p
    exact ⟨p,(e.gap_act R p j).mp hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨e.pt p,(e.gap_act R p j).mpr hp⟩

theorem Rename.rect_act (e : Rename) {R : Family} (h : rectangle R) : rectangle (e.act R) := by
  intro p j q l
  obtain ⟨p,rfl⟩ := e.pt.surjective p
  obtain ⟨q,rfl⟩ := e.pt.surjective q
  obtain ⟨j,rfl⟩ := e.ln.surjective j
  obtain ⟨l,rfl⟩ := e.ln.surjective l
  rw [e.gap_act,e.gap_act,e.geom]
  exact h p j q l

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

theorem degree_sum {R : Family} (hR : regular R) : ∑ p : P, deg R p = 78 := by
  rw [incidence_sum]
  simp [fun k => (hR k).1, K]

theorem many_light {R : Family} (hR : regular R) (h : ∀ p, 3 ≤ deg R p) :
    22 ≤ (light R).card := by
  have hh : (∑ _p : P, (4 : ℕ)) ≤
      ∑ p : P, (deg R p + if p ∈ light R then 1 else 0) := by
    apply sum_le_sum
    intro p _
    specialize h p
    simp only [mem_light]
    split <;> omega
  rw [sum_add_distrib,degree_sum hR,← sum_filter] at hh
  have he : univ.filter (fun p => p ∈ light R) = light R := by ext; simp
  rw [he] at hh
  simp [P] at hh
  omega

theorem exists_light_oval {R : Family} (hR : regular R) (h : 22 ≤ (light R).card) :
    ∃ a : K, R a ⊆ light R := by
  by_contra! hno
  have hsum : ∑ p ∈ light R, deg R p = (light R).card * 3 := by
    calc
      _ = ∑ _p ∈ light R, 3 := sum_congr rfl (fun p hp => mem_light.mp hp)
      _ = _ := by simp
  rw [incidence_sum] at hsum
  have bound : ∑ k : K, #(light R ∩ R k) ≤ ∑ _k : K, (5 : ℕ) := by
    apply sum_le_sum
    intro k _
    have hs : light R ∩ R k ⊆ R k := inter_subset_right
    have ht := card_le_card hs
    by_contra! h6
    have hcard := (hR k).1
    have he := eq_of_subset_of_card_le hs (by omega)
    exact hno k (by rw [← he]; exact inter_subset_left)
  rw [hsum] at bound
  simp [K] at bound
  omega

theorem full_of_not_bad {R : Family} {p : P} (h : p ∉ badRows R) :
    ∀ j, free p j → ∃ k, p ∈ R k ∧ j ∈ cols (R k) := by
  intro j hj
  by_contra! hn
  exact h (mem_badRows.mpr ⟨j,hj,hn⟩)

theorem deg_full {R : Family} (hR : regular R) {p : P} (h : p ∉ badRows R) :
    3 ≤ deg R p := by
  have hs : (univ : Finset J) \ lines p ⊆ (supp R p).biUnion (fun k => cols (R k)) := by
    intro j hj
    have hp : free p j := by simpa using hj
    obtain ⟨k,hk,hj⟩ := full_of_not_bad h j hp
    exact mem_biUnion.mpr ⟨k,mem_supp.mpr hk,hj⟩
  have hc : #((univ : Finset J) \ lines p) = 24 := by
    rw [card_sdiff_of_subset (subset_univ _),six,card_univ]
    decide
  have hh : 24 ≤ deg R p * 9 := by
    calc
      24 = _ := hc.symm
      _ ≤ _ := card_le_card hs
      _ ≤ ∑ k ∈ supp R p, (cols (R k)).card := card_biUnion_le
      _ = _ := by simp [fun k => (hR k).2, deg]
  omega

theorem bad_weight {R : Family} (hR : regular R) (d : ℕ) (h : ∀ p, 4 ≤ deg R p + d) :
    15 ≤ (badRows R).card * d := by
  have hh : (∑ _p : P, (4 : ℕ)) ≤ ∑ p : P,
      (deg R p + (if p ∈ goods R then 1 else 0) + if p ∈ badRows R then d else 0) := by
    apply sum_le_sum
    intro p _
    specialize h p
    by_cases hn : p ∈ badRows R
    · rw [ite_eq_left hn]; omega
    · rw [ite_eq_right hn]
      have hd := deg_full hR hn
      by_cases hg : deg R p = 3
      · have hp : p ∈ goods R := mem_goods.mpr ⟨hg,full_of_not_bad hn⟩
        rw [ite_eq_left hp]; omega
      · omega
  rw [sum_add_distrib,sum_add_distrib,degree_sum hR] at hh
  have hcards : ∀ (s : Row) (k : ℕ), (∑ p : P, if p ∈ s then k else 0) = s.card * k := by
    intro s k
    rw [← sum_filter]
    have he : univ.filter (fun p => p ∈ s) = s := by ext; simp
    simp [he]
  rw [hcards,hcards] at hh
  have hb := seven hR
  simp [P] at hh
  omega


/-!
Two distinct degree-three points cannot share two ovals when at most
two columns are defective. The third oval through one point meets
at least three lines of the pencil through the other. At least two
of these are free at the first point and therefore defective.
Reversing the roles gives two further, distinct defective columns.
-/

theorem three_lines (q : P) {s : Row} (h : oval s) :
    3 ≤ (lines q \ cols s).card := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < s.card by rw [h.1]; decide)
  obtain ⟨e,_,he⟩ := normalize s h p hp
  have hi : (lines q \ cols s).map e.ln.toEmbedding =
      lines (e.pt q) \ cols (e.push s) := by
    ext j
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    rw [e.ln_mem, mem_sdiff, mem_sdiff,
      mem_lines, mem_lines, e.geom, e.mem_col]
  have hnum : ∀ t : P, 3 ≤ (lines t \ cols (row anchor)).card := by decide +kernel
  rw [← card_map e.ln.toEmbedding, hi, he]
  exact hnum _

theorem third_index {R : Family} {p : P} {a b : K} (hp : deg R p = 3)
    (ha : p ∈ R a) (hb : p ∈ R b) (hne : a ≠ b) :
    ∃ c : K, supp R p = {a,b,c} ∧ c ≠ a ∧ c ≠ b := by
  have h1 := mem_supp.mpr ha
  have h2 := mem_erase.mpr ⟨hne.symm,mem_supp.mpr hb⟩
  have hc : (((supp R p).erase a).erase b).card = 1 := by
    unfold deg at hp
    rw [card_erase_of_mem h2,card_erase_of_mem h1,hp]
  obtain ⟨c,he⟩ := card_eq_one.mp hc
  have hh : c ∈ ((supp R p).erase a).erase b := by rw [he]; simp
  obtain ⟨hcb,hh⟩ := mem_erase.mp hh
  refine ⟨c,?_,(mem_erase.mp hh).1,hcb⟩
  rw [← he,insert_erase h2,insert_erase h1]

theorem two_gaps {R : Family} (hR : regular R) {p q : P} {a b : K}
    (hp : deg R p = 3) (hpq : p ≠ q) (hab : a ≠ b)
    (hpa : p ∈ R a) (hpb : p ∈ R b) (hqa : q ∈ R a) (hqb : q ∈ R b) :
    2 ≤ #(badCols R ∩ (lines q \ lines p)) := by
  obtain ⟨c,hc,_,_⟩ := third_index hp hpa hpb hab
  have hs : (lines q \ cols (R c)) \ lines p ⊆ badCols R ∩ (lines q \ lines p) := by
    intro j hj
    obtain ⟨hj,hjp⟩ := mem_sdiff.mp hj
    obtain ⟨hjq,hjc⟩ := mem_sdiff.mp hj
    refine mem_inter.mpr ⟨mem_badCols.mpr ⟨p,?_,?_⟩,mem_sdiff.mpr ⟨hjq,hjp⟩⟩
    · simpa using hjp
    · intro k hk
      have hh := mem_supp.mpr hk
      simp only [hc,mem_insert,mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact fun hz => (mem_lines.mp hjq) (mem_cols.mp hz q hqa)
      · exact fun hz => (mem_lines.mp hjq) (mem_cols.mp hz q hqb)
      · exact hjc
  have hi : (lines q \ cols (R c)) ∩ lines p ⊆ lines q ∩ lines p := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨(mem_sdiff.mp h1).1,h2⟩
  have ha := card_le_card hi
  rw [pairCount q p hpq.symm] at ha
  have hh := card_sdiff_add_card_inter (lines q \ cols (R c)) (lines p)
  have hc3 := three_lines q (hR c)
  have hh' := card_le_card hs
  omega

theorem unique_light {R : Family} (hR : regular R) (hf : (badCols R).card ≤ 2)
    {p q : P} {a b : K} (hp : deg R p = 3) (hq : deg R q = 3) (hab : a ≠ b)
    (hpa : p ∈ R a) (hpb : p ∈ R b) (hqa : q ∈ R a) (hqb : q ∈ R b) : p = q := by
  by_contra hn
  have h1 := two_gaps hR hp hn hab hpa hpb hqa hqb
  have h2 := two_gaps hR hq (Ne.symm hn) hab hqa hqb hpa hpb
  have he : badCols R ∩ (lines q \ lines p) = badCols R :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < #(badCols R ∩ (lines p \ lines q)) by omega)
  obtain ⟨hjt,hj⟩ := mem_inter.mp hj
  rw [← he] at hjt
  exact (mem_sdiff.mp hj).2 (mem_sdiff.mp (mem_inter.mp hjt).2).1

theorem distributes {R : Family} (hR : regular R) (hf : (badCols R).card ≤ 2)
    {a : K} (hl : R a ⊆ light R) {b : K} (hab : a ≠ b) :
    ∃ p ∈ R a, p ∈ R b := by
  let U := fun p => (supp R p).erase a
  have hd : (R a : Set P).PairwiseDisjoint U := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨hka,hpk⟩ := mem_erase.mp hk
    have hqk := (mem_erase.mp hk').2
    exact hpq (unique_light hR hf (mem_light.mp (hl hp)) (mem_light.mp (hl hq))
      hka.symm hp (mem_supp.mp hpk) hq (mem_supp.mp hqk))
  have hc : ((R a).biUnion U).card = 12 := by
    rw [card_biUnion hd]
    calc
      _ = ∑ _p ∈ R a, 2 := by
        apply sum_congr rfl
        intro p hp
        have h3 := mem_light.mp (hl hp)
        unfold deg at h3
        rw [show U p = (supp R p).erase a from rfl, card_erase_of_mem (mem_supp.mpr hp), h3]
      _ = _ := by simp [(hR a).1]
  have hs : (R a).biUnion U ⊆ univ.erase a := by
    intro k hk
    obtain ⟨p,_,hpk⟩ := mem_biUnion.mp hk
    exact mem_erase.mpr ⟨(mem_erase.mp hpk).1,mem_univ _⟩
  have he : (R a).biUnion U = univ.erase a :=
    eq_of_subset_of_card_le hs (by rw [hc,card_erase_of_mem (mem_univ _)]; decide)
  have hb : b ∈ (R a).biUnion U := by rw [he]; exact mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  obtain ⟨p,hp,hb⟩ := mem_biUnion.mp hb
  exact ⟨p,hp,mem_supp.mp (mem_erase.mp hb).2⟩

theorem intersects_once {R : Family} (hR : regular R) (hf : (badCols R).card ≤ 2)
    {a b : K} (hl : R a ⊆ light R) (hab : a ≠ b) {p : P} (hpa : p ∈ R a) (hpb : p ∈ R b) :
    R b ∩ R a = {p} := by
  ext q
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hqb,hqa⟩
    exact unique_light hR hf (mem_light.mp (hl hqa)) (mem_light.mp (hl hpa))
      hab hqa hqb hpa hpb
  · rintro rfl
    exact ⟨hpb,hpa⟩


/-!
Normalize the all-light oval to the anchor. Each of the remaining
twelve ovals has a unique point on it. At each anchor point there are
seventy oval candidates meeting the anchor exactly there.

For a proposed missing-column pair, one of seven target cells has no
possible cover. A target certificate is an antichain of sets of lines.
Whenever a pair through an anchor point covers the target, some set in
that antichain is entirely missed at the anchor point. We check the
antichains directly and independently check the obstruction for each
pair of missing columns.
-/

def basePts : List P := [0,1,5,6,13,23]
def exterior : List P := [2,3,4,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22,24]

theorem basePts_exact : ∀ p : P, p ∈ row anchor ↔ p ∈ basePts := by decide +kernel
theorem exterior_full : ∀ p : P, p ∉ row anchor → p ∈ exterior := by decide +kernel

def candidates (q : P) : Cat := match q.val with
  | 0 => [
    (5513,266186221),(5893,257670589),(6801,261748599),(21257,263568829),(100881,530306995),
    (104453,466876327),(164241,396218109),(168201,529919917),(184337,465432245),(199685,467574695),
    (202761,462929711),(280321,528326073),(295697,398057401),(311817,515765689),(313361,465426107),
    (328965,528129455),(396297,452771631),(409873,524082877),(410629,444506045),(530049,534363509),
    (557701,383514101),(561297,534374133),(594437,525579767),(656521,517779325),(660497,459140981),
    (787081,385725821),(803849,452771321),(1053321,798864765),(1442177,935108333),(1593349,997700853),
    (2136081,999945911),(2167813,995868071),(2377737,985446331),(3146121,664583663),(3152001,798865127),
    (3164177,733804275),(3473417,868136427),(3735557,861844983),(3948545,998028539),(4247561,1001776573),
    (4342801,998035381),(4489857,918148605),(5243537,666752885),(5263873,792065525),(5505161,935130477),
    (5636113,859627389),(6311953,725477303),(6393857,1002169767),(6586377,851309999),(6619141,863696303),
    (16778885,786144757),(16845841,1004199731),(16876289,932437435),(16926725,989241015),(17826181,668900605),
    (17826569,664255993),(17957009,933158517),(18024449,999726967),(18415625,869711227),(18481157,869711605),
    (18877445,718978999),(18891785,721333691),(18940169,933146043),(18972689,865857459),(19398789,920304887),
    (19465217,1004187123),(20988933,721345973),(21004805,921951669),(21151745,985124789),(21168145,868142903)]
  | 1 => [
    (18054,251600343),(18834,263053022),(19210,263569370),(20874,263040510),(99462,535518663),
    (115730,468668371),(150146,515743702),(180370,532500183),(197266,398417750),(213510,527900630),
    (268674,531218158),(297234,531225339),(328070,401317358),(331914,531578222),(332806,460013039),
    (393866,381501310),(399370,465419118),(560146,468319187),(574474,451800539),(590598,393461214),
    (606474,535277018),(610310,459783670),(657930,519420766),(673798,452443862),(789514,451787643),
    (790790,527153406),(792594,468318846),(1099794,1001250515),(1131526,997137879),(1315850,1005402479),
    (2114186,784154078),(2248722,993881846),(2884354,930724346),(3146506,666745307),(3150854,729758183),
    (3163650,796736979),(3309586,868055767),(3440650,868055531),(3543042,993868527),(4197010,800710486),
    (4230150,988535751),(4292994,934006223),(4723730,996797303),(5245970,737008471),(5249034,732298095),
    (5275914,933624271),(5341190,870833607),(5374482,926800727),(5408770,1001774023),(6291850,666758606),
    (6292242,658111454),(6455306,851307471),(6816262,914094550),(6849538,989456855),(6946834,863890390),
    (16863242,1000812030),(17105538,935009662),(17307654,1004780278),(17846278,736574711),(17940482,1000824307),
    (18120722,867130107),(18153482,867122555),(18875014,653999606),(18894978,801058038),(19137034,918501882),
    (19660806,855357694),(20977682,732691318),(21037202,934006646),(21528582,853801463),(21565442,1004793206)]
  | 5 => [
    (3372,267303823),(5684,259750837),(17580,250494941),(17720,267317145),(53424,531588853),
    (84264,531021723),(114744,531589019),(117280,498595731),(149028,511655829),(164396,385317789),
    (217632,490160055),(267556,527154093),(295480,398422969),(299060,535524029),(301344,497810095),
    (331040,501923755),(333984,497792879),(394284,519977901),(398880,494877501),(542884,518960855),
    (557236,401340117),(593056,501923671),(607520,493793243),(672928,486453205),(786740,392887037),
    (1065140,804157141),(1376424,934164335),(1656864,1038530515),(1704228,930527965),(2196016,935032723),
    (2311200,1031679895),(3164320,767473367),(3228192,1027553235),(3342496,901660615),(3539232,893303535),
    (4195636,795540381),(4298784,1034155943),(4358440,934800269),(4751908,921957333),(4784304,938141527),
    (5243064,665778013),(5243180,669449165),(5310624,1034876743),(5767220,930018261),(5898784,897055573),
    (6292020,662434711),(6294564,788200327),(6326816,1018950551),(6389920,901507015),(6488352,893317007),
    (16961568,1035431605),(17072432,934017721),(17170984,918502205),(17566752,1022016379),(17844512,765902587),
    (17846432,766459637),(17961504,1035418485),(18087992,934181753),(18219168,901660285),(18612512,904837881),
    (18877984,754695091),(19021984,1019096823),(19138848,1035647675),(19169824,884702139),(20971832,665775037),
    (20976688,803990325),(20978208,766769975),(21008672,1034152893),(21135904,884472757),(21496992,1022029685)]
  | 6 => [
    (3416,265092027),(6476,264764334),(6744,266203966),(18644,267310838),(38216,533588399),
    (86596,527922614),(102476,533165487),(103616,500133351),(136784,526220087),(167488,484301751),
    (170304,500562607),(197204,392126390),(280912,535617210),(298304,502127531),(312896,486366651),
    (327884,401503726),(344148,527325118),(345408,493804987),(393556,394189502),(530640,533591670),
    (577728,502129911),(590040,399435646),(662080,500562806),(788568,535622522),(805056,485291774),
    (1147076,936334823),(1611840,1036382967),(2101844,794784694),(2266176,1037921191),(2392648,922579387),
    (2752848,928836350),(3151424,761100791),(3182784,1037923559),(3703360,903737843),(3932480,897382651),
    (4522308,930012590),(4590656,1023204143),(4804672,1030219254),(4980936,921499006),(5246144,770498407),
    (5506368,1030543855),(5570752,904844655),(5771840,1031139703),(6296896,763226543),(6312512,763229622),
    (6553676,922677678),(6684992,897383342),(6832320,1023206902),(7078464,880669182),(16779604,802085566),
    (16892992,1039093171),(16941636,920083383),(16974032,937316214),(17367368,935783930),(17826004,667836151),
    (17828944,802085747),(17892544,1036934519),(17924672,903306739),(18383168,902297851),(18874712,668920762),
    (18874956,652179902),(18908736,1021278643),(19005524,937327286),(19529920,887025398),(20971852,669448638),
    (20989120,753847799),(20990020,786882486),(21053760,1038536126),(21105216,1022876470),(21561536,904850806)]
  | 13 => [
    (10004,257678301),(10644,266002142),(12952,262109052),(25228,251622876),(42628,517692893),
    (76432,530306910),(107904,500944335),(109312,496230363),(156048,532598492),(173068,450853837),
    (204952,530476894),(207232,496951246),(320128,482301437),(340608,498824574),(417812,461266684),
    (537348,525597180),(565772,517468637),(567040,500955609),(600088,467597146),(663828,526318300),
    (664600,467594077),(665612,450296798),(798740,461107964),(1093644,1003975149),(1171968,1035425243),
    (1188884,996039645),(1222912,1033362127),(2187288,1002334170),(2207872,1033594351),(2631700,1004204766),
    (2696448,1029369307),(3154956,736000463),(3155992,731837403),(3252232,1000306123),(3452928,968847599),
    (3497984,960394747),(4415744,1027002334),(4532352,1035655022),(4743180,989263324),(4993536,1031532924),
    (5252356,796842445),(5268224,758635997),(5449728,968286031),(5645312,964615021),(6301708,721351630),
    (6316168,784262622),(6365568,1035660750),(6631424,960230894),(6905856,964617694),(7086084,981135870),
    (16920600,1000303484),(17081856,1023105529),(17195136,1019109116),(17346816,1037297917),(17835032,736000889),
    (17838600,798456189),(17867520,1033361913),(18001920,966228733),(18145280,968842489),(18227216,1002330749),
    (18884880,798685946),(18887040,765193470),(19440640,953936379),(19671040,955972346),(20984576,766769660),
    (20996480,767479292),(21242496,1018944892),(21374976,952032126),(21635080,989260668),(21767168,955971965)]
  | 23 => [
    (8438808,1005416345),(8460300,1002944430),(8490240,1036771211),(8585988,928489374),(8671252,997160636),
    (8799744,1014833085),(8946064,935980765),(9044616,920502108),(9064704,1031122684),(9181312,1038726782),
    (9437848,668825437),(9440640,768450511),(9442440,801980269),(9455360,763207641),(9470100,936335069),
    (9535500,868710351),(9569920,1037901661),(9601408,903732941),(9748496,1005410041),(9835520,964509549),
    (9994264,869136345),(10012672,971372251),(10029064,1002944347),(10093312,894812125),(10244096,963491581),
    (10486412,652163038),(10489600,769245083),(10492288,769244910),(10504712,788379546),(10551828,928741278),
    (10584088,870279067),(10650632,987590543),(10682380,870268814),(10687488,962539439),(10817540,997930926),
    (10899456,964509374),(11012736,1020901342),(11076352,895205338),(11141504,903720670),(11290624,956151546),
    (12583700,662429596),(12600592,795725725),(12601356,719845278),(12603416,737011644),(12617088,1038733261),
    (12683268,1004787599),(12731136,1031135132),(12764160,956157853),(12880896,954851247),(12910612,862705598),
    (12916736,971765550),(13107352,938338140),(13156360,988145629),(13369984,888797052),(13373456,996800380),
    (25166228,667672316),(25170968,735014717),(25172228,801357502),(25186316,736575420),(25234176,1037279162),
    (25265168,1003179963),(25297420,920076220),(25366536,1003958078),(25460756,871063229),(25478144,955211705),
    (25496576,971743035),(25559680,889134972),(25575428,989798076),(25694592,1036758780),(25761792,969129854)]
  | _ => []

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem scans_ok : basePts.all (fun p =>
    scan (candidates p) exterior 5 (2 ^ p.val) (hit p) 0) = true := by decide +kernel

theorem candidate_complete {s : Row} {p : P} (hs : oval s)
    (hp : p ∈ row anchor) (he : s ∩ row anchor = {p}) : Listed (candidates p) s := by
  have hm : p ∈ s := (mem_inter.mp (show p ∈ s ∩ row anchor by rw [he]; simp)).1
  have h0 : State ∅ 0 0 0 := by unfold State; decide +kernel
  have init : State {p} (2 ^ p.val) (hit p) 0 := by
    simpa using h0.extend p (notMem_empty _)
  have hc := List.all_eq_true.mp scans_ok p ((basePts_exact p).mp hp)
  refine scan_sound _ s hs exterior {p} (singleton_subset_iff.mpr hm) ?_ 5 (by simp) _ _ _ init hc
  intro q hq hne
  apply exterior_full
  intro hn
  exact hne (he ▸ mem_inter.mpr ⟨hq,hn⟩)

def subMask (x y : ℕ) := (x &&& y == x)
def duo (j k : J) := 2 ^ j.val ||| 2 ^ k.val
def needed (p : P) := 779611755 ^^^ hit p
def misses (p : P) (u v : ℕ × ℕ) := needed p &&& (u.2 &&& v.2)

theorem subMask_trans {x y z : ℕ} (h : subMask x y = true)
    (h' : subMask y z = true) : subMask x z = true := by
  simp only [subMask,beq_iff_eq] at h h' ⊢
  calc
    _ = (x &&& y) &&& z := by rw [h]
    _ = x &&& (y &&& z) := Nat.and_assoc _ _ _
    _ = x := by rw [h',h]

theorem subMask_of_bits {x y : ℕ} (hx : x < 2 ^ 30)
    (h : ∀ j : J, x.testBit j.val = true → y.testBit j.val = true) :
    subMask x y = true := by
  rw [subMask,beq_iff_eq]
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

theorem duo_spec (i j k : J) : (duo j k).testBit i.val = true ↔ i ∈ ({j,k} : Finset J) := by
  rw [duo,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,← Fin.ext_iff,← Fin.ext_iff,mem_insert,mem_singleton]
  exact or_congr eq_comm eq_comm

theorem needed_spec : ∀ p ∈ basePts, needed p < 2 ^ 30 ∧
    ∀ j : J, (needed p).testBit j.val = true → free p j ∧ j ∉ cols (row anchor) := by
  decide +kernel

theorem misses_sub {R : Family} {a b c : K} {p : P} {u v : ℕ × ℕ} {j k : J}
    (ha : R a = row anchor) (hp : p ∈ row anchor) (hs : supp R p = {a,b,c})
    (hu : avoid u.2 = cols (R b)) (hv : avoid v.2 = cols (R c))
    (hf : badCols R ⊆ {j,k}) : subMask (misses p u v) (duo j k) = true := by
  obtain ⟨hlt,hspec⟩ := needed_spec p ((basePts_exact p).mp hp)
  apply subMask_of_bits (lt_of_le_of_lt Nat.and_le_left hlt)
  intro l hl
  change (needed p &&& (u.2 &&& v.2)).testBit l.val = true at hl
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true] at hl
  obtain ⟨h0,h1,h2⟩ := hl
  obtain ⟨hf',hno⟩ := hspec l h0
  apply (duo_spec l j k).mpr
  apply hf
  refine mem_badCols.mpr ⟨p,hf',?_⟩
  intro i hi
  have hh := mem_supp.mpr hi
  simp only [hs,mem_insert,mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · rwa [ha]
  · rw [← hu,mem_avoid]; simp [h1]
  · rw [← hv,mem_avoid]; simp [h2]

structure Target where
  p : P
  j : J
  forbidden : List ℕ

def coversTarget (t : Target) (r : ℕ × ℕ) :=
  r.1.testBit t.p.val && !r.2.testBit t.j.val

def validTarget (t : Target) :=
  decide (free t.p t.j) && !anchor.testBit t.p.val &&
    basePts.all (fun p => (candidates p).all (fun u =>
      !coversTarget t u || (candidates p).all (fun v =>
        t.forbidden.any (fun m => subMask m (misses p u v)))))

def refutes (g : ℕ) (t : Target) :=
  !g.testBit t.j.val && t.forbidden.all (fun m => !subMask m g)

def targets : List Target := [
  ⟨21,28,[
    536870912,134217728,2,40960,68157440,8200,37748736,67109888,33685504,8256,
    4202496,1050624,33824768,2560,67141640,73728,67108928,16896,1310720,264200,
    67108896,262145,2080,35651584,67108865,33554433,32832,34619392,100696064,100925440,
    33817088,133128,67143680,1056800,3178496,33816640,100671488,4326400,67110920,5275648,
    2099208,33556488,1114144,272384,2049,67125248,33818624,4292608,2359296,67592,
    4325408,393216,67174912,33636352,2106368,279552,141312,100665344,1115136,5308416]⟩,
  ⟨19,19,[
    32768,262144,64,536879104,4325376,8224,1114112,132096,67174400,8194,
    1056768,4196352,2049,134291456,537002016,33562624,16385,134219808,138412032,131080,
    136314880,2056,134218240,131074,536870914,131584,4276224,134283265,67110944,66048,
    134414336,537067520,537004032,201326592,68157448,37748744,4202504,198656,571473920,134283266,
    33556512,2099232,2560,67119104,134227968,33685505,2162688,134285312,67616,147456,
    33636352,38797312,542113792,68158464,37749760,2106368,134235136,543162368,133152,204800]⟩,
  ⟨10,28,[
    134217728,536870912,1,264192,37748736,68157440,2056,33570816,67174400,2560,
    1050624,4202496,8256,67143680,33816584,133120,4227072,40968,1088,33554464,
    32770,8224,33554944,69206016,33554434,67108866,100696064,33824768,73736,262656,
    100925440,71304192,67141696,67117064,4325408,8194,33562632,2105352,5373952,33555456,
    67149824,100671488,1114144,4196384,2115584,43008,67142144,139272,75776,33685568,
    4341760,5505024,67240960,1441792,1130496,6553600,50176,100665344,2129920,98304]⟩,
  ⟨17,19,[
    262144,32768,512,134219776,1114112,4325376,2080,81920,33685504,2049,
    4196352,1056768,8194,537004032,134283296,67110912,536879136,537919488,1026,65544,
    537001986,8200,536870976,65537,134217729,131136,33562656,1180672,538968064,134291456,
    65600,134414336,537067520,68157448,37748744,2105376,198656,8256,67117088,570425344,
    67174402,1050632,73760,137363456,536881152,33564672,68173824,2228224,205520896,537001985,
    537010176,139296,72351744,139460608,67240960,536888320,204800,37765120,2115584,66560]⟩,
  ⟨17,12,[
    2048,8192,1048576,537133056,16896,2359296,1088,81920,67109888,262145,
    262208,33280,32770,134480896,538984448,33816576,131074,134218240,16385,136347648,
    16392,134217760,32776,138412032,4210688,536870913,33686528,134218754,4195328,134235136,
    536888320,69238784,536920064,201326592,67174464,67108936,570425408,262664,33570818,536871456,
    33555008,536871488,1056,4227072,2129952,2146304,327712,33554952,132608,147456,
    33620480,134218753,67403776,134512640,279552,134414336,134251520,2130944,50176,35684352]⟩,
  ⟨7,12,[
    2048,8192,536903680,67109888,1088,1048576,81920,2129920,132096,4194304,
    16385,262208,536870944,33816576,33280,134250496,1026,134217760,67141632,134480896,
    134218240,33570816,536870913,67108928,136314880,2359296,32770,32776,536888320,65537,
    536870976,16896,201326592,671219712,16392,295936,537134080,279552,134235136,50176,
    134545416,134479873,262184,671350784,262664,536887298,16416,570425344,263169,49216,
    67125248,33555008,604110856,606076928,134218753,1032,163872,1056,33686016,66560,
    98304]⟩,
  ⟨22,28,[
    536870912,134250496,33570816,34816,134479872,40960,67174400,134219776,263168,16896,
    37748736,134218752,264192,68157440,262656,134234112,2129920,8200,67142656,4227072,
    33824768,2359296,134348800,33687552,69206016,134291456,33856,33718272,311296,262152,
    114688,67125248,32808,33587202,2115584,1116160,100696064,100925440,33849344,3147776,
    2098240,169869312,4341760,136314882,136314888,138412033,32840,2105346,33800,35783680,
    67141640,33587208,100664320,49160,1114114,2099208,2099232,33564672,67119104,100665344,
    1130528,90112,8736,134144,98306,3584,33282,35782664,35790848,75776,
    67403776,163872,2106368,141312,1115136,5308416,67111936,36831232,1181696]⟩]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem targets_valid : targets.all validTarget = true := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem targets_full : ∀ j k : J, targets.any (refutes (duo j k)) = true := by decide +kernel

theorem no_light_anchor {R : Family} (hR : regular R) (hf : (badCols R).card ≤ 2)
    {a : K} (ha : R a = row anchor) (hl : R a ⊆ light R) : False := by
  obtain ⟨D,hD,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (badCols R)) hf (by decide)
  obtain ⟨j,k,_,rfl⟩ := Finset.card_eq_two.mp hc
  obtain ⟨t,ht,href⟩ := List.any_eq_true.mp (targets_full j k)
  have hval := List.all_eq_true.mp targets_valid t ht
  simp only [validTarget,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hval
  simp only [refutes,Bool.and_eq_true,Bool.not_eq_true'] at href
  have hc : ∃ b, t.p ∈ R b ∧ t.j ∈ cols (R b) := by
    by_contra! hno
    have hg : t.j ∈ badCols R := mem_badCols.mpr ⟨t.p,hval.1.1,hno⟩
    have hh := (duo_spec _ _ _).mpr (hD hg)
    exact Bool.false_ne_true (href.1.symm.trans hh)
  obtain ⟨b,hb,hbj⟩ := hc
  have hab : a ≠ b := by
    rintro rfl
    rw [ha,mem_row] at hb
    exact Bool.false_ne_true (hval.1.2.symm.trans hb)
  obtain ⟨p,hpa,hpb⟩ := distributes hR hf hl hab
  obtain ⟨c,hs,hca,_⟩ := third_index (mem_light.mp (hl hpa)) hpa hpb hab
  have hpc : p ∈ R c := mem_supp.mp (by rw [hs]; simp)
  have hp : p ∈ row anchor := ha ▸ hpa
  have heu := intersects_once hR hf hl hab hpa hpb
  have hev := intersects_once hR hf hl hca.symm hpa hpc
  rw [ha] at heu hev
  obtain ⟨u,hu,hu',hu''⟩ := candidate_complete (hR b) hp heu
  obtain ⟨v,hv,_,hv''⟩ := candidate_complete (hR c) hp hev
  rw [← hu',mem_row] at hb
  rw [← hu'',mem_avoid] at hbj
  have hcov : coversTarget t u = true := by simp [coversTarget,hb,hbj]
  have htest := List.all_eq_true.mp (List.all_eq_true.mp hval.2 p ((basePts_exact p).mp hp)) u hu
  simp only [hcov,Bool.not_true,Bool.false_or] at htest
  obtain ⟨m,hm,hm'⟩ := List.any_eq_true.mp (List.all_eq_true.mp htest v hv)
  have hs' := subMask_trans hm' (misses_sub ha hp hs hu'' hv'' hD)
  have hh := List.all_eq_true.mp href.2 m hm
  simp [hs'] at hh

theorem at_least_three {R : Family} (hR : regular R) (h : 22 ≤ (light R).card) :
    3 ≤ (badCols R).card := by
  by_contra! hf
  obtain ⟨a,ha⟩ := exists_light_oval hR h
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (R a).card by rw [(hR a).1]; decide)
  obtain ⟨e,_,he⟩ := normalize (R a) (hR a) p hp
  have hm : (badCols (e.act R)).card ≤ 2 := by rw [e.badCols_act,card_map]; omega
  apply no_light_anchor (e.regular_act hR) hm (a := a) he
  intro q hq
  obtain ⟨q,rfl⟩ := e.pt.surjective q
  rw [mem_light,e.deg_act]
  exact mem_light.mp (ha ((e.mem_push q _).mp hq))


/-!
Suppose all defective cells fit in a single rectangle. Normalize a
point of low degree to zero. A row with any defect has to be free in
all the columns missed at zero. There is only one possible such row
when the degree of zero is at most one, and at most six when it is two.
-/

def eligible (m : ℕ) := (univ : Row).filter (fun p => hit p &&& m = 0)
def centered (R : Family) : Prop :=
  (supp R 0).Nonempty → ∃ a ∈ supp R 0, R a = row anchor

theorem single_bound : (eligible required).card = 1 := by decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem double_bound : catalog.all (fun w => decide ((eligible (required &&& w.2)).card ≤ 6)) = true := by
  decide +kernel

theorem required_spec : ∀ j : J, required.testBit j.val = true →
    free 0 j ∧ j ∉ cols (row anchor) := by decide +kernel

theorem possible {R : Family} (hr : rectangle R) {m : ℕ}
    (h : ∀ j : J, m.testBit j.val = true → gap R 0 j) : badRows R ⊆ eligible m := by
  have ht : ∀ p : P, hit p < 2 ^ 30 := by decide +kernel
  intro p hp
  obtain ⟨j,hj⟩ := mem_badRows.mp hp
  refine mem_filter.mpr ⟨mem_univ _,disjoint_mask (ht p) ?_⟩
  intro l hl hh
  have hz := hr p j 0 l hj (h l hh)
  change (hit p).testBit l.val = false at hz
  simp [hl] at hz

theorem recenter {R : Family} (hR : regular R) (p : P) :
    ∃ e : Rename, e.pt p = 0 ∧ centered (e.act R) := by
  by_cases hs : (supp R p).Nonempty
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨e,he,he'⟩ := normalize (R a) (hR a) p (mem_supp.mp ha)
    refine ⟨e,he,fun _ => ⟨a,?_,he'⟩⟩
    rwa [← he,e.supp_act]
  · refine ⟨shift p,shift_ok p,?_⟩
    intro h
    rw [← shift_ok p,Rename.supp_act] at h
    exact (hs h).elim

theorem min_two {R : Family} (hR : regular R) (hr : rectangle R) (p : P) :
    2 ≤ deg R p := by
  by_contra! h
  obtain ⟨e,he,hc⟩ := recenter hR p
  have hd : (supp (e.act R) 0).card ≤ 1 := by
    rw [← he,e.supp_act]
    unfold deg at h
    omega
  have hs : badRows (e.act R) ⊆ eligible required := by
    apply possible (e.rect_act hr)
    intro j hj
    obtain ⟨hf,hn⟩ := required_spec j hj
    refine ⟨hf,?_⟩
    intro k hk
    have hm := mem_supp.mpr hk
    obtain ⟨a,ha,ha'⟩ := hc ⟨k,hm⟩
    have heq := card_le_one.mp hd k hm a ha
    rw [heq,ha']
    exact hn
  have hh := card_le_card hs
  rw [single_bound] at hh
  have hb := bad_weight (e.regular_act hR) 4 (fun _ => by omega)
  omega

theorem min_three {R : Family} (hR : regular R) (hr : rectangle R) (p : P) :
    3 ≤ deg R p := by
  by_contra! h
  have hmin := min_two hR hr p
  obtain ⟨e,he,hc⟩ := recenter hR p
  have hd : (supp (e.act R) 0).card = 2 := by
    rw [← he,e.supp_act]
    unfold deg at h hmin
    omega
  have hg := e.regular_act hR
  have hr' := e.rect_act hr
  obtain ⟨a,ha,ha'⟩ := hc (card_pos.mp (by omega))
  have he1 : ((supp (e.act R) 0).erase a).card = 1 := by rw [card_erase_of_mem ha,hd]
  obtain ⟨b,hb⟩ := card_eq_one.mp he1
  have he2 : supp (e.act R) 0 = {a,b} := by rw [← hb,insert_erase ha]
  have hmb : 0 ∈ (e.act R) b := mem_supp.mp (by rw [he2]; simp)
  obtain ⟨w,hw,_,hw'⟩ := origin_catalog (hg b) hmb
  have hs : badRows (e.act R) ⊆ eligible (required &&& w.2) := by
    apply possible hr'
    intro j hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    obtain ⟨hf,hn⟩ := required_spec j hj.1
    refine ⟨hf,?_⟩
    intro k hk
    have hm := mem_supp.mpr hk
    simp only [he2,mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl
    · rwa [ha']
    · rw [← hw',mem_avoid]; simp [hj.2]
  have hh : (eligible (required &&& w.2)).card ≤ 6 :=
    of_decide_eq_true (List.all_eq_true.mp double_bound w hw)
  have hl := (card_le_card hs).trans hh
  have hb' := bad_weight hg 2 (fun i => by have := min_two hg hr' i; omega)
  omega

def pointsOn (j : J) := (univ : Row).filter (fun p => ¬free p j)
theorem points_five : ∀ j : J, (pointsOn j).card = 5 := by decide +kernel
theorem lines_meet : ∀ j k : J, j ≠ k → (pointsOn j ∩ pointsOn k).card ≤ 1 := by
  decide +kernel

theorem three_union {a b c : J} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    12 ≤ #(pointsOn a ∪ (pointsOn b ∪ pointsOn c)) := by
  have ha := lines_meet a b hab
  have hb := lines_meet a c hac
  have hc := lines_meet b c hbc
  have hi : #(pointsOn a ∩ (pointsOn b ∪ pointsOn c)) ≤ 2 := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (by omega)
  have hx := card_union_add_card_inter (pointsOn a) (pointsOn b ∪ pointsOn c)
  have hy := card_union_add_card_inter (pointsOn b) (pointsOn c)
  rw [points_five] at hx
  rw [points_five,points_five] at hy
  omega

theorem incompatible {R : Family} (hR : regular R) :
    ∃ p j q l, gap R p j ∧ gap R q l ∧ ¬free p l := by
  by_contra! hn
  have hr : rectangle R := hn
  have h3 := min_three hR hr
  have hb := bad_weight hR 1 (fun p => by have := h3 p; omega)
  have hc := at_least_three hR (many_light hR h3)
  obtain ⟨D,_,hD,hcard⟩ := exists_subsuperset_card_eq
    (empty_subset (badCols R)) (by simp : (∅ : Finset J).card ≤ 3) hc
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hcard
  have havoid (j : J) (hj : j ∈ ({a,b,c} : Finset J)) :
      pointsOn j ⊆ (univ : Row) \ badRows R := by
    intro p hp
    obtain ⟨q,hq⟩ := mem_badCols.mp (hD hj)
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hh
    obtain ⟨l,hl⟩ := mem_badRows.mp hh
    exact (mem_filter.mp hp).2 (hr p l q j hl hq)
  have hU := card_le_card (union_subset (havoid a (by simp))
    (union_subset (havoid b (by simp)) (havoid c (by simp))))
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hU
  have h25 : Fintype.card P = 25 := by decide
  have hu := three_union hab hac hbc
  omega


set_option maxHeartbeats 3200000 in
theorem solution :
    (let table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let free := fun (x : Fin 25) (y : Fin 30) => (table.getD x.val 0).testBit y.val = false
    let cols := fun A : Finset (Fin 25) => Finset.univ.filter fun j => ∀ i ∈ A, free i j
    ∀ (R : Fin 13 → Finset (Fin 25)),
    let deg := fun i => (Finset.univ.filter fun k => i ∈ R k).card
    let hole := fun i j => free i j ∧ ∀ k, i ∈ R k → j ∉ cols (R k)
    (∀ k, (R k).card = 6 ∧ (cols (R k)).card = 9) →
    (∀ i, 3 ≤ deg i) → 22 ≤ (Finset.univ.filter fun i => deg i = 3).card →
    3 ≤ (Finset.univ.filter fun j => ∃ i, hole i j).card) ∧ (let table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let free := fun (x : Fin 25) (y : Fin 30) => (table.getD x.val 0).testBit y.val = false
    let cols := fun A : Finset (Fin 25) => Finset.univ.filter fun j => ∀ i ∈ A, free i j
    ∀ (R : Fin 13 → Finset (Fin 25)),
    let hole := fun i j => free i j ∧ ∀ k, i ∈ R k → j ∉ cols (R k)
    (∀ k, (R k).card = 6 ∧ (cols (R k)).card = 9) →
    ∃ i j a b, hole i j ∧ hole a b ∧ ¬ free i b) := by
  constructor
  · intro table free cols R deg hole hR _h3 h22
    have hc : ∀ S, cols S = Oval13.cols S := by
      intro S
      ext j
      rw [mem_cols]
      exact (mem_filter.trans (and_iff_right (mem_univ j)))
    have hr : regular R := by
      intro k
      unfold oval
      rw [← hc]
      exact hR k
    have hg : ∀ p j, gap R p j → hole p j := by
      intro p j hp
      refine ⟨hp.1,?_⟩
      intro k hk
      rw [hc]
      exact hp.2 k hk
    apply le_trans (at_least_three hr h22)
    apply card_le_card
    intro j hj
    obtain ⟨p,hp⟩ := mem_badCols.mp hj
    exact mem_filter.mpr ⟨mem_univ _,p,hg p j hp⟩
  · intro table free cols R hole hR
    have hc : ∀ S, cols S = Oval13.cols S := by
      intro S
      ext j
      rw [mem_cols]
      exact (mem_filter.trans (and_iff_right (mem_univ j)))
    have hr : regular R := by
      intro k
      unfold oval
      rw [← hc]
      exact hR k
    have hg : ∀ p j, gap R p j → hole p j := by
      intro p j hp
      refine ⟨hp.1,?_⟩
      intro k hk
      rw [hc]
      exact hp.2 k hk
    obtain ⟨p,j,q,l,hp,hq,hf⟩ := incompatible hr
    exact ⟨p,j,q,l,hg p j hp,hg q l hq,hf⟩

end Oval13

set_option maxHeartbeats 3200000 in
theorem OG.S0476a5a6ee426c25ba1c3b3252f6f51b : (let table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let free := fun (x : Fin 25) (y : Fin 30) => (table.getD x.val 0).testBit y.val = false
let cols := fun A : Finset (Fin 25) => Finset.univ.filter fun j => ∀ i ∈ A, free i j
∀ (R : Fin 13 → Finset (Fin 25)),
let deg := fun i => (Finset.univ.filter fun k => i ∈ R k).card
let hole := fun i j => free i j ∧ ∀ k, i ∈ R k → j ∉ cols (R k)
(∀ k, (R k).card = 6 ∧ (cols (R k)).card = 9) →
(∀ i, 3 ≤ deg i) → 22 ≤ (Finset.univ.filter fun i => deg i = 3).card →
3 ≤ (Finset.univ.filter fun j => ∃ i, hole i j).card) ∧ (let table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let free := fun (x : Fin 25) (y : Fin 30) => (table.getD x.val 0).testBit y.val = false
let cols := fun A : Finset (Fin 25) => Finset.univ.filter fun j => ∀ i ∈ A, free i j
∀ (R : Fin 13 → Finset (Fin 25)),
let hole := fun i j => free i j ∧ ∀ k, i ∈ R k → j ∉ cols (R k)
(∀ k, (R k).card = 6 ∧ (cols (R k)).card = 9) →
∃ i j a b, hole i j ∧ hole a b ∧ ¬ free i b) := by
  exact Oval13.solution
