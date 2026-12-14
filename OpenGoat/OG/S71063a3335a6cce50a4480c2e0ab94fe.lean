import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
The accounting is local to a point of degree three. A set of six points
with nine free columns will be called an oval. Each of the ten ovals
has a budget of four units and pays the same integral amount to all its
fully covered points of degree three. We show that each such point receives
at least seven units.
-/

namespace Ten

open Finset

abbrev P := Fin 25
abbrev J := Fin 30
abbrev K := Fin 10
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
    (localProof : ∀ p s, p ∈ s → oval s → localBound p s) : (goods R).card ≤ 5 := by
  have point : ∀ p ∈ goods R, 7 ≤ ∑ k ∈ supp R p, rate (load R k) := by
    intro p hp
    have hg := mem_goods.mp hp
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hg.1
    have ha : p ∈ R a := mem_supp.mp (by rw [he]; simp)
    have h := localProof p (R a) ha (hR a) R hR hg a b c he rfl
    rw [he, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
    simpa only [enough, Nat.add_assoc] using h
  have total : (goods R).card * 7 ≤ 40 := by
    calc
      _ = ∑ _p ∈ goods R, 7 := by simp
      _ ≤ ∑ p ∈ goods R, ∑ k ∈ supp R p, rate (load R k) := sum_le_sum point
      _ = ∑ k : K, ∑ p ∈ served R k, rate (load R k) := by
        simp only [supp, served, sum_filter]
        rw [sum_comm]
      _ = ∑ k : K, load R k * rate (load R k) := by simp [load]
      _ ≤ ∑ _k : K, 4 := sum_le_sum (fun k _ => budget (load R k))
      _ = 40 := by simp [K]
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


theorem five_full {R : Family} (hR : regular R) : (goods R).card ≤ 5 :=
  count_bound R hR (reduce_to_anchor anchor_bound)

def deg (R : Family) (p : P) := (supp R p).card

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

theorem degree_sum {R : Family} (hR : regular R) : ∑ p : P, deg R p = 60 := by
  rw [incidence_sum]
  simp [fun k => (hR k).1, K]

def given (R : Family) (p : P) := (supp R p).biUnion (fun k => cols (R k))
def deficit (R : Family) (p : P) := ((univ : Finset J) \ lines p) \ given R p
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

theorem sum_indicator (s : Row) :
    (∑ p : P, if p ∈ s then (1 : ℕ) else 0) = s.card := by
  rw [← sum_filter]
  have he : univ.filter (fun p => p ∈ s) = s := by ext; simp
  simp [he]



/-!
Ten ovals give sixty visits and at most five fully covered points of
degree three. Price each additional rectangle by its width. At an
affected point a rectangle pays at least four more than its width
when the fee is measured in ninths. This is the rounding margin that
moves the lower bound on visits from three to four.
-/

def pivot : Row := {2,8,14,15,21}
def fee (s : Row) : ℕ := if (cols s).card ≤ 14 then 2 else if (cols s).card ≤ 23 then 3 else 4
def price (s : Row) (p : P) := if p ∈ s then fee s else 0
def widthAt (s : Row) (p : P) := if p ∈ s then cols s else ∅

theorem fee_width (s : Row) : (cols s).card + 4 ≤ 9 * fee s := by
  have hc := card_le_univ (cols s)
  have hj : Fintype.card J = 30 := by decide
  unfold fee
  split_ifs <;> omega

theorem price_width (s : Row) (p : P) :
    (widthAt s p).card + 4 ≤ 9 * price s p ∨
      (widthAt s p).card = 0 ∧ price s p = 0 := by
  unfold widthAt price
  by_cases hp : p ∈ s
  · exact Or.inl (by rw [if_pos hp,if_pos hp]; exact fee_width s)
  · simp [hp]

theorem price_total (s : Row) : ∑ p : P, price s p = s.card * fee s := by
  unfold price
  rw [← sum_filter]
  have he : univ.filter (fun p => p ∈ s) = s := by ext; simp
  simp [he]

theorem small_cost {s : Row} (h : s.card ≤ 5) : s.card * fee s ≤ 10 := by
  have he := excess_mono ∅ s (empty_subset s)
  have ht : touched s = univ \ cols s := by ext j; simp [touched]
  rw [ht,card_sdiff_of_subset (subset_univ _),card_univ,card_empty] at he
  have h30 : Fintype.card J = 30 := by decide
  have hn := card_le_univ (cols s)
  have hs : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 := by omega
  unfold fee
  rcases hs with hh|hh|hh|hh|hh|hh <;> rw [hh] at he ⊢ <;> split_ifs <;> omega

def pivotList : List Row := ([2,8,14,15,21] : List P).sublists.map List.toFinset

set_option maxHeartbeats 800000 in
theorem pivotList_all : pivotList.toFinset = pivot.powerset := by decide +kernel

theorem pivot_complete {s : Row} (hs : s ∈ pivot.powerset) : s ∈ pivotList := by
  apply List.mem_toFinset.mp
  rw [pivotList_all]
  exact hs

theorem pivot_test : pivotList.all (fun s =>
    decide (2 ≤ s.card → s.card * fee s ≤ 2*s.card + (if s.card = 2 then 2 else 0))) = true := by
  decide +kernel

theorem pivot_fees : ∀ s ∈ pivot.powerset, 2 ≤ s.card →
    s.card * fee s ≤ 2*s.card + (if s.card = 2 then 2 else 0) := by
  intro s hs
  exact of_decide_eq_true (List.all_eq_true.mp pivot_test s (pivot_complete hs))

theorem first_cost {B C : Row} (hb : B ⊆ pivot) (hc : C ⊆ pivot)
    (hi : B ∩ C = {2}) (hb3 : 3 ≤ B.card) (hc2 : 1 < C.card) :
    B.card * fee B + C.card * fee C ≤ 14 := by
  have hu := card_le_card (union_subset hb hc)
  have hp : pivot.card = 5 := by decide
  have he := card_union_add_card_inter B C
  rw [hi,card_singleton] at he
  have hx := pivot_fees B (mem_powerset.mpr hb) (by omega)
  have hy := pivot_fees C (mem_powerset.mpr hc) hc2
  split_ifs at hx hy <;> omega

def covers (R : Family) (B C X Y : Row) : Prop :=
  ∀ i j, free i j → i ∈ B ∧ j ∈ cols B ∨ i ∈ C ∧ j ∈ cols C ∨
    (∃ k, i ∈ R k ∧ j ∈ cols (R k)) ∨ i ∈ X ∧ j ∈ cols X ∨ i ∈ Y ∧ j ∈ cols Y

theorem missing_width {R : Family} {B C X Y : Row} (h : covers R B C X Y) (p : P) :
    (deficit R p).card ≤ (widthAt B p).card + (widthAt C p).card +
      (widthAt X p).card + (widthAt Y p).card := by
  have hw (s : Row) (j : J) (hs : p ∈ s ∧ j ∈ cols s) : j ∈ widthAt s p := by
    rw [widthAt,if_pos hs.1]
    exact hs.2
  have hs : deficit R p ⊆ widthAt B p ∪ (widthAt C p ∪ (widthAt X p ∪ widthAt Y p)) := by
    intro j hj
    obtain ⟨hf,hn⟩ := mem_deficit.mp hj
    simp only [mem_union]
    rcases h p j hf with hb | hc | ⟨k,hk,hj⟩ | hx | hy
    · exact Or.inl (hw B j hb)
    · exact Or.inr (Or.inl (hw C j hc))
    · exact (hn k hk hj).elim
    · exact Or.inr (Or.inr (Or.inl (hw X j hx)))
    · exact Or.inr (Or.inr (Or.inr (hw Y j hy)))
  have ht := (card_le_card hs).trans (card_union_le _ _)
  have hm := card_union_le (widthAt C p) (widthAt X p ∪ widthAt Y p)
  have hl := card_union_le (widthAt X p) (widthAt Y p)
  omega

theorem paid_if_empty {R : Family} {p : P} (hd : deg R p = 3)
    (he : (deficit R p).card = 0) : p ∈ goods R := by
  refine mem_goods.mpr ⟨hd,?_⟩
  intro j hj
  by_contra! hno
  have hm : j ∈ deficit R p := mem_deficit.mpr ⟨hj,hno⟩
  rw [card_eq_zero.mp he] at hm
  exact notMem_empty j hm

theorem merge_prices {v w a b : ℕ}
    (h : v + 4 ≤ 9 * a ∨ v = 0 ∧ a = 0)
    (k : w + 4 ≤ 9 * b ∨ w = 0 ∧ b = 0) :
    (v + w) + 4 ≤ 9 * (a + b) ∨ (v + w) = 0 ∧ (a + b) = 0 := by
  omega

theorem point_inequality {R : Family} {B C X Y : Row} (hR : regular R)
    (h : covers R B C X Y) (p : P) :
    4 ≤ deg R p + (if p ∈ goods R then 1 else 0) +
      price B p + price C p + price X p + price Y p := by
  have ht := given_deficit R p
  have hd := given_bound hR p
  have hm := missing_width h p
  by_cases h0 : (deficit R p).card = 0
  · by_cases h3 : deg R p = 3
    · rw [if_pos (paid_if_empty h3 h0)]; omega
    · omega
  · have hnet := merge_prices (merge_prices (merge_prices (price_width B p)
      (price_width C p)) (price_width X p)) (price_width Y p)
    omega

theorem obstruction {R : Family} {B C X Y : Row} (hR : regular R)
    (h : covers R B C X Y) (hb : B ⊆ pivot) (hc : C ⊆ pivot)
    (hi : B ∩ C = {2}) (hb3 : 3 ≤ B.card) (hc2 : 1 < C.card)
    (hx : X.card ≤ 5) (hy : Y.card ≤ 5) : False := by
  have hs : (∑ _p : P, (4 : ℕ)) ≤
      ∑ p : P, (deg R p + (if p ∈ goods R then 1 else 0) +
        price B p + price C p + price X p + price Y p) :=
    sum_le_sum (fun p _ => point_inequality hR h p)
  simp only [sum_add_distrib,degree_sum hR,sum_indicator,price_total] at hs
  have hl := five_full hR
  have hbc := first_cost hb hc hi hb3 hc2
  have hX := small_cost hx
  have hY := small_cost hy
  have hundred : (∑ _p : P, (4 : ℕ)) = 100 := by simp [P]
  rw [hundred] at hs
  omega


set_option maxHeartbeats 3200000 in
theorem solution :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
    let T := Finset (Fin 25)
    let cols := fun A : T => Finset.univ.filter fun j => ∀ i ∈ A, z i j
    let oval := fun A : T => A.card = 6 ∧ (cols A).card = 9
    let cell := fun (A : T) i j => i ∈ A ∧ j ∈ cols A
    let D : T := {2,8,14,15,21}
    ∀ (B C X Y : T) (R : Fin 10 → T), B ⊆ D → C ⊆ D → B ∩ C = {2} → 3 ≤ B.card → 1 < C.card →
      (∀ a, oval (R a)) → ¬oval X → ¬oval Y → X.card ≤ 5 → Y.card ≤ 5 →
      (∀ i j, z i j → cell B i j ∨ cell C i j ∨ (∃ a, cell (R a) i j) ∨ cell X i j ∨ cell Y i j) → False := by
  intro M z T cols oval cell D B C X Y R hb hc hi hb3 hc2 hR _hx _hy hx hy h
  have he : ∀ s, cols s = Ten.cols s := by
    intro s
    ext j
    rw [mem_cols]
    exact (mem_filter.trans (and_iff_right (mem_univ j)))
  have hr : regular R := by
    intro k
    unfold Ten.oval
    rw [← he]
    exact hR k
  have hcov : covers R B C X Y := by
    intro p j hj
    have hh := h p j hj
    simp only [cell,he] at hh
    exact hh
  exact obstruction hr hcov hb hc hi hb3 hc2 hx hy

end Ten

set_option maxHeartbeats 3200000 in
theorem OG.S71063a3335a6cce50a4480c2e0ab94fe : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let T := Finset (Fin 25)
let cols := fun A : T => Finset.univ.filter fun j => ∀ i ∈ A, z i j
let oval := fun A : T => A.card = 6 ∧ (cols A).card = 9
let cell := fun (A : T) i j => i ∈ A ∧ j ∈ cols A
let D : T := {2,8,14,15,21}
∀ (B C X Y : T) (R : Fin 10 → T), B ⊆ D → C ⊆ D → B ∩ C = {2} → 3 ≤ B.card → 1 < C.card →
  (∀ a, oval (R a)) → ¬oval X → ¬oval Y → X.card ≤ 5 → Y.card ≤ 5 →
  (∀ i j, z i j → cell B i j ∨ cell C i j ∨ (∃ a, cell (R a) i j) ∨ cell X i j ∨ cell Y i j) → False := by
  exact Ten.solution
