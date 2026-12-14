import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
Ten ovals are supplemented by two small sets on one line, one arbitrary
small set and one non-oval set of size at least six. A point served by
the ovals and the large set alone needs at least three visits. At most
thirteen such points can have exactly three visits.
-/

namespace Mixed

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
@[simp] theorem mem_cols {s : Row} {j : J} : j ∈ cols s ↔ ∀ i ∈ s, free i j := by
  simp only [cols, mem_filter, mem_univ, true_and]

@[simp] theorem mem_supp {R : Family} {k : K} {p : P} :
    k ∈ supp R p ↔ p ∈ R k := by
  simp only [supp, mem_filter, mem_univ, true_and]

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

def anchor : ℕ := 8396899
def required : ℕ := 744974922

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

theorem two_given {R : Family} {p : P} {a b : K} (hs : supp R p = {a,b}) :
    given R p = cols (R a) ∪ cols (R b) := by
  simp only [given,hs,biUnion_insert,singleton_biUnion]

theorem Rename.ln_mem (e : Rename) (j : J) (s : Finset J) :
    e.ln j ∈ s.map e.ln.toEmbedding ↔ j ∈ s := Finset.mem_map' e.ln.toEmbedding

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
  · exact Or.inl (by rw [ite_eq_left hp,ite_eq_left hp]; exact fee_width s)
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

def covers (R : Family) (B C X Y : Row) : Prop :=
  ∀ i j, free i j → i ∈ B ∧ j ∈ cols B ∨ i ∈ C ∧ j ∈ cols C ∨
    (∃ k, i ∈ R k ∧ j ∈ cols (R k)) ∨ i ∈ X ∧ j ∈ cols X ∨ i ∈ Y ∧ j ∈ cols Y



/-!
With two ovals through a point, at most six points avoid all columns
still missing there. Whenever there are six they form another oval.
This test also handles repeated ovals.
-/

def eligible (m : ℕ) := (univ : Row).filter (fun p => hit p &&& m = 0)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem few_or_oval : ∀ w ∈ catalog, let t := eligible (required &&& w.2)
    t.card ≤ 5 ∨ t.card = 6 ∧ (cols t).card = 9 := by decide +kernel

theorem required_spec : ∀ j : J, required.testBit j.val = true →
    free 0 j ∧ j ∉ cols (row anchor) := by decide +kernel

theorem width_nine {X : Row} (hx : 6 ≤ X.card) : (cols X).card ≤ 9 := by
  obtain ⟨s,_,hs,hc⟩ := exists_subsuperset_card_eq
    (empty_subset _) (by simp : (∅ : Row).card ≤ 6) hx
  have he := excess_mono ∅ s (empty_subset s)
  have ht : touched s = univ \ cols s := by ext j; simp [touched]
  rw [ht,card_sdiff_of_subset (subset_univ _),card_univ,card_empty,hc] at he
  have h30 : Fintype.card J = 30 := by decide
  have hn := card_le_univ (cols s)
  have hsub : cols X ⊆ cols s := by
    intro j hj
    exact mem_cols.mpr (fun p hp => mem_cols.mp hj p (hs hp))
  have hl := card_le_card hsub
  omega

theorem two_only_oval {R : Family} (hR : regular R) {p : P} (hd : deg R p = 2)
    {X : Row} (hx : 6 ≤ X.card) (h : deficit R p ⊆ cols X) : oval X := by
  obtain ⟨a,b,_,hs⟩ := Finset.card_eq_two.mp hd
  have ha : p ∈ R a := mem_supp.mp (by rw [hs]; simp)
  have hb : p ∈ R b := mem_supp.mp (by rw [hs]; simp)
  obtain ⟨e,he,he'⟩ := normalize (R a) (hR a) p ha
  have hh : 0 ∈ e.push (R b) := by rw [← he,e.mem_push]; exact hb
  obtain ⟨w,hw,_,hw'⟩ := origin_catalog (e.oval_push (hR b)) hh
  have hsub : e.push X ⊆ eligible (required &&& w.2) := by
    intro i hi
    have hc : ∀ i : P, hit i < 2 ^ 30 := by decide +kernel
    refine mem_filter.mpr ⟨mem_univ _,disjoint_mask (hc i) ?_⟩
    intro j hj hm
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    rw [Nat.testBit_and,Bool.and_eq_true] at hm
    obtain ⟨h0,h1⟩ := required_spec _ hm.1
    have h2 : e.ln j ∉ cols (e.push (R b)) := by rw [← hw',mem_avoid]; simp [hm.2]
    rw [← he,e.geom] at h0
    rw [← he',e.mem_col] at h1
    rw [e.mem_col] at h2
    have hdef : j ∈ deficit R p := by
      rw [deficit,two_given hs]
      simp [h0,h1,h2]
    have hz := mem_cols.mp ((e.mem_col X j).mpr (h hdef)) i hi
    change (hit i).testBit (e.ln j).val = false at hz
    simp [hj] at hz
  have hle := card_le_card hsub
  have hc : (e.push X).card = X.card := card_map e.pt.toEmbedding
  rcases few_or_oval w hw with h5 | ⟨h6,h9⟩
  · omega
  · have hm := eq_of_subset_of_card_le hsub (by omega)
    rw [← hm,e.cols_push,card_map] at h9
    exact ⟨by omega,h9⟩

def active (R : Family) (X : Row) : Row :=
  univ.filter (fun p => deg R p = 3 ∧ deficit R p ⊆ widthAt X p)

@[simp] theorem mem_active {R : Family} {X : Row} {p : P} :
    p ∈ active R X ↔ deg R p = 3 ∧ deficit R p ⊆ widthAt X p := by
  simp only [active,mem_filter,mem_univ,true_and]

theorem width_subset (X : Row) (p : P) : widthAt X p ⊆ cols X := by
  unfold widthAt
  split <;> simp

theorem ordinary {R : Family} (hR : regular R) {X : Row} (hx : 6 ≤ X.card)
    (hn : ¬oval X) {p : P} (h : deficit R p ⊆ widthAt X p) :
    4 ≤ deg R p + if p ∈ active R X then 1 else 0 := by
  have hs := h.trans (width_subset _ _)
  have hdef := (card_le_card hs).trans (width_nine hx)
  have ht := given_deficit R p
  have hg := given_bound hR p
  have hne : deg R p ≠ 2 := fun hh => hn (two_only_oval hR hh hx hs)
  by_cases he : deg R p = 3
  · rw [ite_eq_left (mem_active.mpr ⟨he,h⟩)]
    omega
  · omega


/-!
Two active points cannot be together in two slots. Indeed some line
through the second point and missing the first meets the third oval
of the first point. Only the large set could then cover this entry.
-/

theorem find_line {R : Family} (hR : regular R) {p q : P} (hne : p ≠ q) (c : K) :
    ∃ j : J, free p j ∧ ¬free q j ∧ j ∉ cols (R c) := by
  have hi : (lines q \ cols (R c)) ∩ lines p ⊆ lines q ∩ lines p := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨(mem_sdiff.mp h1).1,h2⟩
  have ha := card_le_card hi
  rw [pairCount q p hne.symm] at ha
  have hh := card_sdiff_add_card_inter (lines q \ cols (R c)) (lines p)
  have hc := three_lines q (hR c)
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < #((lines q \ cols (R c)) \ lines p) by omega)
  obtain ⟨hj,hjp⟩ := mem_sdiff.mp hj
  obtain ⟨hjq,hjc⟩ := mem_sdiff.mp hj
  exact ⟨j,by simpa using hjp,mem_lines.mp hjq,hjc⟩

theorem separate {R : Family} {X : Row} (hR : regular R)
    {p q : P} {a b : K} (hp : p ∈ active R X) (hpq : p ≠ q) (hab : a ≠ b)
    (hpa : p ∈ R a) (hpb : p ∈ R b) (hqa : q ∈ R a) (hqb : q ∈ R b) :
    p ∈ X ∧ q ∉ X := by
  obtain ⟨hd,hx⟩ := mem_active.mp hp
  obtain ⟨c,hc,_,_⟩ := third_index hd hpa hpb hab
  obtain ⟨j,hj,hno,hjc⟩ := find_line hR hpq c
  have hdef : j ∈ deficit R p := by
    refine mem_deficit.mpr ⟨hj,?_⟩
    intro k hk
    have hh := mem_supp.mpr hk
    simp only [hc,mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact fun hz => hno (mem_cols.mp hz q hqa)
    · exact fun hz => hno (mem_cols.mp hz q hqb)
    · exact hjc
  have hw := hx hdef
  by_cases hm : p ∈ X
  · exact ⟨hm,fun hq => hno (mem_cols.mp (width_subset _ _ hw) q hq)⟩
  · simp [widthAt,hm] at hw

theorem active_per_slot {R : Family} (hR : regular R) (X : Row) (a : K) :
    #(active R X ∩ R a) ≤ 4 := by
  let U := fun p => (supp R p).erase a
  have hd : (↑(active R X ∩ R a) : Set P).PairwiseDisjoint U := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨hka,hpk⟩ := mem_erase.mp hk
    have hqk := (mem_erase.mp hk').2
    obtain ⟨hp',hpa⟩ := mem_inter.mp hp
    obtain ⟨hq',hqa⟩ := mem_inter.mp hq
    have hs := separate hR hp' hpq hka.symm hpa (mem_supp.mp hpk) hqa (mem_supp.mp hqk)
    have ht := separate hR hq' hpq.symm hka.symm hqa (mem_supp.mp hqk) hpa (mem_supp.mp hpk)
    exact hs.2 ht.1
  have hc : ((active R X ∩ R a).biUnion U).card = (active R X ∩ R a).card * 2 := by
    rw [card_biUnion hd]
    calc
      _ = ∑ _p ∈ active R X ∩ R a, 2 := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨hq,hr⟩ := mem_inter.mp hp
        have h3 := (mem_active.mp hq).1
        unfold deg at h3
        rw [show U p = (supp R p).erase a from rfl, card_erase_of_mem (mem_supp.mpr hr), h3]
      _ = _ := by simp
  have hs : (active R X ∩ R a).biUnion U ⊆ univ.erase a := by
    intro k hk
    obtain ⟨p,_,hpk⟩ := mem_biUnion.mp hk
    exact mem_erase.mpr ⟨(mem_erase.mp hpk).1,mem_univ _⟩
  have hh := card_le_card hs
  rw [hc,card_erase_of_mem (mem_univ _)] at hh
  simp [K] at hh
  omega

theorem thirteen {R : Family} (hR : regular R) (X : Row) : (active R X).card ≤ 13 := by
  have hh : (active R X).card * 3 ≤ 40 := by
    calc
      _ = ∑ _p ∈ active R X, 3 := by simp
      _ = ∑ p ∈ active R X, deg R p := sum_congr rfl (fun p hp => (mem_active.mp hp).1.symm)
      _ = ∑ k : K, #(active R X ∩ R k) := incidence_sum R _
      _ ≤ ∑ _k : K, 4 := sum_le_sum (fun k _ => active_per_slot hR X k)
      _ = _ := by simp [K]
  omega

def exceptional (R : Family) (X s : Row) : Row :=
  univ.filter (fun p => p ∈ s ∧ p ∈ X ∧ deg R p ≤ 1 ∧ deficit R p ⊆ widthAt X p ∪ cols s)

theorem one_exception {R : Family} (hR : regular R) (X s : Row) :
    (exceptional R X s).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_,_,hd,hdef⟩ := (mem_filter.mp hp).2
  obtain ⟨hqs,hqx,_⟩ := (mem_filter.mp hq).2
  by_contra hn
  have hs : ∃ k : K, supp R p ⊆ {k} := by
    by_cases h : (supp R p).Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun i hi => mem_singleton.mpr (card_le_one.mp hd i hi a ha)⟩
    · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨k,hk⟩ := hs
  obtain ⟨j,hj,hq,hjk⟩ := find_line hR hn k
  have hm : j ∈ deficit R p := by
    refine mem_deficit.mpr ⟨hj,?_⟩
    intro i hi
    rw [mem_singleton.mp (hk (mem_supp.mpr hi))]
    exact hjk
  rcases mem_union.mp (hdef hm) with hl | hl
  · exact hq (mem_cols.mp (width_subset _ _ hl) q hqx)
  · exact hq (mem_cols.mp hl q hqs)

def joint (B C : Row) (p : P) := if p = 2 then 4 else price B p + price C p

theorem min_fee (s : Row) : 2 ≤ fee s := by unfold fee; split_ifs <;> decide

def pivotList : List Row := ([2,8,14,15,21] : List P).sublists.map List.toFinset

set_option maxHeartbeats 800000 in
theorem pivotList_all : pivotList.toFinset = pivot.powerset := by decide +kernel

theorem pivot_complete {s : Row} (hs : s ∈ pivot.powerset) : s ∈ pivotList := by
  apply List.mem_toFinset.mp
  rw [pivotList_all]
  exact hs

theorem pivot_test : pivotList.all (fun s =>
    decide (2 ≤ s.card → (s.card = 2 ∧ fee s = 3) ∨ (3 ≤ s.card ∧ fee s = 2))) = true := by
  decide +kernel

theorem pivot_fees : ∀ s ∈ pivot.powerset, 2 ≤ s.card →
    (s.card = 2 ∧ fee s = 3) ∨ (3 ≤ s.card ∧ fee s = 2) := by
  intro s hs
  exact of_decide_eq_true (List.all_eq_true.mp pivot_test s (pivot_complete hs))

theorem joint_total {B C : Row} (hb : B ⊆ pivot) (hc : C ⊆ pivot)
    (hi : B ∩ C = {2}) (hb3 : 3 ≤ B.card) (hc2 : 1 < C.card) :
    (∑ p : P, joint B C p) ≤ 13 := by
  have ht : 2 ∈ B ∩ C := by rw [hi]; simp
  obtain ⟨hb2,hc'⟩ := mem_inter.mp ht
  have he (p : P) : joint B C p + (if p = 2 then fee B + fee C else 0) =
      price B p + price C p + (if p = 2 then 4 else 0) := by
    by_cases h : p = 2
    · subst p
      simp only [joint,price,ite_eq_left hb2,ite_eq_left hc',ite_true]
      omega
    · simp [joint,h]
  have hs : (∑ p : P, (joint B C p + (if p = 2 then fee B + fee C else 0))) =
      ∑ p : P, (price B p + price C p + (if p = 2 then 4 else 0)) :=
    sum_congr rfl (fun p _ => he p)
  simp only [sum_add_distrib,price_total] at hs
  have single_term (w : ℕ) : (∑ p : P, if p = 2 then w else 0) = w := by
    rw [← sum_filter]
    have he : univ.filter (fun p : P => p = 2) = {2} := by ext; simp
    rw [he,sum_singleton]
  rw [single_term,single_term] at hs
  have hu := card_le_card (union_subset hb hc)
  have hp : pivot.card = 5 := by decide
  have hcard := card_union_add_card_inter B C
  rw [hi,card_singleton] at hcard
  have hf : fee B = 2 := by
    have hh := pivot_fees B (mem_powerset.mpr hb) (by omega)
    omega
  rw [hf] at hs
  rcases pivot_fees C (mem_powerset.mpr hc) hc2 with ⟨h2,h3⟩ | ⟨h3,h2⟩
  · rw [h3] at hs
    omega
  · rw [h2] at hs
    omega

theorem single {R : Family} (hR : regular R) {X : Row} (hx : 6 ≤ X.card)
    {s : Row} {p : P} (hs : p ∈ s) (h : deficit R p ⊆ widthAt X p ∪ cols s) :
    4 ≤ deg R p + price s p + if p ∈ exceptional R X s then 1 else 0 := by
  rw [price,ite_eq_left hs]
  have hm := min_fee s
  have hf := fee_width s
  have ht := given_deficit R p
  have hg := given_bound hR p
  have hc := (card_le_card h).trans (card_union_le _ _)
  by_cases hp : p ∈ X
  · by_cases hd : deg R p ≤ 1
    · have he : p ∈ exceptional R X s := mem_filter.mpr ⟨mem_univ _,hs,hp,hd,h⟩
      rw [ite_eq_left he]
      have hw := (card_le_card (width_subset X p)).trans (width_nine hx)
      omega
    · omega
  · rw [widthAt,ite_eq_right hp,card_empty] at hc
    omega

theorem missing {R : Family} {B C X Y : Row} (h : covers R B C X Y) {p : P}
    {j : J} (hj : j ∈ deficit R p) :
    j ∈ widthAt X p ∨ (p ∈ B ∧ j ∈ cols B) ∨ (p ∈ C ∧ j ∈ cols C) ∨ (p ∈ Y ∧ j ∈ cols Y) := by
  obtain ⟨hf,hn⟩ := mem_deficit.mp hj
  rcases h p j hf with hb | hc | ⟨k,hk,hj⟩ | hx | hy
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact (hn k hk hj).elim
  · left
    rw [widthAt,ite_eq_left hx.1]
    exact hx.2
  · exact Or.inr (Or.inr (Or.inr hy))

theorem point_inequality {R : Family} {B C X Y : Row} (hR : regular R)
    (h : covers R B C X Y) (hi : B ∩ C = {2}) (hx : 6 ≤ X.card)
    (hn : ¬oval X) (p : P) :
    4 ≤ deg R p + (if p ∈ active R X then 1 else 0) +
      joint B C p + price Y p + (if p ∈ exceptional R X B then 1 else 0) +
      (if p ∈ exceptional R X C then 1 else 0) +
      (if p ∈ exceptional R X Y then 1 else 0) := by
  unfold joint
  by_cases hp : p = 2
  · rw [ite_eq_left hp]; omega
  rw [ite_eq_right hp]
  by_cases hb : p ∈ B
  · have hc : p ∉ C := by
      intro hpc
      have hh := mem_inter.mpr ⟨hb,hpc⟩
      rw [hi,mem_singleton] at hh
      exact hp hh
    by_cases hy : p ∈ Y
    · have hpb : 2 ≤ price B p := by rw [price,ite_eq_left hb]; exact min_fee _
      have hpy : 2 ≤ price Y p := by rw [price,ite_eq_left hy]; exact min_fee _
      omega
    · have hm : deficit R p ⊆ widthAt X p ∪ cols B := by
        intro j hj
        simpa [hc,hy,hb] using missing h hj
      have hh := single hR hx hb hm
      omega
  by_cases hc : p ∈ C
  · by_cases hy : p ∈ Y
    · have hpc : 2 ≤ price C p := by rw [price,ite_eq_left hc]; exact min_fee _
      have hpy : 2 ≤ price Y p := by rw [price,ite_eq_left hy]; exact min_fee _
      omega
    · have hm : deficit R p ⊆ widthAt X p ∪ cols C := by
        intro j hj
        simpa [hb,hy,hc] using missing h hj
      have hh := single hR hx hc hm
      omega
  by_cases hy : p ∈ Y
  · have hm : deficit R p ⊆ widthAt X p ∪ cols Y := by
      intro j hj
      simpa [hb,hc,hy] using missing h hj
    have hh := single hR hx hy hm
    omega
  · have hm : deficit R p ⊆ widthAt X p := by
      intro j hj
      simpa [hb,hc,hy] using missing h hj
    have hh := ordinary hR hx hn hm
    omega

theorem obstruction {R : Family} {B C X Y : Row} (hR : regular R)
    (h : covers R B C X Y) (hb : B ⊆ pivot) (hc : C ⊆ pivot)
    (hi : B ∩ C = {2}) (hb3 : 3 ≤ B.card) (hc2 : 1 < C.card)
    (hn : ¬oval X) (hx : 6 ≤ X.card) (hy : Y.card ≤ 5) : False := by
  have hs : (∑ _p : P, (4 : ℕ)) ≤
      ∑ p : P, (deg R p + (if p ∈ active R X then 1 else 0) +
        joint B C p + price Y p + (if p ∈ exceptional R X B then 1 else 0) +
        (if p ∈ exceptional R X C then 1 else 0) +
        (if p ∈ exceptional R X Y then 1 else 0)) :=
    sum_le_sum (fun p _ => point_inequality hR h hi hx hn p)
  simp only [sum_add_distrib,degree_sum hR,sum_indicator,price_total] at hs
  have hl := thirteen hR X
  have hbc := joint_total hb hc hi hb3 hc2
  have hY := small_cost hy
  have he := one_exception hR X B
  have hf := one_exception hR X C
  have hg := one_exception hR X Y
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
      (∀ a, oval (R a)) → ¬oval X → ¬oval Y → 6 ≤ X.card → Y.card ≤ 5 →
      (∀ i j, z i j → cell B i j ∨ cell C i j ∨ (∃ a, cell (R a) i j) ∨ cell X i j ∨ cell Y i j) → False := by
  intro M z T cols oval cell D B C X Y R hb hc hi hb3 hc2 hR hnx _hy hx hy h
  have he : ∀ s, cols s = Mixed.cols s := by
    intro s
    ext j
    rw [mem_cols]
    exact (mem_filter.trans (and_iff_right (mem_univ j)))
  have hr : regular R := by
    intro k
    unfold Mixed.oval
    rw [← he]
    exact hR k
  have hcov : covers R B C X Y := by
    intro p j hj
    have hh := h p j hj
    simp only [cell,he] at hh
    exact hh
  have hn : ¬Mixed.oval X := by
    intro hh
    apply hnx
    unfold oval
    rw [he]
    exact hh
  exact obstruction hr hcov hb hc hi hb3 hc2 hn hx hy

end Mixed

set_option maxHeartbeats 3200000 in
theorem OG.Sf6c3c3dc6f4c378e4ce69caadf55eb65 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let T := Finset (Fin 25)
let cols := fun A : T => Finset.univ.filter fun j => ∀ i ∈ A, z i j
let oval := fun A : T => A.card = 6 ∧ (cols A).card = 9
let cell := fun (A : T) i j => i ∈ A ∧ j ∈ cols A
let D : T := {2,8,14,15,21}
∀ (B C X Y : T) (R : Fin 10 → T), B ⊆ D → C ⊆ D → B ∩ C = {2} → 3 ≤ B.card → 1 < C.card →
  (∀ a, oval (R a)) → ¬oval X → ¬oval Y → 6 ≤ X.card → Y.card ≤ 5 →
  (∀ i j, z i j → cell B i j ∨ cell C i j ∨ (∃ a, cell (R a) i j) ∨ cell X i j ∨ cell Y i j) → False := by
  exact Mixed.solution
