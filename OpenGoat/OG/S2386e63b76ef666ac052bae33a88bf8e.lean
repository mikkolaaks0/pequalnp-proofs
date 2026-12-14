import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
The three additional blocks are priced by their heights. A point
freed by two further ovals can be cheap only when at least seven
compatible columns are already available. We first prove the needed
geometric facts, then charge all points and sum the resulting bounds.
-/

namespace LocalCost

open Finset

abbrev P := Fin 25
abbrev J := Fin 30
abbrev Row := Finset P
abbrev Col := Finset J

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (i : P) (j : J) : Prop := (table.getD i.val 0).testBit j.val = false

instance (i : P) (j : J) : Decidable (free i j) := by
  unfold free
  infer_instance

def cols (s : Row) : Finset J := univ.filter (fun j => ∀ i ∈ s, free i j)
def oval (s : Row) : Prop := s.card = 6 ∧ (cols s).card = 9
@[simp] theorem mem_cols {s : Row} {j : J} : j ∈ cols s ↔ ∀ i ∈ s, free i j := by
  simp only [cols, mem_filter, mem_univ, true_and]

structure Rename where
  pt : P ≃ P
  ln : J ≃ J
  geom : ∀ i j, free (pt i) (ln j) ↔ free i j

namespace Rename

def push (e : Rename) (s : Row) : Row := s.map e.pt.toEmbedding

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

theorem find_line {s : Row} (hs : oval s) {p q : P} (hne : p ≠ q) :
    ∃ j : J, free p j ∧ ¬free q j ∧ j ∉ cols s := by
  have hi : (lines q \ cols s) ∩ lines p ⊆ lines q ∩ lines p := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨(mem_sdiff.mp h1).1,h2⟩
  have ha := card_le_card hi
  rw [pairCount q p hne.symm] at ha
  have hh := card_sdiff_add_card_inter (lines q \ cols s) (lines p)
  have hc := three_lines q hs
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < #((lines q \ cols s) \ lines p) by omega)
  obtain ⟨hj,hjp⟩ := mem_sdiff.mp hj
  obtain ⟨hjq,hjc⟩ := mem_sdiff.mp hj
  exact ⟨j,by simpa using hjp,mem_lines.mp hjq,hjc⟩


def common (D : Col) : Row := univ.filter (fun p => ∀ j ∈ D, free p j)

@[simp] theorem mem_common {p : P} {D : Col} :
    p ∈ common D ↔ ∀ j ∈ D, free p j := by simp [common]

theorem common_anti {D E : Col} (h : D ⊆ E) : common E ⊆ common D :=
  fun _ hp => mem_common.mpr (fun j hj => mem_common.mp hp j (h hj))

theorem common_contains (s : Row) : s ⊆ common (cols s) :=
  fun p hp => mem_common.mpr (fun _j hj => mem_cols.mp hj p hp)

def Closed (s : Row) : Prop := common (cols s) ⊆ s

theorem union_common {Y Z : Row} (hy : Closed Y) (hz : Closed Z) :
    common (cols Y ∪ cols Z) = Y ∩ Z := by
  ext p
  constructor
  · intro hm
    exact mem_inter.mpr ⟨hy (common_anti subset_union_left hm),hz (common_anti subset_union_right hm)⟩
  · intro hp
    obtain ⟨hpY,hpZ⟩ := mem_inter.mp hp
    refine mem_common.mpr ?_
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact mem_cols.mp h p hpY
    · exact mem_cols.mp h p hpZ

def fit (p : P) (D : Col) : Prop :=
  ∃ s t : Row, oval s ∧ oval t ∧ p ∈ s ∧ p ∈ t ∧
    ∀ j, free p j → j ∈ cols s ∨ j ∈ cols t ∨ j ∈ D

def move (e : Rename) (D : Col) := D.map e.ln.toEmbedding

@[simp] theorem move_card (e : Rename) (D : Col) : (move e D).card = D.card :=
  card_map e.ln.toEmbedding

@[simp] theorem mem_move (e : Rename) (D : Col) (j : J) : e.ln j ∈ move e D ↔ j ∈ D :=
  e.ln_mem j D

theorem common_move (e : Rename) (D : Col) :
    common (move e D) = e.push (common D) := by
  ext p
  obtain ⟨p,rfl⟩ := e.pt.surjective p
  rw [e.mem_push,mem_common,mem_common]
  constructor
  · exact fun h j hj => (e.geom p j).mp (h _ ((mem_move _ _ _).mpr hj))
  · intro h j hj
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    exact (e.geom p j).mpr (h _ ((mem_move _ _ _).mp hj))

theorem fit_move {p : P} {D : Col} (h : fit p D) (e : Rename) :
    fit (e.pt p) (move e D) := by
  obtain ⟨s,t,hs,ht,hps,hpt,hcov⟩ := h
  refine ⟨e.push s,e.push t,e.oval_push hs,e.oval_push ht,
    (e.mem_push _ _).mpr hps,(e.mem_push _ _).mpr hpt,?_⟩
  intro j hj
  obtain ⟨j,rfl⟩ := e.ln.surjective j
  rw [e.mem_col,e.mem_col,mem_move]
  exact hcov _ ((e.geom p j).mp hj)

def symbols (x : ℕ) : Col := univ.filter (fun j => x.testBit j.val = true)

@[simp] theorem mem_symbols {m : ℕ} {j : J} :
    j ∈ symbols m ↔ m.testBit j.val = true := by simp [symbols]

def sevenList : List ℕ := [71778306,71524416,138807810,541466690,69290504,201540098,671179266,205596736,606158920]

def eligible (m : ℕ) := (univ : Row).filter (fun p => hit p &&& m = 0)

theorem common_subset (m : ℕ) : common (symbols m) ⊆ eligible m := by
  intro p hp
  have hc : ∀ i : P, hit i < 2 ^ 30 := by decide +kernel
  refine mem_filter.mpr ⟨mem_univ _,disjoint_mask (hc p) ?_⟩
  intro j hj hm
  have hf := mem_common.mp hp j (mem_symbols.mpr hm)
  change (hit p).testBit j.val = false at hf
  simp [hf] at hj

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem seven_sweep : catalog.all (fun w =>
    let m := required &&& w.2
    decide (7 ≤ (symbols m).card ∧ (eligible m).card ≤ 6 ∧
      ((symbols m).card = 7 → m ∈ sevenList))) = true := by decide +kernel

theorem required_spec : ∀ j : J, required.testBit j.val = true →
    free 0 j ∧ j ∉ cols (row anchor) := by decide +kernel

theorem classify {p : P} {D : Col} (h : fit p D) :
    7 ≤ D.card ∧ (common D).card ≤ 6 ∧
      (D.card = 7 → ∃ e : Rename, ∃ m ∈ sevenList, move e D = symbols m) := by
  obtain ⟨s,t,hs,ht,hps,hpt,hcov⟩ := h
  obtain ⟨e,he,he'⟩ := normalize s hs p hps
  have hh : 0 ∈ e.push t := by rw [← he,e.mem_push]; exact hpt
  obtain ⟨w,hw,_,hw'⟩ := origin_catalog (e.oval_push ht) hh
  let m := required &&& w.2
  have hsweep : 7 ≤ (symbols m).card ∧ (eligible m).card ≤ 6 ∧
      ((symbols m).card = 7 → m ∈ sevenList) :=
    of_decide_eq_true (List.all_eq_true.mp seven_sweep w hw)
  have hsub : symbols m ⊆ move e D := by
    intro j hj
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    rw [mem_symbols,Nat.testBit_and,Bool.and_eq_true] at hj
    obtain ⟨h0,h1⟩ := required_spec _ hj.1
    have h2 : e.ln j ∉ cols (e.push t) := by rw [← hw',mem_avoid]; simp [hj.2]
    rw [← he,e.geom] at h0
    rw [← he',e.mem_col] at h1
    rw [e.mem_col] at h2
    exact (mem_move _ _ _).mpr (((hcov j h0).resolve_left h1).resolve_left h2)
  have hle := card_le_card hsub
  have hrows := (card_le_card ((common_anti hsub).trans (common_subset m))).trans hsweep.2.1
  rw [common_move,Rename.push,card_map] at hrows
  rw [move_card] at hle
  refine ⟨hsweep.1.trans hle,hrows,?_⟩
  intro h7
  have hh := hsweep.1
  exact ⟨e,m,hsweep.2.2 (by omega),(eq_of_subset_of_card_le hsub (by rw [move_card]; omega)).symm⟩

/-!
If the seven columns are a union of five columns of a ten-point
block and two columns of a sixteen-point block, two points avoiding
those columns cannot benefit from a two-oval completion. The
calculation only considers the nine masks from the preceding lemma.
-/

def excludes (y : ℕ) :=
  catalog.all (fun a => decide (9 < (symbols (y &&& a.2)).card) ||
    catalog.all (fun b => y &&& (a.2 &&& b.2) != 0))

def cert (m : ℕ) (p : P) (y : ℕ) : Prop :=
  y < 2 ^ 30 ∧ ∀ j : J, y.testBit ((shift p).ln j).val = true → free p j ∧ j ∉ symbols m

theorem rejected {m : ℕ} {p : P} {y : ℕ} (ht : cert m p y) (hy : excludes y = true) :
    ¬fit p (symbols m) := by
  rintro ⟨s,t,hs,hb_or,hps,hpt,hcov⟩
  let e := shift p
  have hh : e.pt p = 0 := shift_ok p
  have hot {s : Row} (h : oval s) (hp : p ∈ s) : Listed catalog (e.push s) := by
    refine origin_catalog (e.oval_push h) ?_
    rw [← hh,e.mem_push]
    exact hp
  obtain ⟨a,ha,_,ha'⟩ := hot hs hps
  obtain ⟨b,hb,_,hb'⟩ := hot hb_or hpt
  have hzero : y &&& (a.2 &&& b.2) = 0 := by
    apply disjoint_mask ht.1
    intro j hj hm
    obtain ⟨j,rfl⟩ := e.ln.surjective j
    rw [Nat.testBit_and,Bool.and_eq_true] at hm
    obtain ⟨hf,hn⟩ := ht.2 j hj
    rcases hcov j hf with hx | hx | hx
    · have hq := (e.mem_col _ _).mpr hx
      rw [← ha',mem_avoid] at hq
      simp [hq] at hm
    · have hq := (e.mem_col _ _).mpr hx
      rw [← hb',mem_avoid] at hq
      simp [hq] at hm
    · exact hn hx
  have hs : symbols (y &&& a.2) ⊆ cols (e.push t) := by
    intro j hj
    rw [mem_symbols,Nat.testBit_and,Bool.and_eq_true] at hj
    rw [← hb',mem_avoid]
    have hm := congrArg (fun z : ℕ => z.testBit j.val) hzero
    simp [Nat.testBit_and,hj.1,hj.2] at hm
    exact hm
  have hle := card_le_card hs
  rw [(e.oval_push hb_or).2] at hle
  have hn := List.all_eq_true.mp hy a ha
  rw [Bool.or_eq_true,decide_eq_true_eq] at hn
  have ht := List.all_eq_true.mp (hn.resolve_left (by omega)) b hb
  simp [hzero] at ht

def holes (D : Col) := ∃ p ∈ common D, ∃ q ∈ common D, p ≠ q ∧ ¬fit p D ∧ ¬fit q D

theorem holes_of_reject {m : ℕ} {p q : P} {x y : ℕ}
    (hh : p ∈ common (symbols m) ∧ q ∈ common (symbols m) ∧ p ≠ q ∧
      cert m p x ∧ cert m q y) (hx : excludes x = true) (hy : excludes y = true) :
    holes (symbols m) := by
  obtain ⟨hp,hq,hn,hpx,hqy⟩ := hh
  exact ⟨p,hp,q,hq,hn,rejected hpx hx,rejected hqy hy⟩


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject485253982 : excludes 485253982 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject499325406 : excludes 499325406 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject954430158 : excludes 954430158 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject967588762 : excludes 967588762 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject493042522 : excludes 493042522 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject766276314 : excludes 766276314 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject954674012 : excludes 954674012 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject753816270 : excludes 753816270 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject836989846 : excludes 836989846 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject233400790 : excludes 233400790 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject367485774 : excludes 367485774 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject703404750 : excludes 703404750 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject829238110 : excludes 829238110 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject224875230 : excludes 224875230 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject351099606 : excludes 351099606 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem reject359557978 : excludes 359557978 = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem gap71524416 : holes (symbols 71524416) :=
  holes_of_reject (p := 11) (q := 14) (by unfold cert; decide +kernel)
    reject485253982 reject499325406

set_option maxHeartbeats 800000 in
theorem gap138807810 : holes (symbols 138807810) :=
  holes_of_reject (p := 7) (q := 9) (by unfold cert; decide +kernel)
    reject954430158 reject967588762

set_option maxHeartbeats 800000 in
theorem gap541466690 : holes (symbols 541466690) :=
  holes_of_reject (p := 4) (q := 9) (by unfold cert; decide +kernel)
    reject493042522 reject766276314

set_option maxHeartbeats 800000 in
theorem gap69290504 : holes (symbols 69290504) :=
  holes_of_reject (p := 2) (q := 19) (by unfold cert; decide +kernel)
    reject954674012 reject753816270

set_option maxHeartbeats 800000 in
theorem gap201540098 : holes (symbols 201540098) :=
  holes_of_reject (p := 3) (q := 18) (by unfold cert; decide +kernel)
    reject836989846 reject233400790

set_option maxHeartbeats 800000 in
theorem gap671179266 : holes (symbols 671179266) :=
  holes_of_reject (p := 2) (q := 7) (by unfold cert; decide +kernel)
    reject367485774 reject703404750

set_option maxHeartbeats 800000 in
theorem gap205596736 : holes (symbols 205596736) :=
  holes_of_reject (p := 4) (q := 16) (by unfold cert; decide +kernel)
    reject829238110 reject224875230

set_option maxHeartbeats 800000 in
theorem gap606158920 : holes (symbols 606158920) :=
  holes_of_reject (p := 10) (q := 11) (by unfold cert; decide +kernel)
    reject351099606 reject359557978
set_option maxHeartbeats 1600000 in
theorem no_cut : ∀ i ∈ symbols 71778306, ∀ j ∈ symbols 71778306, i ≠ j →
    (common {i,j}).card < 16 ∨ (common (symbols 71778306 \ {i,j})).card < 10 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem mask_holes {m : ℕ} (hm : m ∈ sevenList)
    {D E : Col} (hD : D.card ≤ 5) (hE : E.card ≤ 2)
    (hu : D ∪ E = symbols m) (h7 : (symbols m).card = 7)
    (hs : 10 ≤ (common D).card) (ht : 16 ≤ (common E).card) : holes (symbols m) := by
  simp only [sevenList,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hh := card_union_add_card_inter D E
    rw [hu,h7] at hh
    have h2 : E.card = 2 := by omega
    have hdis : Disjoint D E := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have he : symbols 71778306 \ E = D := by
      rw [← hu]
      ext j
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun hj => ⟨Or.inl hj,disjoint_left.mp hdis hj⟩⟩
    obtain ⟨i,j,hij,he'⟩ := card_eq_two.mp h2
    have sub : E ⊆ symbols 71778306 := by rw [← hu]; exact subset_union_right
    have ha := no_cut i (sub (by rw [he']; simp)) j (sub (by rw [he']; simp)) hij
    rw [← he',he] at ha
    omega
  · exact gap71524416
  · exact gap138807810
  · exact gap541466690
  · exact gap69290504
  · exact gap201540098
  · exact gap671179266
  · exact gap205596736
  · exact gap606158920

theorem fit_holes {p : P} {D E : Col} (h : fit p (D ∪ E))
    (hD : D.card ≤ 5) (hE : E.card ≤ 2)
    (hs : 10 ≤ (common D).card) (ht : 16 ≤ (common E).card) : holes (D ∪ E) := by
  have hc := classify h
  have hu := card_union_le D E
  have h7 : (D ∪ E).card = 7 := by omega
  obtain ⟨e,m,hm,he⟩ := hc.2.2 h7
  have han (F : Col) : (common (move e F)).card = (common F).card := by
    rw [common_move,Rename.push,card_map]
  have himg : move e D ∪ move e E = symbols m := by
    rw [← he]
    ext i
    obtain ⟨j,rfl⟩ := e.ln.surjective i
    rw [mem_union,mem_move,mem_move,mem_move,mem_union]
  have hh := mask_holes hm (D := move e D) (E := move e E)
    (by rwa [move_card]) (by rwa [move_card]) himg (by rw [← he,move_card,h7])
    (by rwa [han]) (by rwa [han])
  rw [← he] at hh
  obtain ⟨u,hu,v,hv,hne,hnu,hnv⟩ := hh
  obtain ⟨u,rfl⟩ := e.pt.surjective u
  obtain ⟨v,rfl⟩ := e.pt.surjective v
  rw [common_move,e.mem_push] at hu hv
  exact ⟨u,hu,v,hv,fun he => hne (congrArg e.pt he),
    fun h => hnu (fit_move h e),fun h => hnv (fit_move h e)⟩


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


/-! Bounds used for both tall and short blocks. -/

def rate (s : Row) : ℕ := if s.card ≤ 5 then 2 else 1
def charge (s : Row) := s.card * rate s

structure Block (s : Row) : Prop where
  closed : Closed s
  lower : 2 ≤ s.card
  width : 2 ≤ (cols s).card
  non : ¬oval s

namespace Block

variable {s : Row} (h : Block s)
include h

theorem upper : s.card ≤ 16 := by
  have hh := tall_limit s 2 h.width
  omega

omit h in
theorem small : s.card ≤ 5 → charge s ≤ 10 := by
  intro hs
  rw [charge,rate,ite_eq_left hs]
  omega

theorem max_charge : charge s ≤ 16 := by
  by_cases hs : s.card ≤ 5
  · have := Block.small hs
    omega
  · rw [charge,rate,ite_eq_right hs,Nat.mul_one]
    exact h.upper

theorem short_width (hs : s.card ≤ 5) : (cols s).card ≤ 19 ∧
    (3 ≤ s.card → (cols s).card ≤ 15) ∧ (s.card = 5 → (cols s).card ≤ 10) := by
  have he := excess_mono ∅ s (empty_subset s)
  have ht : touched s = univ \ cols s := by ext j; simp [touched]
  rw [ht,card_sdiff_of_subset (subset_univ _),card_univ,card_empty] at he
  have h30 : Fintype.card J = 30 := by decide
  have hn := card_le_univ (cols s)
  have hl := h.lower
  have ho : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 := by omega
  rcases ho with hh|hh|hh|hh <;> rw [hh] at he ⊢ <;> omega

theorem six_width (hs : 6 ≤ s.card) : (cols s).card ≤ 8 := by
  by_cases h7 : 7 ≤ s.card
  · have := mid_limit hs 8 6 no78
    omega
  · have h6 : s.card = 6 := by omega
    have he := excess_mono ∅ s (empty_subset s)
    have ht : touched s = univ \ cols s := by ext j; simp [touched]
    rw [ht,card_sdiff_of_subset (subset_univ _),card_univ,card_empty,h6] at he
    have h30 : Fintype.card J = 30 := by decide
    have hn := card_le_univ (cols s)
    have h9 : (cols s).card ≠ 9 := fun h9 => h.non ⟨h6,h9⟩
    omega

end Block

theorem nine_width {s : Row} (hs : 9 ≤ s.card) : (cols s).card ≤ 5 := by
  have := mid_limit (s := s) (by omega) 6 8 no96
  omega

theorem seven_width {s : Row} (hs : 7 ≤ s.card) : (cols s).card ≤ 7 := by
  have := mid_limit (s := s) (by omega) 8 6 no78
  omega

theorem large_rate {s : Row} (hs : 6 ≤ s.card) : rate s = 1 := by
  unfold rate
  split_ifs <;> omega

theorem large_charge {s : Row} (hs : 6 ≤ s.card) : charge s = s.card := by
  rw [charge,large_rate hs,Nat.mul_one]

/-! Points omitted by two blocks. -/

def direction (j : J) : ℕ := j.val / 5

theorem parallel_or_cross : ∀ j k : J, direction j = direction k ∨
    (onLine j ∩ onLine k).Nonempty := by decide +kernel

theorem parallel_disjoint : ∀ j k : J, j ≠ k → direction j = direction k →
    (onLine j ∩ onLine k).card = 0 := by decide +kernel

theorem four_parallel : ∀ p : P, ∀ k : J,
    #(univ.filter (fun j : J => free p j ∧ direction j = direction k)) = 4 := by
  decide +kernel

theorem crossing {Y Z : Row} {j k : J} (hj : j ∈ cols Y) (hk : k ∈ cols Z)
    (hne : direction j ≠ direction k) :
    ∃ p ∈ (univ : Row) \ (Y ∪ Z), p ∈ onLine j ∩ onLine k := by
  obtain ⟨p,hp⟩ := (parallel_or_cross j k).resolve_left hne
  refine ⟨p,mem_sdiff.mpr ⟨mem_univ _,?_⟩,hp⟩
  obtain ⟨hpj,hpk⟩ := mem_inter.mp hp
  intro hm
  rcases mem_union.mp hm with hy | hz
  · exact (mem_filter.mp hpj).2 (mem_cols.mp hj p hy)
  · exact (mem_filter.mp hpk).2 (mem_cols.mp hk p hz)

theorem one_omitted {Y Z : Row} (hy : Block Y) (hz : Block Z)
    {p : P} (hp : p ∈ Y ∩ Z) (hw : 5 ≤ (cols Y ∪ cols Z).card) : (Y ∪ Z).card ≤ 24 := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (cols Y).card by have := hy.width; omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (cols Z).card by have := hz.width; omega)
  by_contra hn
  have he (a : J) (ha : a ∈ cols Y) (b : J) (hb : b ∈ cols Z) :
      direction a = direction b := by
    by_contra hd
    obtain ⟨q,hq,_⟩ := crossing ha hb hd
    have hl := card_pos.mpr (show ((univ : Row) \ (Y ∪ Z)).Nonempty from ⟨q,hq⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at hl
    have : Fintype.card P = 25 := by decide
    omega
  have hs : cols Y ∪ cols Z ⊆ univ.filter (fun i : J => free p i ∧ direction i = direction k) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with h | h
    · exact ⟨mem_cols.mp h p (mem_inter.mp hp).1,he i h k hk⟩
    · exact ⟨mem_cols.mp h p (mem_inter.mp hp).2,(he j hj i h).symm.trans (he j hj k hk)⟩
  have hl := card_le_card hs
  rw [four_parallel] at hl
  omega

private theorem parallel_size (a b : ℕ) (ha : 12 ≤ a) (hb : 3 ≤ b)
    (bound : b * 5 ≤ 25 - a) : False := by omega

private theorem concurrent_size (a b : ℕ) (ha : 13 ≤ a) (hb : 3 ≤ b)
    (bound : b * 4 ≤ 25 - a - 1) : False := by omega

section
set_option maxHeartbeats 3200000
-- The constructor-name style check exceeds its own budget on the two incidence arguments.
set_option linter.constructorNameAsVariable false

theorem not_parallel {Y : Row} (hy : 12 ≤ Y.card) (hw : 3 ≤ (cols Y).card) (j : J) :
    ∃ k ∈ cols Y, direction k ≠ direction j := by
  by_contra! hn
  have hd : (↑(cols Y) : Set J).PairwiseDisjoint onLine := by
    intro k hk l hl hne
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
      (parallel_disjoint k l hne ((hn k hk).trans (hn l hl).symm)))
  have hh : ((cols Y).biUnion onLine).card = (cols Y).card * 5 := by
    rw [card_biUnion hd]
    simp [on_five]
  have hs : (cols Y).biUnion onLine ⊆ (univ : Row) \ Y := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨k,hk,hp⟩ := hp
    exact mem_sdiff.mpr ⟨mem_univ _,fun hm => (mem_filter.mp hp).2 (mem_cols.mp hk p hm)⟩
  have hl := card_le_card hs
  rw [hh,card_sdiff_of_subset (subset_univ _),card_univ] at hl
  exact parallel_size _ _ hy hw hl

theorem not_concurrent {Z : Row} (hz : 13 ≤ Z.card) (hw : 3 ≤ (cols Z).card)
    (p : P) (h : ∀ j ∈ cols Z, p ∈ onLine j) : False := by
  let L := fun j => (onLine j).erase p
  have hd : (↑(cols Z) : Set J).PairwiseDisjoint L := by
    intro k hk l hl hne
    refine disjoint_left.mpr ?_
    intro q hq hq'
    obtain ⟨hne',hqk⟩ := mem_erase.mp hq
    have hql := (mem_erase.mp hq').2
    have hv (r : J) (hr : r ∈ cols Z) (hqr : q ∈ onLine r) :
        r ∈ lines q ∩ lines p := mem_inter.mpr
      ⟨mem_lines.mpr (mem_filter.mp hqr).2,mem_lines.mpr (mem_filter.mp (h r hr)).2⟩
    exact hne (card_le_one.mp (le_of_eq (pairCount q p hne')) k (hv k hk hqk) l (hv l hl hql))
  have hh : ((cols Z).biUnion L).card = (cols Z).card * 4 := by
    rw [card_biUnion hd]
    calc
      _ = ∑ _j ∈ cols Z, (4 : ℕ) := by
        apply sum_congr rfl
        intro j hj
        unfold L
        rw [card_erase_of_mem (h j hj),on_five]
      _ = _ := by simp
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hw)
  have hn : p ∉ Z := fun hp => (mem_filter.mp (h j hj)).2 (mem_cols.mp hj p hp)
  have hs : (cols Z).biUnion L ⊆ ((univ : Row) \ Z).erase p := by
    intro q hq
    rw [mem_biUnion] at hq
    obtain ⟨k,hk,hq⟩ := hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨mem_univ _,fun hm =>
      (mem_filter.mp hq).2 (mem_cols.mp hk q hm)⟩⟩
  have hl := card_le_card hs
  rw [hh,card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _,hn⟩),
    card_sdiff_of_subset (subset_univ _),card_univ] at hl
  exact concurrent_size _ _ hz hw hl

end

theorem two_omitted {Y Z : Row} (hy : 12 ≤ Y.card) (hz : 13 ≤ Z.card)
    (hwy : 3 ≤ (cols Y).card) (hwz : 3 ≤ (cols Z).card) : (Y ∪ Z).card ≤ 23 := by
  by_contra hn
  have hu : ((univ : Row) \ (Y ∪ Z)).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have : Fintype.card P = 25 := by decide
    omega
  have he (j : J) (hj : j ∈ cols Z) : ∃ p ∈ (univ : Row) \ (Y ∪ Z), p ∈ onLine j := by
    obtain ⟨k,hk,hne⟩ := not_parallel hy hwy j
    obtain ⟨p,hp,hm⟩ := crossing hk hj hne
    exact ⟨p,hp,(mem_inter.mp hm).2⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (cols Z).card by omega)
  obtain ⟨p,hp,_⟩ := he j hj
  apply not_concurrent hz hwz p
  intro k hk
  obtain ⟨q,hq,hm⟩ := he k hk
  rw [card_le_one.mp hu p hp q hq]
  exact hm

/-! The accounting argument. Add one to the local cost at every
point of each of the two fixed blocks. The required total is then
sixty-five. A point costing at most two needs either two ovals
or, on the four-point block, one oval together with that block. -/

def coin (s : Row) (p : P) : ℕ := if p ∈ s then 1 else 0
def price (s : Row) (p : P) := coin s p * rate s
def useAt (s : Row) (p : P) : Col := if p ∈ s then cols s else ∅
def offer (X Y Z : Row) (p : P) := useAt X p ∪ (useAt Y p ∪ useAt Z p)

theorem coin_sum (s : Row) : (∑ p : P, coin s p) = s.card := by
  unfold coin
  rw [← sum_filter]
  have he : univ.filter (fun p => p ∈ s) = s := by ext; simp
  simp [he]

theorem price_sum (s : Row) : (∑ p : P, price s p) = charge s := by
  calc
    _ = ∑ p : P, if p ∈ s then rate s else 0 := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p ∈ s <;> simp [price,coin,hp]
    _ = _ := by
      rw [← sum_filter]
      have he : univ.filter (fun p => p ∈ s) = s := by ext; simp
      simp [he,charge]

theorem price_large {s : Row} (hs : 6 ≤ s.card) (p : P) : price s p = coin s p := by
  rw [price,large_rate hs,Nat.mul_one]

theorem upper_price {s : Row} (hs : 6 ≤ s.card) (p : P) : price s p ≤ 1 := by
  rw [price_large hs]
  unfold coin
  split_ifs <;> decide

theorem use_subset (s : Row) (p : P) : useAt s p ⊆ cols s := by
  unfold useAt
  split <;> simp

theorem offer_bound (X Y Z : Row) (p : P) :
    (offer X Y Z p).card ≤ (cols X).card + (cols Y).card + (cols Z).card := by
  have hh := card_union_le (useAt X p) (useAt Y p ∪ useAt Z p)
  have hl := card_union_le (useAt Y p) (useAt Z p)
  have hx := card_le_card (use_subset X p)
  have hy := card_le_card (use_subset Y p)
  have hz := card_le_card (use_subset Z p)
  unfold offer
  omega

theorem offered_pair {X Y Z : Row} {p : P} (hx : p ∉ X) (hy : p ∈ Y) (hz : p ∈ Z) :
    offer X Y Z p = cols Y ∪ cols Z := by simp [offer,useAt,hx,hy,hz]

theorem threshold {f : P → ℕ} {u : P → ℕ}
    (h : ∀ p, 4 ≤ f p + u p) (hu : (∑ p : P, u p) ≤ 35) : 65 ≤ ∑ p : P, f p := by
  have hs : (∑ _p : P, (4 : ℕ)) ≤ ∑ p : P, (f p + u p) := sum_le_sum (fun p _ => h p)
  have hundred : (∑ _p : P, (4 : ℕ)) = 100 := by simp [P]
  rw [hundred,sum_add_distrib] at hs
  omega

def single (p : P) (B : Row) (D : Col) : Prop :=
  5 ≤ D.card ∧ ∃ s : Row, oval s ∧ p ∈ s ∧
    ∀ j, free p j → j ∈ cols s ∨ j ∈ cols B ∨ j ∈ D

structure Bill (B X Y Z : Row) (f : P → ℕ) : Prop where
  x : Block X
  y : Block Y
  z : Block Z
  base : B.card = 4
  heavy : 36 ≤ charge X + charge Y + charge Z
  four : ∀ p, 4 ≤ f p + price X p + price Y p + price Z p
  start : ∀ p ∈ B, 1 ≤ f p
  size : ∀ p, 24 ≤ 9 * f p + 2 * coin B p + (offer X Y Z p).card
  pair : ∀ p, f p ≤ 2 → p ∉ B → fit p (offer X Y Z p)
  one : ∀ p, f p ≤ 2 → p ∈ B → single p B (offer X Y Z p)

namespace Bill

variable {B X Y Z : Row} {f : P → ℕ} (h : Bill B X Y Z f)
include h

theorem first_swap : Bill B Y X Z f where
  x := h.y
  y := h.x
  z := h.z
  base := h.base
  heavy := by rw [Nat.add_comm (charge Y) (charge X)]; exact h.heavy
  four := by intro p; have := h.four p; omega
  start := h.start
  size := by simpa only [offer,union_left_comm] using h.size
  pair := by simpa only [offer,union_left_comm] using h.pair
  one := by simpa only [offer,union_left_comm] using h.one

theorem last_swap : Bill B X Z Y f where
  x := h.x
  y := h.z
  z := h.y
  base := h.base
  heavy := by have := h.heavy; omega
  four := by intro p; have := h.four p; omega
  start := h.start
  size := by simpa only [offer,union_comm,union_left_comm,union_assoc] using h.size
  pair := by simpa only [offer,union_comm,union_left_comm,union_assoc] using h.pair
  one := by simpa only [offer,union_comm,union_left_comm,union_assoc] using h.one

theorem enough_one {p : P} (hn : (offer X Y Z p).card ≤ 23) : 1 ≤ f p := by
  by_cases hp : p ∈ B
  · exact h.start p hp
  have hh := h.size p
  rw [coin,ite_eq_right hp] at hh
  omega

theorem enough_two {p : P} (hn : (offer X Y Z p).card ≤ 12) : 2 ≤ f p := by
  have hh := h.size p
  unfold coin at hh
  split_ifs at hh <;> omega

theorem both_small (hx : X.card ≤ 5) (hy : Y.card ≤ 5) : 65 ≤ ∑ p : P, f p := by
  have hwt := h.heavy
  have hz := h.z.max_charge
  have h₁ : charge X = X.card * 2 := by rw [charge,rate,ite_eq_left hx]
  have h₂ : charge Y = Y.card * 2 := by rw [charge,rate,ite_eq_left hy]
  have hx5 : X.card = 5 := by omega
  have hy5 : Y.card = 5 := by omega
  have hz6 : 6 ≤ Z.card := by
    by_contra hn
    have := Block.small (s := Z) (by omega)
    omega
  rw [large_charge hz6] at hwt
  have hwx := (h.x.short_width hx).2.2 hx5
  have hwy := (h.y.short_width hy).2.2 hy5
  have hwz := (tall_width Z).1 (by omega)
  apply threshold (u := fun p => coin X p + coin Y p + 1)
  · intro p
    have ho := offer_bound X Y Z p
    have hn := h.enough_one (p := p) (by omega)
    have hpair : p ∉ X ∨ p ∉ Y → 2 ≤ f p := by
      intro hp
      apply h.enough_two
      rcases hp with hpx | hpy
      · have hs : offer X Y Z p ⊆ cols Y ∪ cols Z := by
          unfold offer
          rw [show useAt X p = ∅ by simp [useAt,hpx],empty_union]
          exact union_subset_union (use_subset _ _) (use_subset _ _)
        have := (card_le_card hs).trans (card_union_le _ _)
        omega
      · have hs : offer X Y Z p ⊆ cols X ∪ cols Z := by
          unfold offer
          rw [show useAt Y p = ∅ by simp [useAt,hpy],empty_union]
          exact union_subset_union (use_subset _ _) (use_subset _ _)
        have := (card_le_card hs).trans (card_union_le _ _)
        omega
    by_cases hpx : p ∈ X
    · by_cases hpy : p ∈ Y
      · simp only [coin,ite_eq_left hpx,ite_eq_left hpy]
        omega
      · have := hpair (Or.inr hpy)
        simp only [coin,ite_eq_left hpx,ite_eq_right hpy]
        omega
    by_cases hpy : p ∈ Y
    · have := hpair (Or.inl hpx)
      simp only [coin,ite_eq_right hpx,ite_eq_left hpy]
      omega
    · have hh := h.four p
      have := upper_price hz6 p
      have hpx' : price X p = 0 := by simp [price,coin,hpx]
      have hpy' : price Y p = 0 := by simp [price,coin,hpy]
      omega
  · simp only [sum_add_distrib,coin_sum]
    have h25 : (∑ _p : P, (1 : ℕ)) = 25 := by simp [P]
    omega

/-! If two of the three pairs are too narrow, every discounted
point outside the four-point block must lie in the same pair. -/

theorem in_first {p : P} (hp : f p ≤ 2) (hb : p ∉ B)
    (hw : (cols Y).card + (cols Z).card ≤ 6) : p ∈ X := by
  by_contra hn
  have hh := (classify (h.pair p hp hb)).1
  have hs : offer X Y Z p ⊆ cols Y ∪ cols Z := by
    unfold offer
    rw [show useAt X p = ∅ by simp [useAt,hn],empty_union]
    exact union_subset_union (use_subset _ _) (use_subset _ _)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

theorem narrow (hw : (cols X).card + (cols Y).card + (cols Z).card ≤ 12)
    (hx : (cols X).card + (cols Z).card ≤ 6) (hy : (cols Y).card + (cols Z).card ≤ 6) :
    65 ≤ ∑ p : P, f p := by
  let D := (univ : Row).filter (fun p => f p ≤ 2 ∧ p ∉ B)
  have hd {p : P} (hp : p ∈ D) : fit p (offer X Y Z p) ∧ p ∈ X ∧ p ∈ Y := by
    obtain ⟨hl,hb⟩ := (mem_filter.mp hp).2
    exact ⟨h.pair p hl hb,h.in_first hl hb hy,h.first_swap.in_first hl hb hx⟩
  have hcard : D.card ≤ 6 := by
    by_cases hne : D.Nonempty
    · have hmin : ∃ p ∈ D, ∀ q ∈ D, p ∈ Z → q ∈ Z := by
        by_cases hsub : D ⊆ Z
        · obtain ⟨p,hp⟩ := hne
          exact ⟨p,hp,fun _ hq _ => hsub hq⟩
        · obtain ⟨p,hp,hn⟩ := not_subset.mp hsub
          exact ⟨p,hp,fun _ _ hpz => (hn hpz).elim⟩
      obtain ⟨p,hp,hmin⟩ := hmin
      have hs : D ⊆ common (offer X Y Z p) := by
        intro q hq
        obtain ⟨_,hqx,hqy⟩ := hd hq
        apply mem_common.mpr
        intro j hj
        rcases mem_union.mp hj with h1 | h2
        · exact mem_cols.mp (use_subset _ _ h1) q hqx
        rcases mem_union.mp h2 with h2 | h3
        · exact mem_cols.mp (use_subset _ _ h2) q hqy
        by_cases hpz : p ∈ Z
        · exact mem_cols.mp (use_subset _ _ h3) q (hmin q hq hpz)
        · simp [useAt,hpz] at h3
      exact (card_le_card hs).trans (classify (hd hp).1).2.1
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp
  apply threshold (u := fun p => 1 + coin B p + coin D p)
  · intro p
    have hh := h.enough_two ((offer_bound X Y Z p).trans hw)
    by_cases hp : p ∈ B
    · rw [show coin B p = 1 by simp [coin,hp]]
      omega
    by_cases hl : f p ≤ 2
    · have hd : p ∈ D := mem_filter.mpr ⟨mem_univ _,hl,hp⟩
      rw [show coin D p = 1 by simp [coin,hd]]
      omega
    · omega
  · simp only [sum_add_distrib,coin_sum,h.base]
    have h25 : (∑ _p : P, (1 : ℕ)) = 25 := by simp [P]
    omega

end Bill

def discount (X Y Z : Row) (f : P → ℕ) :=
  (Y ∩ Z).filter (fun p => p ∉ X ∧ f p ≤ 2)

@[simp] theorem mem_discount {X Y Z : Row} {f : P → ℕ} {p : P} :
    p ∈ discount X Y Z f ↔ p ∈ Y ∩ Z ∧ p ∉ X ∧ f p ≤ 2 := mem_filter

theorem discount_sub (X Y Z : Row) (f : P → ℕ) : discount X Y Z f ⊆ Y ∩ Z :=
  filter_subset _ _

namespace Bill

variable {B X Y Z : Row} {f : P → ℕ} (h : Bill B X Y Z f)
include h

omit h in
theorem disc_offer {p : P} (hp : p ∈ discount X Y Z f) :
    offer X Y Z p = cols Y ∪ cols Z := by
  obtain ⟨hm,hx,_⟩ := mem_discount.mp hp
  obtain ⟨hy,hz⟩ := mem_inter.mp hm
  exact offered_pair hx hy hz

theorem disc_fit {p : P} (hp : p ∈ discount X Y Z f) (hb : p ∉ B) :
    fit p (cols Y ∪ cols Z) := by
  rw [← disc_offer hp]
  exact h.pair p (mem_discount.mp hp).2.2 hb

theorem disc_unique {p q : P} (hp : p ∈ discount X Y Z f) (hq : q ∈ discount X Y Z f)
    (hb : p ∈ B) (hb' : q ∈ B) : p = q := by
  by_contra hn
  have hh := h.one p (mem_discount.mp hp).2.2 hb
  rw [disc_offer hp] at hh
  obtain ⟨_,s,hs,_,hcov⟩ := hh
  obtain ⟨j,hpj,hqj,hjs⟩ := find_line hs hn
  have hm := mem_discount.mp hq
  obtain ⟨hy,hz⟩ := mem_inter.mp hm.1
  rcases hcov j hpj with h1 | h2 | h3
  · exact hjs h1
  · exact hqj (mem_cols.mp h2 q hb')
  · rcases mem_union.mp h3 with hy' | hz'
    · exact hqj (mem_cols.mp hy' q hy)
    · exact hqj (mem_cols.mp hz' q hz)

theorem disc_strict (hy : Y.card = 10) (hz : Z.card = 16)
    {p : P} (hp : p ∈ discount X Y Z f) (hb : p ∉ B) :
    (discount X Y Z f).card < (Y ∩ Z).card := by
  have hf := h.disc_fit hp hb
  have hdy := nine_width (s := Y) (by omega)
  have hdz := (tall_width Z).1 (by omega)
  have hcy := card_le_card (common_contains Y)
  have hcz := card_le_card (common_contains Z)
  obtain ⟨a,ha,b,hb',hne,hna,hnb⟩ := fit_holes hf hdy hdz (by omega) (by omega)
  rw [union_common h.y.closed h.z.closed] at ha hb'
  apply card_lt_card
  refine ⟨discount_sub _ _ _ _,?_⟩
  intro hi
  have hab : a ∈ B := by
    by_contra hn
    exact hna (h.disc_fit (hi ha) hn)
  have hbb : b ∈ B := by
    by_contra hn
    exact hnb (h.disc_fit (hi hb') hn)
  exact hne (h.disc_unique (hi ha) (hi hb') hab hbb)

theorem capped (hy : 6 ≤ Y.card) (hz : 6 ≤ Z.card)
    (hyz : (cols Y).card + (cols Z).card ≤ 7)
    (hwidth : (X.card ≤ 5 ∧ (cols X).card + (cols Y).card + (cols Z).card ≤ 23) ∨
      (6 ≤ X.card ∧ (cols X).card + (cols Y).card + (cols Z).card ≤ 12))
    (htotal : charge X + (Y ∪ Z).card + (discount X Y Z f).card ≤ 35) :
    65 ≤ ∑ p : P, f p := by
  apply threshold (u := fun p => price X p + coin (Y ∪ Z) p + coin (discount X Y Z f) p)
  · intro p
    by_cases hm : p ∈ Y ∩ Z
    · obtain ⟨hpy,hpz⟩ := mem_inter.mp hm
      have hu : coin (Y ∪ Z) p = 1 := by simp [coin,hpy]
      rw [hu]
      by_cases hpx : p ∈ X
      · have ho := offer_bound X Y Z p
        rcases hwidth with ⟨hx,hw⟩ | ⟨hx,hw⟩
        · have := h.enough_one (ho.trans hw)
          have hpr : price X p = 2 := by simp [price,coin,rate,hpx,hx]
          omega
        · have := h.enough_two (ho.trans hw)
          have hpr : price X p = 1 := by rw [price_large hx]; simp [coin,hpx]
          omega
      by_cases hl : f p ≤ 2
      · have hp : p ∈ discount X Y Z f := mem_discount.mpr ⟨hm,hpx,hl⟩
        have hn : (offer X Y Z p).card ≤ 12 := by
          rw [disc_offer hp]
          have := card_union_le (cols Y) (cols Z)
          omega
        have := h.enough_two hn
        rw [show coin (discount X Y Z f) p = 1 by simp only [coin,ite_eq_left hp]]
        omega
      · omega
    · have hh := h.four p
      rw [price_large hy,price_large hz] at hh
      have he : coin (Y ∪ Z) p = coin Y p + coin Z p := by
        by_cases hpy : p ∈ Y
        · have hpz : p ∉ Z := fun hpz => hm (mem_inter.mpr ⟨hpy,hpz⟩)
          simp [coin,hpy,hpz]
        · simp [coin,hpy]
      omega
  · simpa only [sum_add_distrib,price_sum,coin_sum] using htotal

theorem upper_disc (honly : discount X Y Z f ⊆ B) : (discount X Y Z f).card ≤ 1 :=
  card_le_one.mpr (fun _ hp _ hq => h.disc_unique hp hq (honly hp) (honly hq))

theorem lower_union (honly : discount X Y Z f ⊆ B) :
    (Y ∪ Z).card + (discount X Y Z f).card ≤ 25 := by
  by_cases hn : (discount X Y Z f).Nonempty
  · obtain ⟨p,hp⟩ := hn
    have hh := h.one p (mem_discount.mp hp).2.2 (honly hp)
    rw [disc_offer hp] at hh
    have hu := one_omitted h.y h.z (mem_discount.mp hp).1 hh.1
    have hd := h.upper_disc honly
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.add_zero]
    exact (card_le_univ _).trans (by decide)

theorem first_ten (hx : X.card ≤ 10) (hy : 6 ≤ Y.card) (hyz : Y.card ≤ Z.card) :
    65 ≤ ∑ p : P, f p := by
  have hz : 6 ≤ Z.card := by omega
  have ht := h.heavy
  rw [large_charge hy,large_charge hz] at ht
  have hcx : charge X ≤ 10 := by
    by_cases h5 : X.card ≤ 5
    · exact Block.small h5
    · rwa [large_charge (show 6 ≤ X.card by omega)]
  have h16 := h.z.upper
  have hwy := nine_width (s := Y) (by omega)
  have hy' := tall_width Y
  have hz' := tall_width Z
  have hpair : (cols Y).card + (cols Z).card ≤ 7 := by omega
  apply h.capped hy hz hpair
  · by_cases hsm : X.card ≤ 5
    · left
      have hw := h.x.short_width hsm
      have hc : charge X = X.card * 2 := by rw [charge,rate,ite_eq_left hsm]
      have := h.x.lower
      exact ⟨hsm,by omega⟩
    · right
      have h6 : 6 ≤ X.card := by omega
      rw [large_charge h6] at ht
      refine ⟨h6,?_⟩
      by_cases h9 : 9 ≤ X.card
      · have := nine_width h9
        omega
      by_cases h7 : 7 ≤ X.card
      · have := seven_width h7
        omega
      · have := h.x.six_width h6
        omega
  · by_cases honly : discount X Y Z f ⊆ B
    · have := h.lower_union honly
      omega
    obtain ⟨p,hp,hb⟩ := not_subset.mp honly
    have hc := (classify (h.disc_fit hp hb)).1
    have hu := card_union_le (cols Y) (cols Z)
    have h10 : Y.card = 10 := by omega
    have hZ : Z.card = 16 := by omega
    have hl := h.disc_strict h10 hZ hp hb
    have := card_union_add_card_inter Y Z
    omega

theorem ordered (hxy : X.card ≤ Y.card) (hyz : Y.card ≤ Z.card) : 65 ≤ ∑ p : P, f p := by
  by_cases hy5 : Y.card ≤ 5
  · exact h.both_small (by omega) hy5
  have hy : 6 ≤ Y.card := by omega
  by_cases hx10 : X.card ≤ 10
  · exact h.first_ten hx10 hy hyz
  have hx : 6 ≤ X.card := by omega
  have hz : 6 ≤ Z.card := by omega
  have ht := h.heavy
  rw [large_charge hx,large_charge hy,large_charge hz] at ht
  have hwx := tall_width X
  have hwy := tall_width Y
  have hwz := tall_width Z
  have hsum : (cols X).card + (cols Y).card + (cols Z).card ≤ 12 := by omega
  have hpair : (cols Y).card + (cols Z).card ≤ 6 := by omega
  by_cases h1 : (cols X).card + (cols Z).card ≤ 6
  · exact h.narrow hsum h1 hpair
  by_cases h2 : (cols X).card + (cols Y).card ≤ 6
  · exact h.last_swap.narrow (by omega) h2 (by omega)
  have hc := two_omitted (Y := Y) (Z := Z) (by omega) (by omega) (by omega) (by omega)
  have honly : discount X Y Z f ⊆ B := by
    intro p hp
    by_contra hb
    have := (classify (h.disc_fit hp hb)).1
    have := card_union_le (cols Y) (cols Z)
    omega
  have hd := h.upper_disc honly
  apply h.capped hy hz (by omega) (Or.inr ⟨hx,hsum⟩)
  rw [large_charge hx]
  omega

theorem total : 65 ≤ ∑ p : P, f p := by
  by_cases hxy : X.card ≤ Y.card
  · by_cases hyz : Y.card ≤ Z.card
    · exact h.ordered hxy hyz
    · by_cases hxz : X.card ≤ Z.card
      · exact h.last_swap.ordered hxz (by omega)
      · exact h.last_swap.first_swap.ordered (by omega) hxy
  · by_cases hxz : X.card ≤ Z.card
    · exact h.first_swap.ordered (by omega) hxz
    · by_cases hyz : Y.card ≤ Z.card
      · exact h.first_swap.last_swap.ordered hyz (by omega)
      · exact h.first_swap.last_swap.first_swap.ordered (by omega) (by omega)

end Bill

/-! Relating a cost to the number of additional ovals it can use. -/

def home (p : P) := row (([3665,3715,5893,5513,3665,6307,3665,3715,5513,3665,3665,3665,
    5513,9417,17745,45441,72225,134337,272545,530049,1050833,2098505,4195523,8390417,
    16778885] : List ℕ).getD p.val 0)

theorem padding : ∀ p : P, (home p).card = 6 ∧ (cols (home p)).card = 9 ∧ p ∈ home p :=
  by decide +kernel

theorem home_oval (p : P) : oval (home p) := ⟨(padding p).1,(padding p).2.1⟩

def clear (p : P) : Col := univ \ lines p

@[simp] theorem mem_clear {p : P} {j : J} : j ∈ clear p ↔ free p j := by simp [clear]

theorem clear_card (p : P) : (clear p).card = 24 := by
  rw [clear,card_sdiff_of_subset (subset_univ _),card_univ,six]
  decide

def needs (A B X Y Z : Row) (p : P) : Col :=
  clear p \ (useAt A p ∪ (useAt B p ∪ offer X Y Z p))

def supplement (p : P) (W : Col) (k : ℕ) : Prop :=
  W = ∅ ∨
    (1 ≤ k ∧ ∃ s, oval s ∧ p ∈ s ∧ W ⊆ cols s) ∨
    (2 ≤ k ∧ ∃ s t, oval s ∧ p ∈ s ∧ oval t ∧ p ∈ t ∧ W ⊆ cols s ∪ cols t) ∨
    3 ≤ k

theorem one_more {p : P} {W : Col} {k : ℕ} (h : supplement p W k) (hk : k ≤ 1) :
    ∃ s, oval s ∧ p ∈ s ∧ W ⊆ cols s := by
  rcases h with he | ⟨_,hs⟩ | ⟨h2,_⟩ | h3
  · exact ⟨home p,home_oval p,(padding p).2.2,by rw [he]; simp⟩
  · exact hs
  · omega
  · omega

theorem two_more {p : P} {W : Col} {k : ℕ} (h : supplement p W k) (hk : k ≤ 2) :
    ∃ s t, oval s ∧ p ∈ s ∧ oval t ∧ p ∈ t ∧ W ⊆ cols s ∪ cols t := by
  rcases h with he | ⟨_,s,hs,hp,hw⟩ | ⟨_,ht⟩ | h3
  · exact ⟨home p,home p,home_oval p,(padding p).2.2,home_oval p,(padding p).2.2,
      by rw [he]; simp⟩
  · exact ⟨s,s,hs,hp,hs,hp,hw.trans subset_union_left⟩
  · exact ht
  · omega

theorem add_cover {p : P} {D : Col} {j : J} (hj : free p j)
    (hn : j ∉ D) : j ∈ clear p \ D := mem_sdiff.mpr ⟨mem_clear.mpr hj,hn⟩

theorem paid_one {A : Row} (ha : oval A) {p : P} {D : Col} {k : ℕ}
    (h : supplement p (clear p \ (useAt A p ∪ D)) k) (hk : k + coin A p ≤ 1) :
    ∃ s, oval s ∧ p ∈ s ∧ ∀ j, free p j → j ∈ cols s ∨ j ∈ D := by
  by_cases hp : p ∈ A
  · rw [coin,ite_eq_left hp] at hk
    have he : clear p \ (useAt A p ∪ D) = ∅ := by
      rcases h with he | ⟨h1,_⟩ | ⟨h2,_⟩ | h3
      · exact he
      all_goals omega
    refine ⟨A,ha,hp,?_⟩
    intro j hj
    have hh : j ∈ useAt A p ∪ D := by
      by_contra hn
      have := add_cover hj hn
      simp [he] at this
    simpa [useAt,hp] using hh
  · obtain ⟨s,hs,hps,hsub⟩ := one_more h (by omega)
    rw [useAt,ite_eq_right hp,empty_union] at hsub
    refine ⟨s,hs,hps,?_⟩
    intro j hj
    by_cases hn : j ∈ D
    · exact Or.inr hn
    · exact Or.inl (hsub (add_cover hj hn))

theorem paid_two {A : Row} (ha : oval A) {p : P} {D : Col} {k : ℕ}
    (h : supplement p (clear p \ (useAt A p ∪ D)) k) (hk : k + coin A p ≤ 2) :
    fit p D := by
  by_cases hp : p ∈ A
  · rw [coin,ite_eq_left hp] at hk
    obtain ⟨s,hs,hps,hsub⟩ := one_more h (by omega)
    rw [useAt,ite_eq_left hp] at hsub
    refine ⟨s,A,hs,ha,hps,hp,?_⟩
    intro j hj
    by_cases hn : j ∈ cols A ∪ D
    · exact Or.inr (mem_union.mp hn)
    · exact Or.inl (hsub (add_cover hj hn))
  · obtain ⟨s,t,hs,hps,ht,hpt,hsub⟩ := two_more h (by omega)
    rw [useAt,ite_eq_right hp,empty_union] at hsub
    refine ⟨s,t,hs,ht,hps,hpt,?_⟩
    intro j hj
    by_cases hn : j ∈ D
    · exact Or.inr (Or.inr hn)
    · rcases mem_union.mp (hsub (add_cover hj hn)) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

theorem coin_cap {s : Row} {n : ℕ} (hw : (cols s).card = n) (p : P) :
    (useAt s p).card = n * coin s p := by
  unfold useAt coin
  split_ifs <;> simp [hw]

theorem supplement_cap {p : P} {W : Col} {k : ℕ} (h : supplement p W k) (hs : W ⊆ clear p) :
    W.card ≤ 9 * k := by
  rcases h with he | ⟨h1,s,hs,_,hsub⟩ | ⟨h2,s,t,hs,_,ht,_,hsub⟩ | h3
  · simp [he]
  · have hh := card_le_card hsub
    rw [hs.2] at hh
    omega
  · have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [hs.2,ht.2] at hh
    omega
  · have hh := card_le_card hs
    rw [clear_card] at hh
    omega

theorem paid_cap {A B : Row} (ha : oval A) (hb : (cols B).card = 11)
    {p : P} {D : Col} {k : ℕ}
    (h : supplement p (clear p \ (useAt A p ∪ (useAt B p ∪ D))) k) :
    24 ≤ 9 * (k + coin A p + coin B p) + 2 * coin B p + D.card := by
  let G := useAt A p ∪ (useAt B p ∪ D)
  have he := card_sdiff_add_card_inter (clear p) G
  have hc : (clear p \ G).card ≤ 9 * k := supplement_cap h sdiff_subset
  have hi : (clear p ∩ G).card ≤ (useAt A p).card + (useAt B p ∪ D).card :=
    (card_le_card inter_subset_right).trans (card_union_le _ _)
  have hj := card_union_le (useAt B p) D
  rw [clear_card] at he
  rw [coin_cap ha.2] at hi
  rw [coin_cap hb] at hj
  omega

/-! The only opening-specific test is that each oval through
a point of the four-point block has one free column in common
with it. -/

structure Opening (B : Row) : Prop where
  size : B.card = 4
  width : (cols B).card = 11
  check : ∀ p ∈ B, ∀ w ∈ catalog, ∃ j ∈ cols B, w.2.testBit ((shift p).ln j).val = false

theorem Opening.meets {B : Row} (hb : Opening B) {p : P} (hp : p ∈ B)
    {s : Row} (hs : oval s) (hps : p ∈ s) : (cols s ∩ cols B).Nonempty := by
  have hh : 0 ∈ (shift p).push s := by rw [← shift_ok p,Rename.mem_push]; exact hps
  obtain ⟨w,hw,_,hw'⟩ := origin_catalog ((shift p).oval_push hs) hh
  obtain ⟨j,hj,h0⟩ := hb.check p hp w hw
  have hm : (shift p).ln j ∈ cols ((shift p).push s) := by
    rw [← hw',mem_avoid]
    exact h0
  exact ⟨j,mem_inter.mpr ⟨((shift p).mem_col _ _).mp hm,hj⟩⟩

theorem Opening.single {B : Row} (hb : Opening B) {p : P} (hp : p ∈ B)
    {D : Col} {s : Row} (hs : oval s) (hps : p ∈ s)
    (hc : ∀ j, free p j → j ∈ cols s ∨ j ∈ cols B ∪ D) : single p B D := by
  refine ⟨?_,s,hs,hps,fun _ hj => (hc _ hj).imp_right mem_union.mp⟩
  have hsub : clear p ⊆ cols s ∪ cols B ∪ D := by
    intro j hj
    rcases hc j (mem_clear.mp hj) with h | h
    · exact mem_union_left _ (mem_union_left _ h)
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have hw := (card_le_card hsub).trans (card_union_le _ _)
  have he := card_union_add_card_inter (cols s) (cols B)
  have ht := card_pos.mpr (hb.meets hp hs hps)
  rw [clear_card] at hw
  rw [hs.2,hb.width] at he
  omega

theorem pay_total {A B X Y Z : Row} (ha : oval A) (hb : Opening B)
    (hx : Block X) (hy : Block Y) (hz : Block Z)
    (ht : 36 ≤ charge X + charge Y + charge Z)
    (cost : P → ℕ)
    (h4 : ∀ p, 4 ≤ cost p + coin A p + coin B p + price X p + price Y p + price Z p)
    (hs : ∀ p, supplement p (needs A B X Y Z p) (cost p)) : 55 ≤ ∑ p : P, cost p := by
  let f := fun p => cost p + coin A p + coin B p
  have hh : Bill B X Y Z f := by
    refine ⟨hx,hy,hz,hb.size,ht,h4,?_,?_,?_,?_⟩
    · intro p hp
      dsimp only [f]
      rw [show coin B p = 1 by simp [coin,hp]]
      omega
    · intro p
      exact paid_cap ha hb.width (hs p)
    · intro p hp hn
      dsimp only [f] at hp
      have hh := hs p
      rw [needs,show useAt B p = ∅ by simp [useAt,hn],empty_union] at hh
      exact paid_two ha hh (by omega)
    · intro p hp hn
      dsimp only [f] at hp
      rw [show coin B p = 1 by simp [coin,hn]] at hp
      have hh := hs p
      rw [needs,show useAt B p = cols B by simp [useAt,hn]] at hh
      obtain ⟨s,hso,hps,hc⟩ := paid_one ha hh (by omega)
      exact hb.single hn hso hps hc
  have hu := hh.total
  unfold f at hu
  simp only [sum_add_distrib,coin_sum,ha.1,hb.size] at hu
  omega

def code (s : Row) : ℕ := ∑ i ∈ s, (2 : ℕ)^i.val

theorem code_step (s : Row) {p : P} (hp : p ∈ s) :
    code s = code (s.erase p) + 2^p.val := by
  unfold code
  exact (sum_erase_add _ (fun i : P => (2 : ℕ)^i.val) hp).symm

theorem all_below {s : Row} {n : ℕ} (h : ∀ i ∈ s, i.val < n + 1)
    (p : P) (hp : p.val = n) : ∀ i ∈ s.erase p, i.val < n := by
  intro i hi
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  have hh := h i hi
  have hn : i.val ≠ p.val := fun he => hne (Fin.ext he)
  omega

theorem code_bound (n : ℕ) (s : Row) (h : ∀ i ∈ s, i.val < n) : code s < 2 ^ n := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => (Nat.not_lt_zero _ (h i hi)))
    simp [he,code]
  | succ n ih =>
    rw [pow_succ]
    by_cases hn : ∃ p ∈ s, p.val = n
    · obtain ⟨p,hp,he⟩ := hn
      have hh := ih _ (all_below h p he)
      rw [code_step s hp,he]
      omega
    · have hh := ih s (fun i hi => by
        have := h i hi
        have hne : i.val ≠ n := fun he => hn ⟨i,hi,he⟩
        omega)
      omega

theorem code_unique {s t : Row} (hc : code s = code t) : s = t := by
  suffices hh : ∀ n : ℕ, ∀ a b : Row, code a = code b →
      (∀ i ∈ a, i.val < n) → (∀ i ∈ b, i.val < n) → a = b from
    hh 25 s t hc (fun i _ => i.isLt) (fun i _ => i.isLt)
  intro n
  induction n with
  | zero =>
    intro a b _ ha hb
    ext i
    exact ⟨fun hi => (Nat.not_lt_zero _ (ha i hi)).elim,
      fun hi => (Nat.not_lt_zero _ (hb i hi)).elim⟩
  | succ n ih =>
    intro a b he ha hb
    have common_last (x y : Row) (hxy : code x = code y)
        (hy : ∀ i ∈ y, i.val < n + 1) (p : P) (hp : p ∈ x) (hn : p.val = n) : p ∈ y := by
      by_contra hm
      have hh := code_bound n y (fun i hi => by
        have := hy i hi
        have hne : i.val ≠ n := by
          intro h
          have ht : i = p := Fin.ext (h.trans hn.symm)
          exact hm (ht ▸ hi)
        omega)
      rw [code_step x hp,hn] at hxy
      omega
    by_cases hm : ∃ p ∈ a, p.val = n
    · obtain ⟨p,hp,hn⟩ := hm
      have hq := common_last a b he hb p hp hn
      rw [code_step a hp,code_step b hq] at he
      have hh := ih _ _ (Nat.add_right_cancel he) (all_below ha p hn) (all_below hb p hn)
      rw [← insert_erase hp,← insert_erase hq,hh]
    · apply ih a b he
      · intro i hi
        have hh := ha i hi
        have hn : i.val ≠ n := fun he => hm ⟨i,hi,he⟩
        omega
      · intro i hi
        have hh := hb i hi
        have hn : i.val ≠ n := fun ht => hm ⟨i,common_last b a he.symm ha i hi ht,ht⟩
        omega

theorem price_count (s : Row) (L : List Row) (p : P) :
    (s :: L).countP (fun S => p ∈ S) = coin s p + L.countP (fun S => p ∈ S) := by
  by_cases hp : p ∈ s <;> simp [coin,hp,Nat.add_comm]

theorem coin_le (s : Row) (p : P) : coin s p ≤ price s p := by
  unfold price coin rate
  split_ifs <;> omega

theorem price_extra {s : Row} {p : P} (hs : s.card ≤ 5) (hp : p ∈ s) :
    price s p = coin s p + 1 := by simp [price,rate,coin,hs,hp]

open Classical in
theorem price_part (A B X Y Z : Row) (p : P) (a : ℕ) :
    let d := [A,B,X,Y,Z].countP (fun S => p ∈ S)
    let t : ℕ := if ∃ S ∈ [X,Y,Z], S.card ≤ 5 ∧ p ∈ S then 3 else 4
    4 ≤ max (t - d) a + coin A p + coin B p + price X p + price Y p + price Z p := by
  intro d t
  have he : d = coin A p + coin B p + coin X p + coin Y p + coin Z p := by
    dsimp only [d]
    simp only [price_count,List.countP_nil,Nat.add_zero,Nat.add_assoc]
  have hx := coin_le X p
  have hy := coin_le Y p
  have hz := coin_le Z p
  have ht : t ≤ max (t - d) a + d := by omega
  by_cases h : ∃ S ∈ [X,Y,Z], S.card ≤ 5 ∧ p ∈ S
  · have h3 : t = 3 := by simp only [t,ite_eq_left h]
    obtain ⟨s,hs,h5,hp⟩ := h
    have := price_extra h5 hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  · have h4 : t = 4 := by simp only [t,ite_eq_right h]
    omega

@[simp] theorem mem_useAt {s : Row} {p : P} {j : J} :
    j ∈ useAt s p ↔ p ∈ s ∧ j ∈ cols s := by
  by_cases h : p ∈ s <;> simp [useAt,h]

theorem needs_iff {p : P} {j : J} {A B X Y Z : Row} :
    j ∈ needs A B X Y Z p ↔ free p j ∧ ∀ s ∈ [A,B,X,Y,Z], p ∈ s → j ∉ cols s := by
  simp only [needs,mem_sdiff,mem_clear,offer,mem_union,mem_useAt]
  constructor
  · rintro ⟨hf,hn⟩
    refine ⟨hf,?_⟩
    intro s hs hp hj
    apply hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hp,hj⟩
    · exact Or.inr (Or.inl ⟨hp,hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp,hj⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp,hj⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp,hj⟩)))
  · rintro ⟨hf,hn⟩
    refine ⟨hf,?_⟩
    rintro (ha|hb|hx|hy|hz)
    · exact hn A (by simp) ha.1 ha.2
    · exact hn B (by simp) hb.1 hb.2
    · exact hn X (by simp) hx.1 hx.2
    · exact hn Y (by simp) hy.1 hy.2
    · exact hn Z (by simp) hz.1 hz.2

theorem supplement_part {p : P} {D : Col} (W : Col) (ok : Row → Prop) (C : Row → Col)
    (he : W = D) (hok : ∀ s, ok s → oval s ∧ p ∈ s) (hc : ∀ s, C s = cols s)
    (base : ℕ) [Decidable (∃ s, ok s ∧ W ⊆ C s)]
    [Decidable (∃ s t, ok s ∧ ok t ∧ W ⊆ C s ∪ C t)] :
    supplement p D (max base (if W = ∅ then 0 else
      if ∃ s, ok s ∧ W ⊆ C s then 1 else
      if ∃ s t, ok s ∧ ok t ∧ W ⊆ C s ∪ C t then 2 else 3)) := by
  split_ifs with hh h1 h2
  · exact Or.inl (he.symm.trans hh)
  · obtain ⟨s,hs,hn⟩ := h1
    rw [he,hc] at hn
    exact Or.inr (Or.inl ⟨by omega,s,(hok s hs).1,(hok s hs).2,hn⟩)
  · obtain ⟨s,t,hs,ht,hn⟩ := h2
    rw [he,hc,hc] at hn
    exact Or.inr (Or.inr (Or.inl ⟨by omega,s,t,(hok s hs).1,(hok s hs).2,
      (hok t ht).1,(hok t ht).2,hn⟩))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem list_three (L : List Row) (h : L.length = 3) : ∃ X Y Z, L = [X,Y,Z] := by
  cases L with
  | nil => simp at h
  | cons X xs =>
    cases xs with
    | nil => simp at h
    | cons Y ys =>
      cases ys with
      | nil => simp at h
      | cons Z zs =>
        have he : zs.length = 0 := by simp only [List.length_cons] at h; omega
        rw [List.length_eq_zero_iff.mp he]
        exact ⟨X,Y,Z,rfl⟩

theorem table_agrees : ∀ i : Fin 25, ∀ j : Fin 30,
    (if j.val < 25 then i.val%5 ≠ (j.val/5*(i.val/5)+j.val%5)%5
      else i.val/5 ≠ j.val-25) ↔ free i j := by decide +kernel

theorem base_oval : oval {0,1,5,6,13,23} := by unfold oval; decide +kernel

set_option maxHeartbeats 3200000 in
theorem universal :
    open Classical in
    let I := Fin 25
    let J := Fin 30
    let U := Finset I
    let z := fun (i : I) (j : J) =>
      if j.val < 25 then i.val%5 ≠ (j.val/5*(i.val/5)+j.val%5)%5 else i.val/5 ≠ j.val-25
    let closed := fun S : U => ∀ i, (∀ j, (∀ x ∈ S, z x j) → z i j) → i ∈ S
    let _n := fun S : U => ∑ i ∈ S, (2:ℕ)^i.val
    let A : U := {0,1,5,6,13,23}
    let C := fun S : U => Finset.univ.filter (fun j : J => ∀ i ∈ S, z i j)
    let oval := fun S : U => closed S ∧ S.card = 6 ∧ (C S).card = 9
    ∀ (B : U) (L : List U), Opening B →
      L.length = 3 →
      (∀ S ∈ L, closed S ∧ 2 ≤ S.card ∧ 2 ≤ (C S).card ∧ ¬ oval S) →
      36 ≤ (L.map (fun S => S.card * (if S.card ≤ 5 then 2 else 1))).sum →
      let cost := fun p : I =>
        let d := (A :: B :: L).countP (fun S => p ∈ S)
        let t : ℕ := if ∃ S ∈ L, S.card ≤ 5 ∧ p ∈ S then 3 else 4
        let W := Finset.univ.filter (fun j : J => z p j ∧ ∀ S ∈ A :: B :: L, p ∈ S → j ∉ C S)
        let ok := fun S : U => oval S ∧ p ∈ S
        let a : ℕ := if W = ∅ then 0 else if ∃ S, ok S ∧ W ⊆ C S then 1 else if ∃ S T, ok S ∧ ok T ∧ W ⊆ C S ∪ C T then 2 else 3
        max (t - d) a
      55 ≤ ∑ p, cost p := by
  intro I J U z closed _n A C oval B L hb hl hall hsum
  classical
  obtain ⟨X,Y,Z,rfl⟩ := list_three L hl
  intro cost
  have hag : ∀ i j, z i j ↔ free i j := table_agrees
  have he (s : Row) : C s = cols s := by
    ext j
    rw [mem_cols]
    simp only [C,mem_filter,mem_univ,true_and,hag]
    exact Iff.rfl
  have hblock (s : Row) (hs : s ∈ [X,Y,Z]) : Block s := by
    obtain ⟨hcl,h2,hw,hn⟩ := hall s hs
    rw [he] at hw
    refine ⟨?_,h2,hw,?_⟩
    · intro p hp
      apply hcl p
      intro j hj
      have hc : j ∈ cols s := mem_cols.mpr (fun x hx => (hag x j).mp (hj x hx))
      exact (hag p j).mpr (mem_common.mp hp j hc)
    · intro ho
      exact hn ⟨hcl,ho.1,by rw [he]; exact ho.2⟩
  have hs : 36 ≤ charge X + charge Y + charge Z := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hsum
    rw [Nat.add_assoc]
    exact hsum
  refine pay_total (A := A) base_oval hb (hblock X (by simp)) (hblock Y (by simp))
    (hblock Z (by simp)) hs cost ?_ ?_
  · intro p
    exact price_part A B X Y Z p _
  · intro p
    let W := (univ : Col).filter (fun j => z p j ∧ ∀ s ∈ [A,B,X,Y,Z], p ∈ s → j ∉ C s)
    let ok := fun s : Row => oval s ∧ p ∈ s
    have hw : W = needs A B X Y Z p := by
      ext j
      rw [needs_iff]
      simp only [W,mem_filter,mem_univ,true_and,hag,he]
      exact Iff.rfl
    have ho (s : Row) (hm : ok s) : LocalCost.oval s ∧ p ∈ s := by
      obtain ⟨⟨_,h6,h9⟩,hp⟩ := hm
      rw [he] at h9
      exact ⟨⟨h6,h9⟩,hp⟩
    exact supplement_part W ok C hw ho he _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem opening5640 : Opening {3,9,10,12} :=
  ⟨by decide,by decide +kernel,by decide +kernel⟩

set_option maxHeartbeats 3200000 in
theorem solution :
    open Classical in
    let I := Fin 25
    let J := Fin 30
    let U := Finset I
    let z := fun (i : I) (j : J) =>
      if j.val < 25 then i.val%5 ≠ (j.val/5*(i.val/5)+j.val%5)%5 else i.val/5 ≠ j.val-25
    let closed := fun S : U => ∀ i, (∀ j, (∀ x ∈ S, z x j) → z i j) → i ∈ S
    let n := fun S : U => ∑ i ∈ S, (2:ℕ)^i.val
    let A : U := {0,1,5,6,13,23}
    let C := fun S : U => Finset.univ.filter (fun j : J => ∀ i ∈ S, z i j)
    let oval := fun S : U => closed S ∧ S.card = 6 ∧ (C S).card = 9
    ∀ (B : U) (L : List U), n B = 5640 →
      L.length = 3 →
      (∀ S ∈ L, closed S ∧ 2 ≤ S.card ∧ 2 ≤ (C S).card ∧ ¬ oval S) →
      36 ≤ (L.map (fun S => S.card * (if S.card ≤ 5 then 2 else 1))).sum →
      let cost := fun p : I =>
        let d := (A :: B :: L).countP (fun S => p ∈ S)
        let t : ℕ := if ∃ S ∈ L, S.card ≤ 5 ∧ p ∈ S then 3 else 4
        let W := Finset.univ.filter (fun j : J => z p j ∧ ∀ S ∈ A :: B :: L, p ∈ S → j ∉ C S)
        let ok := fun S : U => oval S ∧ p ∈ S
        let a : ℕ := if W = ∅ then 0 else if ∃ S, ok S ∧ W ⊆ C S then 1 else if ∃ S T, ok S ∧ ok T ∧ W ⊆ C S ∪ C T then 2 else 3
        max (t - d) a
      55 ≤ ∑ p, cost p := by
  intro I J U z closed n A C oval B L hn
  have hs : code {3,9,10,12} = 5640 := by decide +kernel
  have he : B = ({3,9,10,12} : Row) := code_unique ((show code B = 5640 from hn).trans hs.symm)
  exact universal B L (by rw [he]; exact opening5640)

end LocalCost

set_option maxHeartbeats 3200000 in
theorem OG.S2386e63b76ef666ac052bae33a88bf8e : open Classical in
let I := Fin 25
let J := Fin 30
let U := Finset I
let z := fun (i : I) (j : J) =>
  if j.val < 25 then i.val%5 ≠ (j.val/5*(i.val/5)+j.val%5)%5 else i.val/5 ≠ j.val-25
let closed := fun S : U => ∀ i, (∀ j, (∀ x ∈ S, z x j) → z i j) → i ∈ S
let n := fun S : U => ∑ i ∈ S, (2:ℕ)^i.val
let A : U := {0,1,5,6,13,23}
let C := fun S : U => Finset.univ.filter (fun j : J => ∀ i ∈ S, z i j)
let oval := fun S : U => closed S ∧ S.card = 6 ∧ (C S).card = 9
∀ (B : U) (L : List U), n B = 5640 →
  L.length = 3 →
  (∀ S ∈ L, closed S ∧ 2 ≤ S.card ∧ 2 ≤ (C S).card ∧ ¬ oval S) →
  36 ≤ (L.map (fun S => S.card * (if S.card ≤ 5 then 2 else 1))).sum →
  let cost := fun p : I =>
    let d := (A :: B :: L).countP (fun S => p ∈ S)
    let t : ℕ := if ∃ S ∈ L, S.card ≤ 5 ∧ p ∈ S then 3 else 4
    let W := Finset.univ.filter (fun j : J => z p j ∧ ∀ S ∈ A :: B :: L, p ∈ S → j ∉ C S)
    let ok := fun S : U => oval S ∧ p ∈ S
    let a : ℕ := if W = ∅ then 0 else if ∃ S, ok S ∧ W ⊆ C S then 1 else if ∃ S T, ok S ∧ ok T ∧ W ⊆ C S ∪ C T then 2 else 3
    max (t - d) a
  55 ≤ ∑ p, cost p := by
  exact LocalCost.solution
