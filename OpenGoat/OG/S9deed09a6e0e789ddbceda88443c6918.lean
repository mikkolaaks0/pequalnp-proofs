import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

import Mathlib.Data.Fintype.Prod

/-!
Large gains are constrained by the height and width. A frame
normalization cuts the search for tall rectangles to fifteen
columns. For the shorter cases, any three extra points leave
at least one missing cell at each of the nine exceptional rows.
-/

namespace Shapes

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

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

end Rename

def lines (p : P) := (univ : Finset J).filter (fun j => ¬free p j)
def touched (s : Row) := s.biUnion lines

@[simp] theorem mem_lines {p : P} {j : J} : j ∈ lines p ↔ ¬free p j := by
  simp [lines]

theorem six : ∀ p : P, (lines p).card = 6 := by decide +kernel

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

def row (x : ℕ) : Row := univ.filter (fun i => x.testBit i.val = true)
def hit (p : P) := table.getD p.val 0

@[simp] theorem mem_row {x : ℕ} {p : P} : p ∈ row x ↔ x.testBit p.val = true := by
  simp [row]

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

def common (D : Col) : Row := univ.filter (fun p => ∀ j ∈ D, free p j)

@[simp] theorem mem_common {p : P} {D : Col} :
    p ∈ common D ↔ ∀ j ∈ D, free p j := by simp [common]

theorem common_anti {D E : Col} (h : D ⊆ E) : common E ⊆ common D :=
  fun _ hp => mem_common.mpr (fun j hj => mem_common.mp hp j (h hj))

theorem common_contains (s : Row) : s ⊆ common (cols s) :=
  fun p hp => mem_common.mpr (fun _j hj => mem_cols.mp hj p hp)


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

theorem no96 : areaSweep 8 triCols 6 33554431 = true := by decide +kernel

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




theorem width5 : areaSweep 10 triCols 5 33554431 = true := by decide +kernel
theorem width4 : areaSweep 11 triCols 4 33554431 = true := by decide +kernel
theorem width3 : areaSweep 15 triCols 3 33554431 = true := by decide +kernel
theorem width2 : areaSweep 22 triCols 2 33554431 = true := by decide +kernel

theorem tall_limit {S : Row} (h : 9 ≤ S.card) : (cols S).card ≤ 5 := by
  have ha := mid_limit (s:=S) (by omega) 6 8 no96
  omega

theorem tall {S : Row} (h : 9 ≤ S.card) (hg : 46 ≤ S.card * (cols S).card) :
    S.card = 10 ∧ (cols S).card = 5 ∧ common (cols S) = S := by
  have hm := tall_limit h
  have h6 : 6 ≤ S.card := by omega
  have h2 := mid_limit h6 2 22 width2
  have h3 := mid_limit h6 3 15 width3
  have h4 := mid_limit h6 4 11 width4
  have h5 := mid_limit h6 5 10 width5
  have hc : S.card ≤ 25 := (card_le_univ S).trans (by decide)
  have he : (cols S).card = 5 := by
    have hh : (cols S).card = 0 ∨ (cols S).card = 1 ∨ (cols S).card = 2 ∨
        (cols S).card = 3 ∨ (cols S).card = 4 ∨ (cols S).card = 5 := by omega
    rcases hh with hh|hh|hh|hh|hh|hh <;> rw [hh] at hg <;> omega
  rw [he] at hg
  have ha : S.card = 10 := by omega

  refine ⟨ha, he, (eq_of_subset_of_card_le (common_contains S) ?_).symm⟩
  have hh : cols S ⊆ cols (common (cols S)) :=
    fun j hj => mem_cols.mpr (fun _ hp => mem_common.mp hp j hj)
  have hk := card_le_card (common_contains S)
  have hl := card_le_card hh
  rw [ha]
  exact mid_limit (by omega) 5 10 width5 (by omega)

theorem short {S : Row} (hg : 44 ≤ S.card * (cols S).card)
    (hw : 15 ≤ (cols S).card ∨ (cols S).card = 11) :
    S.card = 3 ∧ (cols S).card = 15 ∨ S.card = 4 ∧ (cols S).card = 11 := by
  have h8 : S.card ≤ 8 := by
    by_contra! h
    have := tall_limit (S:=S) (by omega)
    omega
  have he := excess_mono ∅ S (empty_subset S)
  have ht : touched S = univ \ cols S := by ext j; simp [touched]
  rw [ht,card_sdiff_of_subset (subset_univ _),card_univ,card_empty] at he
  have h30 : Fintype.card J = 30 := by decide
  have hn := card_le_univ (cols S)
  have ho : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨
      S.card = 5 ∨ S.card = 6 ∨ S.card = 7 ∨ S.card = 8 := by omega
  rcases ho with hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh] at he hg <;> omega


def required : List ℕ := [744974922,743892521,1035857787,354982048,1022868975,710265962,708030025,997718971,313274656,1005514479,934803198,931098109,922673115,543229472,937163631,796835710,788396797,803993083,0,801071023,519827390,535289725,534724347,137511008,528349135]
def req (p : P) := required.getD p.val 0
def E : Finset (P × J) := univ.filter (fun x => (req x.1).testBit x.2.val = true)
def U : Row := {2,4,7,9,10,11,12,14,15,16,17,19,20,21,22,24}
def rect (S : Row) := S.product (cols S)
def gain (S : Row) := (E ∩ rect S).card

def masks : List ℕ := pointList.map hit
def possible (p : P) :=
  masks.all (fun a => masks.all (fun b => masks.all (fun c =>
    ((req p ||| hit p ||| a ||| b ||| c) &&& 1073741823) != 1073741823)))

theorem all_possible : ∀ p : P, p ∉ U → possible p = true := by decide +kernel

theorem member (p : P) : hit p ∈ masks := List.mem_map.mpr ⟨p,pointList_full p,rfl⟩

theorem possible_ne {p : P} (hp : p ∉ U) (q r s : P) :
    (req p ||| hit p ||| hit q ||| hit r ||| hit s) &&& 1073741823 ≠ 1073741823 := by
  have hh := all_possible p hp
  unfold possible at hh
  have ha := List.all_eq_true.mp hh _ (member q)
  have hb := List.all_eq_true.mp ha _ (member r)
  have hc := List.all_eq_true.mp hb _ (member s)
  simpa using hc

theorem full_bits : ∀ j : J, (1073741823 : ℕ).testBit j.val = true := by decide +kernel

theorem witness {p : P} (hp : p ∉ U) (q r s : P) :
    ∃ j : J, (p,j) ∉ E ∧ free p j ∧ free q j ∧ free r j ∧ free s j := by
  let m := req p ||| hit p ||| hit q ||| hit r ||| hit s
  have hex : ∃ j : J, m.testBit j.val = false := by
    by_contra! h
    apply possible_ne hp q r s
    apply Nat.eq_of_testBit_eq
    intro i
    change (m &&& 1073741823).testBit i = _
    rw [Nat.testBit_and]
    by_cases hi : i < 30
    · have h' : m.testBit i ≠ false := h ⟨i,hi⟩
      cases he : m.testBit i <;> simp_all
    · have hlt : 1073741823 < 2 ^ i :=
        lt_of_lt_of_le (by decide : 1073741823 < (2:ℕ)^30)
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
  obtain ⟨j,hj⟩ := hex
  simp only [m,Nat.testBit_or,Bool.or_eq_false_iff] at hj
  refine ⟨j,?_,hj.1.1.1.2,hj.1.1.2,hj.1.2,hj.2⟩
  simp [E,hj.1.1.1.1]


theorem area (S : Row) : (rect S \ E).card + gain S = S.card * (cols S).card := by
  unfold gain
  rw [inter_comm, card_sdiff_add_card_inter]
  change (S ×ˢ cols S).card = _
  rw [card_product]

theorem blocked : ∀ j : J, ∃ p : P, ¬free p j := by decide +kernel

theorem omitted {S : Row} {p : P} (hp : p ∈ S) {j : J}
    (hj : (p,j) ∉ E) (hf : ∀ i ∈ S, free i j) :
    (p,j) ∈ rect S \ E :=
  mem_sdiff.mpr ⟨mem_product.mpr ⟨hp,mem_cols.mpr hf⟩,hj⟩

theorem triple {S : Row} (hc : S.card = 3) (hw : (cols S).card = 15)
    (hg : 44 ≤ gain S) : S ⊆ U := by
  intro p hp
  by_contra he
  have hh : (S.erase p).card = 2 := by rw [card_erase_of_mem hp, hc]
  obtain ⟨q,r,_,hqr⟩ := card_eq_two.mp hh
  have hs : S = {p,q,r} := by rw [← hqr,insert_erase hp]
  obtain ⟨j,hj,hp1,hq1,hr1,_⟩ := witness he q r p
  obtain ⟨s,hjs⟩ := blocked j
  obtain ⟨k,hk,hp2,hq2,hr2,hsk⟩ := witness he q r s
  have hne : (p,j) ≠ (p,k) := by
    intro ht
    have hjk : j = k := congrArg Prod.snd ht
    exact hjs (hjk.symm ▸ hsk)

  have h1 : (p,j) ∈ rect S \ E := omitted hp hj (by simp [hs,hp1,hq1,hr1])
  have h2 : (p,k) ∈ rect S \ E := omitted hp hk (by simp [hs,hp2,hq2,hr2])
  have h3 := Finset.one_lt_card.mpr ⟨_,h1,_,h2,hne⟩
  have hh' := area S
  rw [hc,hw] at hh'
  omega

theorem quadruple {S : Row} (hc : S.card = 4) (hw : (cols S).card = 11)
    (hg : 44 ≤ gain S) : S ⊆ U := by
  intro p hp
  by_contra he
  have hh : (S.erase p).card = 3 := by rw [card_erase_of_mem hp, hc]
  obtain ⟨q,r,s,_,_,_,hqr⟩ := card_eq_three.mp hh
  have hs : S = {p,q,r,s} := by rw [← hqr,insert_erase hp]
  obtain ⟨j,hj,hp1,hq1,hr1,hs1⟩ := witness he q r s
  have h1 : (p,j) ∈ rect S \ E := omitted hp hj (by simp [hs,hp1,hq1,hr1,hs1])
  have h2 := card_pos.mpr (show (rect S \ E).Nonempty from ⟨_,h1⟩)
  have hh' := area S
  rw [hc,hw] at hh'
  omega


theorem classify (S : Row)
    (h : (9 ≤ S.card ∧ 46 ≤ gain S) ∨
      (44 ≤ gain S ∧ (15 ≤ (cols S).card ∨ (cols S).card = 11))) :
    (S.card = 3 ∧ (cols S).card = 15 ∧ S ⊆ U) ∨
    (S.card = 4 ∧ (cols S).card = 11 ∧ S ⊆ U) ∨
    (S.card = 10 ∧ (cols S).card = 5 ∧ common (cols S) = S ∧ 46 ≤ gain S) := by
  have ha := area S
  rcases h with ⟨hc,hg⟩|⟨hg,hw⟩
  · obtain ⟨hc',hw,he⟩ := tall hc (by omega)
    exact .inr (.inr ⟨hc',hw,he,hg⟩)
  · rcases short (S:=S) (by omega) hw with ⟨hc,hw'⟩|⟨hc,hw'⟩
    · exact .inl ⟨hc,hw',triple hc hw' hg⟩
    · exact .inr (.inl ⟨hc,hw',quadruple hc hw' hg⟩)

theorem solution :
    let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
    let Z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
    let required : List ℕ := [744974922, 743892521, 1035857787, 354982048, 1022868975, 710265962, 708030025, 997718971, 313274656, 1005514479, 934803198, 931098109, 922673115, 543229472, 937163631, 796835710, 788396797, 803993083, 0, 801071023, 519827390, 535289725, 534724347, 137511008, 528349135]
    let E := (Finset.univ : Finset (Fin 25 × Fin 30)).filter (fun x => (required.getD x.1.val 0).testBit x.2.val = true)
    let cols := fun A : Finset (Fin 25) => (Finset.univ : Finset (Fin 30)).filter (fun j => ∀ i ∈ A, Z i j)
    let rect := fun A => Finset.product A (cols A)
    let rows := fun B : Finset (Fin 30) => (Finset.univ : Finset (Fin 25)).filter (fun i => ∀ j ∈ B, Z i j)
    ∀ A : Finset (Fin 25), let gain := (E ∩ rect A).card
      ((9 ≤ A.card ∧ 46 ≤ gain) ∨ (44 ≤ gain ∧ (15 ≤ (cols A).card ∨ (cols A).card = 11))) →
      (A.card = 3 ∧ (cols A).card = 15 ∧ A ⊆ {2,4,7,9,10,11,12,14,15,16,17,19,20,21,22,24}) ∨
      (A.card = 4 ∧ (cols A).card = 11 ∧ A ⊆ {2,4,7,9,10,11,12,14,15,16,17,19,20,21,22,24}) ∨
      (A.card = 10 ∧ (cols A).card = 5 ∧ rows (cols A) = A ∧ 46 ≤ (E ∩ rect A).card) := by
  intro M Z required E cols rect rows A gain h
  exact classify A h

end Shapes

set_option maxHeartbeats 3200000 in
theorem OG.S9deed09a6e0e789ddbceda88443c6918 : let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
let Z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let required : List ℕ := [744974922, 743892521, 1035857787, 354982048, 1022868975, 710265962, 708030025, 997718971, 313274656, 1005514479, 934803198, 931098109, 922673115, 543229472, 937163631, 796835710, 788396797, 803993083, 0, 801071023, 519827390, 535289725, 534724347, 137511008, 528349135]
let E := (Finset.univ : Finset (Fin 25 × Fin 30)).filter (fun x => (required.getD x.1.val 0).testBit x.2.val = true)
let cols := fun A : Finset (Fin 25) => (Finset.univ : Finset (Fin 30)).filter (fun j => ∀ i ∈ A, Z i j)
let rect := fun A => Finset.product A (cols A)
let rows := fun B : Finset (Fin 30) => (Finset.univ : Finset (Fin 25)).filter (fun i => ∀ j ∈ B, Z i j)
∀ A : Finset (Fin 25), let gain := (E ∩ rect A).card
  ((9 ≤ A.card ∧ 46 ≤ gain) ∨ (44 ≤ gain ∧ (15 ≤ (cols A).card ∨ (cols A).card = 11))) →
  (A.card = 3 ∧ (cols A).card = 15 ∧ A ⊆ {2,4,7,9,10,11,12,14,15,16,17,19,20,21,22,24}) ∨
  (A.card = 4 ∧ (cols A).card = 11 ∧ A ⊆ {2,4,7,9,10,11,12,14,15,16,17,19,20,21,22,24}) ∨
  (A.card = 10 ∧ (cols A).card = 5 ∧ rows (cols A) = A ∧ 46 ≤ (E ∩ rect A).card) := by
  exact Shapes.solution
