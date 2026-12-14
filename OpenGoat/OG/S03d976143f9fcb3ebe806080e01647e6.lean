import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

import Mathlib.Data.Fintype.Prod


import Mathlib.Data.Finset.Max



/-!
A concrete collection of seventy-five coverings. To avoid a quadratic
search for equal multisets, attach to each one the sum of the squares
of its five binary column masks. We only need injectivity of this
number on the displayed list, checked by distinctness of the numbers.
Validity is checked once per listed representative and then transferred
to every ordering of its five members.
-/

namespace Catalog
open Finset
set_option maxHeartbeats 3200000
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

def D : Col := univ.filter (free 23)
def B : Col := {2,4,7,8,12,19,23,24,28}
def K (T : Col) := (univ.filter fun p => ∀ j ∈ T, free p j).erase 10
def bit (T : Col) (j : J) : ℕ := if j ∈ T then 1 else 0
def target (j i : J) : ℕ := if i = j then 4 else if i ∈ D then 1 else 0
theorem K_insert (X : Col) (j : J) : K (insert j X) = K X ∩ K {j} := by
  ext p
  simp only [K,mem_erase,mem_filter,mem_inter,mem_univ,true_and]
  simp [and_left_comm,and_assoc,and_comm]

theorem low_bit (a b k : ℕ) (ha : a < 32) (hk : k < 5) :
    (a + 32*b).testBit k = a.testBit k := by
  have hm : (a + 32*b) % 2^5 = a := by
    change (a + 32*b) % 32 = a
    omega
  have h := Nat.testBit_mod_two_pow (a + 32*b) 5 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < 32) (hk : 5 ≤ k) :
    (a + 32*b).testBit k = b.testBit (k-5) := by
  have hm : (a + 32*b) >>> 5 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + 32*b) / 32 = b
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-5)) hm
  simpa [Nat.testBit_shiftRight, show 5+(k-5)=k by omega,
    show k-5+5=k by omega] using h


theorem and_digit (x y : ℕ) (c d : Prop) [Decidable c] [Decidable d] :
    ((if c then 1 else 0) + 32*x) &&& ((if d then 1 else 0) + 32*y) =
    (if c ∧ d then 1 else 0) + 32*(x &&& y) := by
  have hc : (if c then 1 else 0 : ℕ) < 32 := by split <;> decide
  have hd : (if d then 1 else 0 : ℕ) < 32 := by split <;> decide
  have he : (if c ∧ d then 1 else 0 : ℕ) < 32 := by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 5
  · rw [low_bit _ _ _ hc hk, low_bit _ _ _ hd hk, low_bit _ _ _ he hk]
    by_cases h : c <;> by_cases h' : d <;> simp [h,h']
  · have hl : 5 ≤ k := by omega
    rw [high_bit _ _ _ hc hl, high_bit _ _ _ hd hl, high_bit _ _ _ he hl,
      Nat.testBit_and]

def put {n : ℕ} (f : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | j :: js => f j + 32 * put f js

def code {n : ℕ} (X : Finset (Fin n)) :=
  put (fun i => if i ∈ X then 1 else 0) (List.finRange n)

theorem code_inter {n : ℕ} (X Y : Finset (Fin n)) :
    code X &&& code Y = code (X ∩ Y) := by
  unfold code
  induction List.finRange n with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [mem_inter] at ih ⊢
    rw [and_digit, ih]

theorem put_mod {n : ℕ} (f : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    put f l % 31 = (∑ j ∈ l.toFinset, f j) % 31 := by
  induction l with
  | nil => simp [put]
  | cons j js ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hl
    have hh := ih hs
    rw [put, List.toFinset_cons, sum_insert (by simpa using hj)]
    have he : (f j + 32 * put f js) % 31 =
        (f j + put f js) % 31 := by omega
    rw [he, Nat.add_mod, hh, ← Nat.add_mod]


theorem decode {n : ℕ} (X : Finset (Fin n)) (hn : n < 31)
    (hu : (List.finRange n).Nodup) (hs : (List.finRange n).toFinset = univ) :
    code X % 31 = X.card := by
  have he : univ.filter (fun i => i ∈ X) = X := by ext; simp
  rw [code,put_mod _ _ hu,hs,← sum_filter,he]
  have hb : X.card < 31 := lt_of_le_of_lt (by simpa using card_le_univ X) hn
  simpa using Nat.mod_eq_of_lt hb

theorem row_size (X : Row) : code X % 31 = X.card :=
  decode X (by decide) (by decide +kernel) (by decide +kernel)

theorem col_size (X : Col) : code X % 31 = X.card :=
  decode X (by decide) (by decide +kernel) (by decide +kernel)

theorem or_digit (x y : ℕ) (c d : Prop) [Decidable c] [Decidable d] :
    ((if c then 1 else 0) + 32*x) ||| ((if d then 1 else 0) + 32*y) =
    (if c ∨ d then 1 else 0) + 32*(x ||| y) := by
  have hc : (if c then 1 else 0 : ℕ) < 32 := by split <;> decide
  have hd : (if d then 1 else 0 : ℕ) < 32 := by split <;> decide
  have he : (if c ∨ d then 1 else 0 : ℕ) < 32 := by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 5
  · rw [low_bit _ _ _ hc hk, low_bit _ _ _ hd hk, low_bit _ _ _ he hk]
    by_cases h : c <;> by_cases h' : d <;> simp [h,h']
  · have hl : 5 ≤ k := by omega
    rw [high_bit _ _ _ hc hl, high_bit _ _ _ hd hl, high_bit _ _ _ he hl,
      Nat.testBit_or]

theorem code_union {n : ℕ} (X Y : Finset (Fin n)) :
    code X ||| code Y = code (X ∪ Y) := by
  unfold code
  induction List.finRange n with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [mem_union] at ih ⊢
    rw [or_digit, ih]


def masks : List ℕ :=
  [1372105050578952571318958869709882400,
   1372065753409174349283732001838367745,
   1370808243976271244192501026968862753,
   1330567942123371881273109831144703009,
   42878282830592267852591564771591201,
   42878321206734665138114482748294176,
   1372105010964909056225164848354329601,
   1372065753410344315615890655021137953,
   1370808244013747945753440885979218977,
   1330567943322626331188282422330426401,
   1330567943360101851040743972028843040,
   42878322405989079348747030225781761,
   1372105049341050310929377570614968353,
   1372065713796302016854285127693370401,
   1370808244014919055747739593870443553,
   1370808204400875614404892006223479840,
   1330567943361274177367159706833945601,
   42878322443465742863313486700642337,
   1372105050540303543431532974829470753,
   1372065752172443235853995119845868577,
   1372065753371697612018183963723990048,
   1370808242777015651696089707182064641,
   1330567903747230700319810555128872993,
   42878322444636926608524474787562529,
   1372105050577781423278284593610916897,
   1372106318229590578480223323607269376,
   1372106318229590578480187004257600545,
   1372106318229589359806164157152134177,
   1372106277337636951083528532010239009,
   40891954846070790277406164001]

def available (i : J) := masks.getD i.val 0
theorem available_ok : ∀ i : J, available i = code (K {i}) := by decide +kernel

def one (j : J) : ℕ := 1 <<< (5*j.val)
theorem one_ok : ∀ j : J, one j = code ({j} : Col) := by decide +kernel

theorem add_one (X : Col) (j : J) :
    code X ||| one j = code (insert j X) := by
  rw [one_ok,code_union]
  have h : X ∪ {j} = insert j X := by ext; simp
  rw [h]

/- Compute the masks of a column set and its compatible rows together.
   For a closed set, every extra column must remove some row. -/
def compress : List J → ℕ × ℕ
  | [] => (0,1372106318229590578480223323608351777)
  | j :: l =>
    let z := compress l
    (z.1 ||| one j,z.2 &&& available j)

set_option maxHeartbeats 150000 in
theorem compress_ok (l : List J) :
    compress l = (code l.toFinset,code (K l.toFinset)) := by
  induction l with
  | nil => decide +kernel
  | cons j l ih =>
    rw [compress,ih,List.toFinset_cons]
    simp only [add_one,available_ok,code_inter,← K_insert]


def m (L : List Col) (j : J) := L.countP fun T => j ∈ T
def f (L : List Col) := (L.map fun T => 100000/(K T).card).sum
def good (L : List Col) :=
  let e := ∑ j, (m L j-1)
  let v := ∑ j, (m L j-1)^2
  (L.length = 5 ∧ B ∈ L ∧ (∀ T ∈ L, T.Nonempty ∧ T ⊆ D)) ∧
  (∀ j ∈ D, ∃ T ∈ L, j ∈ T) ∧ (∀ j, m L j < 5) ∧
  100*f L + 29*((5369000*(24+e))^2 / (1250000*(120000+10000*e+20000*v+27*(24+e)^2))) ≤ 6988540

instance (L : List Col) : Decidable (good L) := by
  unfold good
  infer_instance

abbrev Bag := Multiset Col
def asBag (L : List Col) : Bag := ↑L

theorem transfer (L M : List Col) (h : asBag L = asBag M) (hg : good L) :
    good M := by
  have hp : L.Perm M := Multiset.coe_eq_coe.mp h
  have hm : m L = m M := by
    funext j
    unfold m
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
    exact (hp.filter _).length_eq
  have hf : f L = f M := (hp.map _).sum_eq
  unfold good at hg
  rw [hm,hf] at hg
  obtain ⟨⟨hl,hB,hT⟩,hcov,hn,hc⟩ := hg
  refine ⟨⟨hp.length_eq.symm.trans hl,hp.mem_iff.mp hB,?_⟩,?_,hn,hc⟩
  · exact fun T ht => hT T (hp.mem_iff.mpr ht)
  · intro j hj
    obtain ⟨T,ht,he⟩ := hcov j hj
    exact ⟨T,hp.mem_iff.mp ht,he⟩

def stamp (T : Col) := (∑ j ∈ T, (2 : ℕ)^j.val)^2
def label (M : Bag) := (M.map stamp).sum

theorem filtered_count (X : List Bag) (h : X.Nodup)
    (p : Bag → Prop) [DecidablePred p] :
    (X.toFinset.filter p).card = X.countP (fun a => p a) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    obtain ⟨ha,hX⟩ := List.nodup_cons.mp h
    have hn : a ∉ X.toFinset.filter p :=
      fun h => ha (List.mem_toFinset.mp (mem_filter.mp h).1)
    rw [List.toFinset_cons]
    by_cases hp : p a
    · have he : (insert a X.toFinset).filter p = insert a (X.toFinset.filter p) := by
        ext b
        by_cases hb : b = a <;> simp [hb,hp]
      rw [he,card_insert_of_notMem hn,ih hX]
      simp [hp]
    · have he : (insert a X.toFinset).filter p = X.toFinset.filter p := by
        ext b
        by_cases hb : b = a <;> simp [hb,hp]
      rw [he,ih hX]
      simp [hp]


abbrev Pair := ℕ × ℕ
abbrev Data := List (List J)
def realize (Y : Data) := B :: Y.map List.toFinset
def pair (T : Col) : Pair := (code T,code (K T))
def packed (Y : Data) : List Pair := (1393797945674574213621734609182988759467008,41538374868278657921732119160160289) :: Y.map compress

theorem packed_eq (Y : Data) : (realize Y).map pair = packed Y := by
  have he : pair B = (1393797945674574213621734609182988759467008,41538374868278657921732119160160289) := by decide +kernel
  have hh : pair ∘ List.toFinset = compress := by
    funext l
    exact (compress_ok l).symm
  rw [realize,List.map_cons,List.map_map,he,hh]
  rfl

def count (C : List Pair) (j : J) :=
  (C.map (fun p => (p.1 &&& one j) % 31)).sum
def expected (j i : J) :=
  if i = j then 4 else (1438757753445836954579026515488330948281377 &&& one i) % 31
def bill (C : List Pair) :=
  (C.map (fun p => 100000/(p.2%31))).sum

theorem expected_ok : ∀ i j : J, expected j i = target j i := by decide +kernel

theorem singleton_bit (T : Col) (j : J) :
    (code T &&& one j) % 31 = bit T j := by
  rw [one_ok,code_inter,col_size]
  by_cases hj : j ∈ T
  · have he : T ∩ {j} = {j} := Subset.antisymm (fun _ hx => (mem_inter.mp hx).2)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hj,mem_singleton_self _⟩))
    simp [he,bit,hj]
  · have he : T ∩ {j} = ∅ := by
      ext k
      by_cases hk : k = j <;> simp [hk,hj]
    simp [he,bit,hj]

theorem count_ok (L : List Col) (j : J) : count (L.map pair) j = m L j := by
  induction L with
  | nil => rfl
  | cons T L ih =>
    have he : m (T :: L) j = bit T j + m L j := by
      by_cases h : j ∈ T <;> simp [m,bit,h,Nat.add_comm]
    unfold count at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,he]
    rw [show (pair T).1 = code T from rfl,singleton_bit]

theorem bill_ok (L : List Col) : bill (L.map pair) = f L := by
  simp [bill,f,List.map_map,Function.comp_def,pair,row_size]

def validRow (C : List Pair) :=
  C.length = 5 ∧ (∀ p ∈ C, 0 < p.1%31) ∧ bill C ≤ 55943 ∧
  ((∀ i, count C i = expected 0 i) ∨ ∀ i, count C i = expected 8 i)

instance (C : List Pair) : Decidable (validRow C) := by
  unfold validRow
  infer_instance


theorem covered (L : List Col) (j : J) : 0 < m L j ↔ ∃ T ∈ L, j ∈ T := by
  induction L with
  | nil => simp [m]
  | cons X L ih =>
    have he : m (X :: L) j = bit X j + m L j := by
      by_cases h : j ∈ X <;> simp [m,bit,h,Nat.add_comm]
    rw [he]
    by_cases h : j ∈ X
    · exact ⟨fun _ => ⟨X,List.mem_cons_self ..,h⟩,fun _ => by simp [bit,h]⟩
    · simp [bit,h,ih]

theorem inflate : ∀ j ∈ D,
    (∑ i, (target j i - 1)) = 3 ∧ (∑ i, (target j i - 1)^2) = 9 := by decide +kernel

theorem good_of_row (L : List Col) (hb : B ∈ L) (h : validRow (L.map pair)) :
    good L := by
  obtain ⟨hl,hn,hp,he⟩ := h
  rw [List.length_map] at hl
  rw [bill_ok] at hp
  have hw : ∃ j ∈ D, ∀ i, m L i = target j i := by
    rcases he with h|h
    · refine ⟨0,by decide +kernel,fun i => ?_⟩
      rw [← count_ok,← expected_ok]
      exact h i
    · refine ⟨8,by decide +kernel,fun i => ?_⟩
      rw [← count_ok,← expected_ok]
      exact h i
  obtain ⟨j,hj,he⟩ := hw
  unfold good
  refine ⟨⟨hl,hb,?_⟩,?_,?_,?_⟩
  · intro T ht
    have hc := hn (pair T) (List.mem_map.mpr ⟨T,ht,rfl⟩)
    rw [show (pair T).1 = code T from rfl,col_size] at hc
    refine ⟨card_pos.mp hc,?_⟩
    intro i hi
    have hh := (covered L i).mpr ⟨T,ht,hi⟩
    by_contra hd
    have hh' : i ≠ j := fun h => hd (h.symm ▸ hj)
    simp [he,target,hd,hh'] at hh
  · intro i hi
    apply (covered _ _).mp
    rw [he,target]
    split <;> simp [hi]
  · intro i
    rw [he,target]
    split
    · decide
    · split <;> decide
  · have hh := inflate j hj
    rw [show m L = target j from funext he,hh.1,hh.2]
    change 100*f L + 1394204 ≤ 6988540
    omega

def part0 : List Data :=
  [[[1,6,8,13,15,18,20,26,27],[8,21],[5,11],[0,8,14,17,25]],
   [[5,8,17,21,25,27],[6,11],[0,8,14,18,20],[1,8,13,15,26]],
   [[6,8,11,18,21,26],[1,5],[0,8,14,17,25],[8,13,15,20,27]],
   [[5,8,11,18,21,26],[1,6],[0,8,14,17,25],[8,13,15,20,27]],
   [[0,6,8,14,15,26],[5,18],[8,11,17,20,25],[1,8,13,21,27]]]

theorem part0_good : part0.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part1 : List Data :=
  [[[0,6,8,14,17,25],[1,5],[8,11,18,21,26],[8,13,15,20,27]],
   [[0,5,8,14,17,25],[1,6],[8,11,18,21,26],[8,13,15,20,27]],
   [[8,18],[1,5,8,13,21,27],[8,11,17,20,25],[0,6,14,15,26]],
   [[8,18],[1,6,8,13,15,26],[8,11,17,20,25],[0,5,14,21,27]],
   [[5,8],[1,8,13,18,21,27],[8,11,17,20,25],[0,6,14,15,26]]]

theorem part1_good : part1.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part2 : List Data :=
  [[[8,18],[0,5,6,14,21,27],[8,11,17,20,25],[1,8,13,15,26]],
   [[6,8],[0,5,14,18,21,27],[8,11,17,20,25],[1,8,13,15,26]],
   [[0,13,15],[0,14,18,21,25],[0,6,11,20,26],[0,1,5,17,27]],
   [[0,8,14,17,25],[8,11,18,21,26],[8,13,15,20,27],[1,5,6]],
   [[0,8,14,17,25],[6,8,18,21,26],[8,13,15,20,27],[1,5,11]]]

theorem part2_good : part2.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part3 : List Data :=
  [[[0,8,14,18,20],[5,8,17,21,25],[1,8,13,15,26],[6,11,27]],
   [[8,18,27],[8,11,17,20,25],[1,8,13,15,26],[0,5,6,14,21]],
   [[8,18,27],[1,5,8,13,21],[8,11,17,20,25],[0,6,14,15,26]],
   [[8,13,26],[1,6,8,18,20],[0,8,14,17,25],[5,11,15,21,27]],
   [[8,17,25],[0,8,14,18,20],[1,6,8,13,26],[5,11,15,21,27]]]

theorem part3_good : part3.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part4 : List Data :=
  [[[8,18,20],[0,8,14,17,25],[1,6,8,13,26],[5,11,15,21,27]],
   [[8,15,20],[0,8,14,17,25],[5,8,11,21,26],[1,6,13,18,27]],
   [[8,14,18],[8,11,17,20,25],[1,8,13,15,26],[0,5,6,21,27]],
   [[6,8,18],[8,11,17,20,25],[1,8,13,15,26],[0,5,14,21,27]],
   [[5,8,18],[8,11,17,20,25],[1,8,13,21,27],[0,6,14,15,26]]]

theorem part4_good : part4.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part5 : List Data :=
  [[[8,13,15],[0,8,14,17,25],[6,8,18,21,26],[1,5,11,20,27]],
   [[0,6,14,15,26],[0,13,18,20,27],[0,5,11,21],[0,1,17,25]],
   [[0,6,14,15,26],[0,13,18,20,27],[0,1,5,21],[0,11,17,25]],
   [[0,14,18,21,25],[0,6,11,20,26],[0,1,5,17],[0,13,15,27]],
   [[0,14,18,21,25],[0,6,11,20,26],[0,1,13,15],[0,5,17,27]]]

theorem part5_good : part5.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part6 : List Data :=
  [[[0,5,11,18,21],[0,6,14,15,26],[0,1,17,25],[0,13,20,27]],
   [[8,11,18,21,26],[8,13,15,20,27],[1,8,14,25],[0,5,6,17]],
   [[8,11,17,20,25],[1,8,13,15,26],[8,14,18,27],[0,5,6,21]],
   [[8,11,17,20,25],[1,8,13,15,26],[6,8,18,27],[0,5,14,21]],
   [[8,11,17,20,25],[1,8,13,15,26],[5,8,18,27],[0,6,14,21]]]

theorem part6_good : part6.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part7 : List Data :=
  [[[8,11,17,20,25],[1,8,13,15,26],[6,8,18,21],[0,5,14,27]],
   [[8,11,17,20,25],[1,8,13,15,26],[6,8,14,18],[0,5,21,27]],
   [[8,11,17,20,25],[1,8,13,15,26],[0,8,14,18],[5,6,21,27]],
   [[1,8,14,20,25],[8,11,18,21,26],[8,13,15,27],[0,5,6,17]],
   [[1,8,14,20,25],[8,11,18,21,26],[5,8,13,17],[0,6,15,27]]]

theorem part7_good : part7.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part8 : List Data :=
  [[[0,8,14,17,25],[1,8,18,20,27],[6,8,13,26],[5,11,15,21]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,8,21,26],[5,6,11,18]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,6,8,26],[5,11,18,21]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,8,18,21],[5,6,11,26]],
   [[0,8,14,17,25],[8,13,15,20,27],[1,5,8,21],[6,11,18,26]]]

theorem part8_good : part8.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part9 : List Data :=
  [[[0,8,14,17,25],[8,13,15,20,27],[1,6,8,18],[5,11,21,26]],
   [[0,8,14,17,25],[8,11,18,21,26],[8,13,15,20],[1,5,6,27]],
   [[0,8,14,17,25],[1,8,13,15,26],[6,8,18,21],[5,11,20,27]],
   [[0,8,14,17,25],[1,8,13,15,26],[6,8,18,20],[5,11,21,27]],
   [[0,8,14,18,20],[1,8,13,15,26],[8,17,21,25],[5,6,11,27]]]

theorem part9_good : part9.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part10 : List Data :=
  [[[0,8,14,18,20],[1,8,13,15,26],[8,11,17,25],[5,6,21,27]],
   [[0,8,14,18,20],[1,8,13,15,26],[6,8,17,25],[5,11,21,27]],
   [[1,8,11,15,20],[0,8,14,17,25],[5,8,21,26],[6,13,18,27]],
   [[1,8,13,21,27],[0,6,14,15,26],[5,8,18,20],[8,11,17,25]],
   [[1,8,13,21,27],[0,6,14,15,26],[5,8,11,18],[8,17,20,25]]]

theorem part10_good : part10.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part11 : List Data :=
  [[[1,8,18,20,27],[0,6,14,15,26],[5,8,13,21],[8,11,17,25]],
   [[8,13,15,20,27],[0,5,11,18,21],[8,14,17,25],[1,6,8,26]],
   [[8,13,15,20,27],[0,5,11,18,21],[1,8,14,25],[6,8,17,26]],
   [[1,8,13,15,26],[0,5,14,21,27],[6,8,18,20],[8,11,17,25]],
   [[1,8,13,15,26],[0,5,14,21,27],[6,8,11,18],[8,17,20,25]]]

theorem part11_good : part11.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part12 : List Data :=
  [[[8,11,17,20,25],[0,5,14,21,27],[1,6,8,18],[8,13,15,26]],
   [[8,11,17,20,25],[0,5,14,21,27],[1,8,13,15],[6,8,18,26]],
   [[8,11,17,20,25],[0,6,14,15,26],[5,8,18,21],[1,8,13,27]],
   [[8,11,17,20,25],[0,6,14,15,26],[5,8,13,21],[1,8,18,27]],
   [[8,11,17,20,25],[0,6,14,15,26],[1,8,13,21],[5,8,18,27]]]

theorem part12_good : part12.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part13 : List Data :=
  [[[1,8,14,20,25],[5,11,15,21,27],[6,8,13,17],[0,8,18,26]],
   [[1,8,14,20,25],[0,6,15,21,27],[5,8,13,17],[8,11,18,26]],
   [[1,8,14,20,25],[0,5,11,18,21],[6,8,17,26],[8,13,15,27]],
   [[1,8,14,20,25],[0,5,11,18,21],[6,8,15,26],[8,13,17,27]],
   [[0,8,14,17,25],[5,11,15,21,27],[6,8,18,20],[1,8,13,26]]]

theorem part13_good : part13.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def part14 : List Data :=
  [[[0,8,14,17,25],[5,11,15,21,27],[1,8,18,20],[6,8,13,26]],
   [[0,8,14,17,25],[1,5,11,20,27],[6,8,18,21],[8,13,15,26]],
   [[0,8,14,17,25],[1,6,13,18,27],[8,11,15,20],[5,8,21,26]],
   [[0,8,14,18,20],[1,5,17,21,27],[8,11,15,25],[6,8,13,26]],
   [[0,8,14,18,20],[5,11,15,21,27],[6,8,17,25],[1,8,13,26]]]

theorem part14_good : part14.all (fun Y => decide (validRow (packed Y))) = true := by decide +kernel

def rows := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14

def families := rows.map realize

theorem all_good : rows.all (fun Y => decide (validRow (packed Y))) = true := by
  simp only [rows,List.all_append,Bool.and_true,
    part0_good,
    part1_good,
    part2_good,
    part3_good,
    part4_good,
    part5_good,
    part6_good,
    part7_good,
    part8_good,
    part9_good,
    part10_good,
    part11_good,
    part12_good,
    part13_good,
    part14_good]

def tags : List ℕ :=
  [128731343069747349,
   119923620786427797,
   110782610708435989,
   110782606262326421,
   110813474542229525,
   110782606130091157,
   110782603973154005,
   110813448999425685,
   110814546778363605,
   110884912826570261,
   110814555633559125,
   110886014912009685,
   110498805730697948,
   110782601816220949,
   110782326165681173,
   110318776832448405,
   110317619059041877,
   110318659640120981,
   110746032206190741,
   110744979970955413,
   110746040892627093,
   110526354435298453,
   110810097462715989,
   110814538216740309,
   110813440291526165,
   110771739142599701,
   110532005959885404,
   110532135219290844,
   110474607348081372,
   110498805193466460,
   110462183767073372,
   110773801453430357,
   110321956981220949,
   110317636001961429,
   110317627530499605,
   110252620259235285,
   110810080050091477,
   110810097190643605,
   110562643685484117,
   110560395039757845,
   110525649214445461,
   110746034656946069,
   110465675390032021,
   110465911337691029,
   110499993009313813,
   110746285888182421,
   110490089310430485,
   110460568489531285,
   110741497401415573,
   110318783132411797,
   110740033391241109,
   110740440623716245,
   110526074862892949,
   110743342197397013,
   110813299094607381,
   110530036989285909,
   110465675327350485,
   110474467008030165,
   110744440189720021,
   110814397019952597,
   110814537949189845,
   110844233352189397,
   110251555615823381,
   110318660169618965,
   110318668112090645,
   110841172224874389,
   110840898552747541,
   110263309240083925,
   110276504977647061,
   110746032469415829,
   110746040629401493,
   110460568762004501,
   110526075396510869,
   110764762824512533,
   110744975691716501]


def familiesM := families.map asBag
def sample := familiesM.toFinset
theorem tags_eq : familiesM.map label = tags := by decide +kernel

theorem distinct : familiesM.Nodup := by
  apply List.Nodup.of_map label
  rw [tags_eq]
  decide +kernel

theorem number : sample.card = 75 := by
  rw [sample,List.toFinset_card_of_nodup distinct]
  decide +kernel

def freq (j : J) := (sample.filter fun M => M.countP (fun T => j ∈ T) = 4).card
def widths (d : List ℕ) :=
  (sample.filter fun M => M.map Finset.card = (d : Multiset ℕ)).card

theorem freq0 : freq 0 = 6 := by
  rw [freq,sample,filtered_count _ distinct]
  decide +kernel

theorem freq8 : freq 8 = 69 := by
  rw [freq,sample,filtered_count _ distinct]
  decide +kernel

theorem widths1 : widths [2,2,5,9,9] = 1 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem widths2 : widths [2,5,5,6,9] = 11 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem widths3 : widths [3,5,5,5,9] = 14 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem widths4 : widths [4,4,5,5,9] = 49 := by
  rw [widths,sample,filtered_count _ distinct]
  decide +kernel

theorem valid (L : List Col) (h : asBag L ∈ sample) : good L := by
  obtain ⟨M,hm,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  apply transfer M L he
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hm
  have hh : validRow (packed Y) := of_decide_eq_true (List.all_eq_true.mp all_good Y hy)
  rw [← packed_eq] at hh
  exact good_of_row (realize Y) (List.mem_cons_self ..) hh

theorem solution :
    let z (i : Fin 25) (j : Fin 30) := (([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : List ℕ).getD i.val 0).testBit j.val = false
    let C := Finset (Fin 30)
    let D := Finset.univ.filter (z 23)
    let B : C := {2,4,7,8,12,19,23,24,28}
    let K (T : C) := (Finset.univ.filter fun i => ∀ j ∈ T, z i j).erase 10
    let m (L : List C) (j : Fin 30) := L.countP fun T => j ∈ T
    let f (L : List C) := (L.map fun T => 100000/(K T).card).sum
    let good (L : List C) :=
      let e := ∑ j, (m L j-1)
      let v := ∑ j, (m L j-1)^2
      (L.length = 5 ∧ B ∈ L ∧ (∀ T ∈ L, T.Nonempty ∧ T ⊆ D)) ∧
      (∀ j ∈ D, ∃ T ∈ L, j ∈ T) ∧ (∀ j, m L j < 5) ∧
      100*f L + 29*((5369000*(24+e))^2 / (1250000*(120000+10000*e+20000*v+27*(24+e)^2))) ≤ 6988540
    ∃ R : Finset (Multiset C),
      let a (j : Fin 30) := (R.filter fun M => M.countP (fun T => j ∈ T) = 4).card
      let w (d : List ℕ) := (R.filter fun M => M.map Finset.card = (d : Multiset ℕ)).card
      R.card = 75 ∧ a 0 = 6 ∧ a 8 = 69 ∧
      w [2,2,5,9,9] = 1 ∧ w [2,5,5,6,9] = 11 ∧ w [3,5,5,5,9] = 14 ∧
      w [4,4,5,5,9] = 49 ∧ ∀ L : List C, (L : Multiset C) ∈ R → good L := by
  intro z₀ C₀ D₀ B₀ K₀ m₀ f₀ good₀
  exact ⟨sample,number,freq0,freq8,widths1,widths2,widths3,widths4,valid⟩

end Catalog

set_option maxHeartbeats 3200000 in
theorem OG.S03d976143f9fcb3ebe806080e01647e6 : let z (i : Fin 25) (j : Fin 30) := (([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : List ℕ).getD i.val 0).testBit j.val = false
let C := Finset (Fin 30)
let D := Finset.univ.filter (z 23)
let B : C := {2,4,7,8,12,19,23,24,28}
let K (T : C) := (Finset.univ.filter fun i => ∀ j ∈ T, z i j).erase 10
let m (L : List C) (j : Fin 30) := L.countP fun T => j ∈ T
let f (L : List C) := (L.map fun T => 100000/(K T).card).sum
let good (L : List C) :=
  let e := ∑ j, (m L j-1)
  let v := ∑ j, (m L j-1)^2
  (L.length = 5 ∧ B ∈ L ∧ (∀ T ∈ L, T.Nonempty ∧ T ⊆ D)) ∧
  (∀ j ∈ D, ∃ T ∈ L, j ∈ T) ∧ (∀ j, m L j < 5) ∧
  100*f L + 29*((5369000*(24+e))^2 / (1250000*(120000+10000*e+20000*v+27*(24+e)^2))) ≤ 6988540
∃ R : Finset (Multiset C),
  let a (j : Fin 30) := (R.filter fun M => M.countP (fun T => j ∈ T) = 4).card
  let w (d : List ℕ) := (R.filter fun M => M.map Finset.card = (d : Multiset ℕ)).card
  R.card = 75 ∧ a 0 = 6 ∧ a 8 = 69 ∧
  w [2,2,5,9,9] = 1 ∧ w [2,5,5,6,9] = 11 ∧ w [3,5,5,5,9] = 14 ∧
  w [4,4,5,5,9] = 49 ∧ ∀ L : List C, (L : Multiset C) ∈ R → good L := by
  exact Catalog.solution
