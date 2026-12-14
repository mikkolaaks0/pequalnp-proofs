import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

import Mathlib.Data.Fintype.Prod


import Mathlib.Data.Finset.Max


/- The input has four-bit weights. Rescale them by 53 so that an
   integer score is at most 154 exactly when its rescaled value fits
   in 13 bits. The two forbidden rows carry zero weight. For each
   state of the search a base-131072 number stores the totals by
   column. Its remainder modulo 131071 gives the overall score. -/
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Channel
open Finset
set_option exponentiation.threshold 1024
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


abbrev L := Fin 31
def extended (p : P) (j : L) : Prop := (table.getD p.val 0).testBit j.val = false
instance (p : P) (j : L) : Decidable (extended p j) := by
  unfold extended
  infer_instance

def amount : List (List ℕ) :=
  [[0,371,0,0,0,0,159,0,0,0,0,212,0,424,212,0,0,318,318,0,0,424,0,0,0,0,424,212,0,0,0],
   [0,0,0,0,0,424,0,0,0,106,53,0,0,106,424,212,0,318,371,0,106,0,0,0,0,0,424,53,0,212,0],
   [0,106,0,371,212,0,0,0,0,477,318,0,0,0,106,0,371,0,0,265,0,0,0,106,159,0,0,0,477,371,0],
   [0,159,106,0,53,159,0,424,0,106,0,212,265,0,159,265,0,106,0,265,318,53,0,0,583,0,371,0,106,0,0],
   [0,0,424,265,0,0,0,371,0,0,583,0,318,0,0,0,265,0,0,0,106,0,53,583,0,0,0,0,424,318,0],
   [0,318,0,0,0,106,318,0,0,0,0,159,0,0,424,530,0,0,371,0,159,0,0,0,0,265,0,318,0,0,0],
   [0,0,0,0,0,0,371,0,0,318,0,0,0,159,0,212,53,318,0,0,212,371,0,0,0,212,0,106,0,265,0],
   [0,0,0,318,318,0,0,371,0,318,0,0,583,53,0,0,159,0,0,0,0,0,0,0,212,0,0,0,424,371,0],
   [0,0,212,0,424,0,212,0,0,53,265,0,530,0,0,0,212,0,0,265,106,0,265,212,0,0,0,0,371,265,0],
   [0,0,106,0,0,0,159,265,0,212,53,106,0,265,318,159,0,0,53,212,0,265,106,159,265,318,0,212,371,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,477,318,318,53,53,318,0,0,212,0,0,159,0,0,318,0,0,159,0,0,0,0,530,0,0,0,318,106,0],
   [0,0,0,106,212,0,0,371,0,212,53,0,212,0,0,0,0,0,0,212,0,0,159,424,0,0,0,0,424,265,0],
   [0,53,0,0,0,477,0,0,0,53,106,159,0,318,0,318,0,0,318,0,0,424,0,0,0,636,106,0,0,159,0],
   [0,53,424,265,0,159,0,0,0,106,0,0,106,0,0,0,318,0,0,106,0,0,424,318,424,0,53,0,212,212,0],
   [0,424,424,795,371,0,106,0,0,0,424,0,371,0,0,0,0,53,0,53,159,0,159,0,53,159,0,0,0,53,0],
   [0,0,318,265,318,53,159,318,0,53,0,159,106,159,106,0,53,0,371,265,318,0,53,159,0,159,106,0,0,53,0],
   [0,0,0,318,265,0,0,265,0,0,106,0,371,0,0,53,265,0,0,159,0,159,159,424,318,159,0,0,0,53,0],
   [0,0,371,0,477,0,0,159,0,583,371,0,0,0,0,0,159,0,0,0,0,0,106,530,424,0,0,0,0,318,0],
   [0,0,318,159,0,0,0,159,0,106,318,53,265,0,0,0,159,0,0,371,0,0,0,424,265,0,0,53,0,159,0],
   [0,159,318,371,636,106,0,53,0,0,53,159,0,0,318,0,106,265,0,106,0,0,53,159,0,0,53,159,159,0,0],
   [0,0,212,212,371,53,0,0,0,159,159,53,530,0,0,0,106,106,0,0,0,106,0,371,424,0,0,0,212,0,0],
   [0,212,0,0,0,212,159,371,0,159,106,159,0,318,0,0,0,318,212,53,424,0,0,265,265,212,53,0,53,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,159,159,0,0,0,424,0,530,318,0,265,0,0,0,318,0,0,265,0,0,212,0,53,0,0,0,265,0,0]]

def perm : List P := [3,4,9,15,16,22,18,8,2,11,20,14,7,13,0,17,21,5,24,1,19,12,6]
def modulus : ℕ := 131071
def topMask : ℕ := 122880
def base : ℕ := 131072


def repeatMask : ℕ := 1552518092662182721947793502516357996422126032118227843314987992653396267087903883915705626082434299594108995559518746101625158394627394963752187559400456400005056983679316831320150549810371495443241789839027540716509867635086721025
def sentry : ℕ := 3334007215663668090708834534386732147314200162946891064139014984224524622582117902216764158477924332330247805499662122443185027776247103342867980544289321243347350589754478787391880727295831737459296760346322406071331603660483296828038578175
def panel : ℕ := 846732015724120890640598333321598797939143994839360753047609988143487289700902079696480617332638530686085520184150846753294091834466070742972398892629964846445637880828906241654475161480933454975111337465493909489809293685415058162439980065
def signal (d : ℕ) := ((d * repeatMask) &&& panel) + sentry

abbrev WordP := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Only maximal row sets need to be tested.  Every excluded row must
    still meet the remaining columns somewhere forbidden, or it should
    have been included.  The high bits of the packed flags keep
    track of those already excluded. -/
def test : List WordP → ℕ → ℕ → ℕ → ℕ → Bool
  | [], v, _, _, _ => decide (v % modulus &&& topMask = 0)
  | w :: ws, v, y, d, e =>
    if v % modulus &&& topMask = 0 then true
    else
      (if d &&& w.2.2.2.1 = 0 then true
        else test ws (v - (w.1 &&& y)) y d (e + w.2.2.2.2)) &&
      (if signal (d &&& w.2.2.1) &&& e = e then
          test ws (v &&& w.2.1) (y &&& w.2.1) (d &&& w.2.2.1) e
        else true)

def troute (back : List WordP) : List WordP → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, v, y, d, e => test back v y d e
  | w :: ws, m, v, y, d, e =>
    if m%2 = 0 then troute back ws (m/2) (v - (w.1 &&& y)) y d (e + w.2.2.2.2)
    else troute back ws (m/2) (v &&& w.2.1) (y &&& w.2.1) (d &&& w.2.2.1) e

namespace Tiny

theorem low_bit (a b k : ℕ) (ha : a < 2) (hk : k < 1) :
    (a + 2*b).testBit k = a.testBit k := by
  have hm : (a + 2*b) % 2^1 = a := by
    change (a + 2*b) % 2 = a
    omega
  have h := Nat.testBit_mod_two_pow (a + 2*b) 1 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < 2) (hk : 1 ≤ k) :
    (a + 2*b).testBit k = b.testBit (k-1) := by
  have hm : (a + 2*b) >>> 1 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + 2*b) / 2 = b
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-1)) hm
  simpa [Nat.testBit_shiftRight, show 1+(k-1)=k by omega,
    show k-1+1=k by omega] using h


theorem and_digit (x y : ℕ) (c d : Prop) [Decidable c] [Decidable d] :
    ((if c then 1 else 0) + 2*x) &&& ((if d then 1 else 0) + 2*y) =
    (if c ∧ d then 1 else 0) + 2*(x &&& y) := by
  have hc : (if c then 1 else 0 : ℕ) < 2 := by split <;> decide
  have hd : (if d then 1 else 0 : ℕ) < 2 := by split <;> decide
  have he : (if c ∧ d then 1 else 0 : ℕ) < 2 := by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 1
  · rw [low_bit _ _ _ hc hk, low_bit _ _ _ hd hk, low_bit _ _ _ he hk]
    by_cases h : c <;> by_cases h' : d <;> simp [h,h']
  · have hl : 1 ≤ k := by omega
    rw [high_bit _ _ _ hc hl, high_bit _ _ _ hd hl, high_bit _ _ _ he hl,
      Nat.testBit_and]

def put {n : ℕ} (f : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | j :: js => f j + 2 * put f js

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

theorem nz_aux (X : Finset L) (j : L) (hx : j ∈ X) (l : List L) (hj : j ∈ l) :
    put (fun i => if i ∈ X then 1 else 0) l ≠ 0 := by
  induction l with
  | nil => exact (List.not_mem_nil hj).elim
  | cons i l ih =>
    rw [put]
    rcases List.mem_cons.mp hj with he | h
    · subst i
      rw [ite_eq_left hx]
      omega
    · have hp := ih h
      omega

theorem nz (X : Finset L) (j : L) (hx : j ∈ X) : code X ≠ 0 := by
  have hh : ∀ i : L, i ∈ List.finRange 31 := by decide +kernel
  exact nz_aux X j hx _ (hh j)

end Tiny


def money (p : P) (j : L) : ℕ := (amount.getD p.val []).getD j.val 0

def loadSum (s : Row) (j : L) := ∑ p ∈ s, money p j

def put (f : L → ℕ) : List L → ℕ
  | [] => 0
  | j :: js => f j + base * put f js

def pack (f : L → ℕ) := put f (List.finRange 31)
def shade (D : Finset L) (j : L) : ℕ := if j ∈ D then modulus else 0
def mask (D : Finset L) := pack (shade D)
def clip (D : Finset L) (f : L → ℕ) (j : L) : ℕ := if j ∈ D then f j else 0
def val (S : Row) (D : Finset L) := pack (clip D (loadSum S))
def freeLines (p : P) : Finset L := univ.filter (fun j => extended p j)

def forbidden (p : P) := (univ : Finset L).filter (fun j => ¬ extended p j)

def stream (f : P → ℕ) : List P → ℕ
  | [] => 0
  | p :: ps => f p + 4294967296 * stream f ps
def bundle (f : P → ℕ) := stream f (List.finRange 25)
def marker (E : Row) (p : P) := if p ∈ E then 2147483648 else 0
def flags (E : Row) := bundle (marker E)
def wordP (p : P) : WordP := (pack (money p), mask (freeLines p),
  Tiny.code (freeLines p), Tiny.code (forbidden p), flags {p})

def data := perm.map wordP

def amountOf (f : P → L → ℕ) (S : Row) (D : Finset L) : ℕ :=
  ∑ j ∈ D, ∑ p ∈ S, f p j

def score (S : Row) (D : Finset L) := amountOf money S D

theorem monotone (f : P → L → ℕ) {S T : Row} {D E : Finset L}
    (hs : S ⊆ T) (hd : D ⊆ E) : amountOf f S D ≤ amountOf f T E := by
  unfold amountOf
  refine le_trans (sum_le_sum (g:=fun j => ∑ p ∈ T, f p j) ?_) ?_
  · intro j _
    exact sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  · exact sum_le_sum_of_subset_of_nonneg hd (by intros; omega)

theorem score_small : score univ univ < modulus := by decide +kernel
theorem score_bound (S : Row) (D : Finset L) : score S D < modulus :=
  lt_of_le_of_lt (monotone money (subset_univ S) (subset_univ D)) score_small

theorem weight_bound (p : P) (j : L) : money p j < base := by
  have h := score_bound {p} {j}
  simpa [score,amountOf,base,modulus] using Nat.lt_succ_of_lt h

theorem col_bound (S : Row) (D : Finset L) (j : L) : clip D (loadSum S) j < base := by
  have h := score_bound S {j}
  unfold clip
  split
  · simpa [score,amountOf,loadSum,base,modulus] using Nat.lt_succ_of_lt h
  · decide +kernel


theorem low_bit (a b k : ℕ) (ha : a < base) (hk : k < 17) :
    (a + base*b).testBit k = a.testBit k := by
  have hm : (a + base*b) % 2^17 = a := by
    change (a + base*b) % base = a
    unfold base at *
    omega
  have h := Nat.testBit_mod_two_pow (a + base*b) 17 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < base) (hk : 17 ≤ k) :
    (a + base*b).testBit k = b.testBit (k-17) := by
  have hm : (a + base*b) >>> 17 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + base*b) / base = b
    unfold base at *
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-17)) hm
  simpa [Nat.testBit_shiftRight, show 17+(k-17)=k by omega,
    show k-17+17=k by omega] using h

theorem and_digit (a x y : ℕ) (c : Prop) [Decidable c] (ha : a < base) :
    (a + base*x) &&& ((if c then modulus else 0) + base*y) =
    (if c then a else 0) + base*(x &&& y) := by
  have hc : (if c then modulus else 0 : ℕ) < base := by split <;> decide +kernel
  have hd : (if c then a else 0) < base := by split <;> first | assumption | decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 17
  · rw [low_bit _ _ _ ha hk, low_bit _ _ _ hc hk, low_bit _ _ _ hd hk]
    have hall : ∀ i : Fin 17, (modulus : ℕ).testBit i.val = true := by decide +kernel
    have h : (modulus : ℕ).testBit k = true := hall ⟨k,hk⟩
    by_cases h' : c <;> simp [h', h]
  · have hl : 17 ≤ k := by omega
    rw [high_bit _ _ _ ha hl, high_bit _ _ _ hc hl, high_bit _ _ _ hd hl,
      Nat.testBit_and]


theorem and_pack (f : L → ℕ) (D : Finset L) (hf : ∀ j, f j < base) :
    pack f &&& mask D = pack (clip D f) := by
  unfold pack mask pack
  induction (List.finRange 31) with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [shade, clip] at ih ⊢
    rw [and_digit _ _ _ _ (hf j), ih]

theorem pack_add (f g : L → ℕ) :
    pack (fun j => f j + g j) = pack f + pack g := by
  unfold pack
  induction (List.finRange 31) with
  | nil => rfl
  | cons j js ih =>
    rw [put, put, put, ih]
    ring

theorem put_mod (f : L → ℕ) (l : List L) (hl : l.Nodup) :
    put f l % modulus = (∑ j ∈ l.toFinset, f j) % modulus := by
  induction l with
  | nil => simp [put]
  | cons j js ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hl
    have hh := ih hs
    rw [put, List.toFinset_cons, sum_insert (by simpa using hj)]
    have he : (f j + base * put f js) % modulus =
        (f j + put f js) % modulus := by unfold base modulus; omega
    rw [he, Nat.add_mod, hh, ← Nat.add_mod]

theorem decode (S : Row) (D : Finset L) : val S D % modulus = score S D := by
  have hn : (List.finRange 31).Nodup := by decide +kernel
  have hu : (List.finRange 31).toFinset = univ := by decide +kernel
  rw [val,pack,put_mod _ _ hn,hu]
  have hD : univ.filter (fun j => j ∈ D) = D := by ext; simp
  simp only [clip,← sum_filter,hD]
  exact Nat.mod_eq_of_lt (score_bound S D)


theorem erase_val (S : Row) (D : Finset L) (p : P) (hp : p ∈ S) :
    val S D - ((wordP p).1 &&& mask D) = val (S.erase p) D := by
  have he : clip D (loadSum S) =
      fun j => clip D (loadSum (S.erase p)) j + clip D (money p) j := by
    funext j
    by_cases hj : j ∈ D
    · simp only [clip, hj, ite_true, loadSum]
      exact (sum_erase_add _ (fun q => money q j) hp).symm
    · simp [clip, hj]
  change pack (clip D (loadSum S)) - (pack (money p) &&& mask D) = pack (clip D (loadSum (S.erase p)))
  rw [and_pack _ _ (weight_bound p), he, pack_add, Nat.add_sub_cancel]

theorem restrict_val (S : Row) (D : Finset L) (p : P) :
    val S D &&& (wordP p).2.1 = val S (D ∩ freeLines p) := by
  change pack (clip D (loadSum S)) &&& mask (freeLines p) = pack (clip (D ∩ freeLines p) (loadSum S))
  rw [and_pack _ _ (col_bound S D)]
  refine congrArg pack ?_
  funext j
  by_cases hj : j ∈ freeLines p <;> simp [clip, hj]

theorem restrict_mask (D : Finset L) (p : P) :
    mask D &&& (wordP p).2.1 = mask (D ∩ freeLines p) := by
  have h : ∀ j, shade D j < base := by
    intro j
    unfold shade
    split <;> decide +kernel
  change pack (shade D) &&& mask (freeLines p) = pack (shade (D ∩ freeLines p))
  rw [and_pack _ _ h]
  refine congrArg pack ?_
  funext j
  by_cases hj : j ∈ freeLines p <;> simp [clip, shade, hj]


abbrev Slot := Fin 1
def step (s : Slot) : ℕ := 2 ^ (17*s.val)
def limit (s : Slot) : ℕ := 2 ^ (17*s.val+17)
def low (s : Slot) (p : P) (j : L) := money p j % limit s
def price (s : Slot) (p : P) (j : L) : ℕ := low s p j / step s

theorem clear_bits : ∀ s : Slot, ∀ b : Fin 4,
    topMask.testBit (17*s.val+13+b.val) = true := by decide +kernel

theorem upper_digit (s : Slot) (n : ℕ) (h : n &&& topMask = 0) :
    n % limit s < step s * 8192 := by
  let a := 17*s.val
  have he : n % (2^(a+17)) = n % (2^(a+13)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hk : k < a+13
    · simp [hk, show k < a+17 by omega]
    by_cases hl : k < a+17
    · let b : Fin 4 := ⟨k-(a+13),by omega⟩
      have hb : topMask.testBit k = true := by
        have hh := clear_bits s b
        change topMask.testBit (a+13+(k-(a+13))) = true at hh
        rwa [show a+13+(k-(a+13))=k by omega] at hh
      have ht := congrArg (fun m : ℕ => m.testBit k) h
      simp [Nat.testBit_and,hb] at ht
      simp [ht]
    · simp [hk,hl]
  change n % (2^(a+17)) < 2^a * 2^13
  rw [he,← pow_add]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))


theorem low_total : ∀ s : Slot, amountOf (low s) univ univ < limit s := by
  decide +kernel

theorem mod_sum {α : Type} (D : Finset α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ x, f x % m = g x % m) :
    (∑ x ∈ D, f x) % m = (∑ x ∈ D, g x) % m := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [sum_insert hx,sum_insert hx,Nat.add_mod,h,ih,← Nat.add_mod]

theorem low_amount (s : Slot) (S : Row) (D : Finset L) :
    score S D % limit s = amountOf (low s) S D := by
  have hh : amountOf (low s) S D < limit s :=
    lt_of_le_of_lt (monotone _ (subset_univ S) (subset_univ D)) (low_total s)
  calc
    _ = amountOf (low s) S D % limit s := by
      apply mod_sum
      intro j
      apply mod_sum
      intro p
      simp [low]
    _ = _ := Nat.mod_eq_of_lt hh

theorem bounded (s : Slot) (S : Row) (D : Finset L)
    (h : score S D &&& topMask = 0) : amountOf (price s) S D ≤ 8191 := by
  have hh := upper_digit s _ h
  rw [low_amount] at hh
  have he : step s * amountOf (price s) S D ≤ amountOf (low s) S D := by
    unfold amountOf
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_sum]
    exact sum_le_sum (fun p _ => Nat.mul_div_le (low s p j) (step s))
  have hl := lt_of_le_of_lt he hh
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hl)


/- Pack the 25 tests for a forbidden intersection into 25 fields of
   width 32. The carry into bit 31 says the intersection is nonempty. -/

namespace Tiny

theorem upper (D : Finset L) : code D < 2147483648 := by
  have hh (l : List L) :
      put (fun i => if i ∈ D then 1 else 0) l < 2 ^ l.length := by
    induction l with
    | nil => simp [put]
    | cons i l ih =>
      rw [put,List.length_cons,Nat.pow_succ]
      split <;> omega
  have hn := hh (List.finRange 31)
  have he : (List.finRange 31).length = 31 := by decide +kernel
  rw [he] at hn
  exact hn

end Tiny

theorem chunk (n a b c x y : ℕ) (hn : n = 31 ∨ n = 32) (ha : a < 2^n) (hb : b < 2^n)
    (hc : c < 2^n) (he : a &&& b = c) :
    (a + 2^n * x) &&& (b + 2^n * y) = c + 2^n * (x &&& y) := by
  have lo (r u k : ℕ) (hr : r < 2^n) (hk : k < n) :
      (r + 2^n*u).testBit k = r.testBit k := by
    have hm : (r + 2^n*u) % 2^n = r := by
      rcases hn with h | h <;> subst n <;> omega
    have h := Nat.testBit_mod_two_pow (r + 2^n*u) n k
    rw [hm, decide_eq_true hk, Bool.true_and] at h
    exact h.symm
  have hi (r u k : ℕ) (hr : r < 2^n) (hk : n ≤ k) :
      (r + 2^n*u).testBit k = u.testBit (k-n) := by
    have hm : (r + 2^n*u) >>> n = u := by
      rw [Nat.shiftRight_eq_div_pow]
      rcases hn with h | h <;> subst n <;> omega
    have h := congrArg (fun x : ℕ => x.testBit (k-n)) hm
    simpa [Nat.testBit_shiftRight, show n+(k-n)=k by omega,
      show k-n+n=k by omega] using h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < n
  · rw [lo _ _ _ ha hk, lo _ _ _ hb hk, lo _ _ _ hc hk, ← he, Nat.testBit_and]
  · have hl : n ≤ k := by omega
    rw [hi _ _ _ ha hl, hi _ _ _ hb hl, hi _ _ _ hc hl, Nat.testBit_and]

theorem bundle_and (f g h : P → ℕ)
    (hf : ∀ p, f p < 4294967296) (hg : ∀ p, g p < 4294967296)
    (hh : ∀ p, h p < 4294967296) (he : ∀ p, f p &&& g p = h p) :
    bundle f &&& bundle g = bundle h := by
  unfold bundle
  induction (List.finRange 25) with
  | nil => simp [stream]
  | cons p l ih =>
    rw [stream,stream,stream,← ih]
    exact chunk 32 _ _ _ _ _ (.inr rfl) (hf p) (hg p) (hh p) (he p)

theorem bundle_add (f g : P → ℕ) :
    bundle f + bundle g = bundle (fun p => f p + g p) := by
  unfold bundle
  induction (List.finRange 25) with
  | nil => rfl
  | cons p l ih =>
    rw [stream,stream,stream,← ih]
    ring

theorem bundle_const (d : ℕ) :
    d * repeatMask = bundle (fun _ => d) := by
  have he : repeatMask = bundle (fun _ => 1) := by decide +kernel
  rw [he]
  unfold bundle
  induction (List.finRange 25) with
  | nil => simp [stream]
  | cons p l ih =>
    rw [stream,stream, mul_add, mul_one, mul_left_comm, ih]

theorem marker_lt (E : Row) (p : P) : marker E p < 4294967296 := by
  unfold marker
  split <;> decide

theorem add_flags (E : Row) (p : P) (h : p ∉ E) :
    flags E + (wordP p).2.2.2.2 = flags (insert p E) := by
  change bundle (marker E) + bundle (marker {p}) = bundle (marker (insert p E))
  rw [bundle_add]
  refine congrArg bundle ?_
  funext q
  by_cases hh : q = p <;> simp [marker,hh,h]

theorem gate (a : ℕ) (hl : a ≠ 0) (hu : a < 2147483648) :
    (a+2147483647) &&& 2147483648 = 2147483648 := by
  have he := chunk 31 (a-1) 0 0 1 1 (.inl rfl) (by omega) (by decide) (by decide) (by simp)
  rw [show a-1+2^31*1 = a+2147483647 by omega] at he
  exact he

theorem gate_ok (E : Row) (D : Finset L)
    (he : ∀ p ∈ E, Tiny.code D &&& Tiny.code (forbidden p) ≠ 0) :
    signal (Tiny.code D) &&& flags E = flags E := by
  have hm : panel = bundle (fun p => Tiny.code (forbidden p)) := by decide +kernel
  have ht : sentry = bundle (fun _ => 2147483647) := by decide +kernel
  have hh (L' : Finset L) : Tiny.code L' < 4294967296 :=
    lt_trans (Tiny.upper _) (by decide)
  have hi := bundle_and (fun _ => Tiny.code D) (fun p => Tiny.code (forbidden p))
    (fun p => Tiny.code (D ∩ forbidden p)) (fun _ => hh _) (fun _ => hh _)
      (fun _ => hh _) (fun p => Tiny.code_inter D (forbidden p))
  rw [signal,bundle_const,hm,ht,hi,bundle_add,flags]
  refine bundle_and _ _ _ ?_ (marker_lt E) (marker_lt E) ?_
  · intro p
    have h := Tiny.upper (D ∩ forbidden p)
    omega
  · intro p
    by_cases hp : p ∈ E
    · have h := he p hp
      rw [Tiny.code_inter] at h
      rw [marker,ite_eq_left hp]
      exact gate _ h (Tiny.upper _)
    · simp [marker,hp]


def maximal (X : Row) (Y : Finset L) (S : Row) :=
  ∀ p ∈ S, (∀ j ∈ Y, extended p j) → p ∈ X

def excluded (Y : Finset L) (S E : Row) :=
  ∀ p ∈ E, p ∉ S ∧ ∀ D : Finset L, Y ⊆ D →
    Tiny.code D &&& Tiny.code (forbidden p) ≠ 0

theorem hits {p : P} {X S : Row} {Y : Finset L} (h : maximal X Y S)
    (hp : p ∈ S) (hx : p ∉ X) (D : Finset L) (hd : Y ⊆ D) :
    Tiny.code D &&& (wordP p).2.2.2.1 ≠ 0 := by
  have hh : ¬ ∀ j ∈ Y, extended p j := fun he => hx (h p hp he)
  push Not at hh
  obtain ⟨j,hj,hf⟩ := hh
  change Tiny.code D &&& Tiny.code (forbidden p) ≠ 0
  rw [Tiny.code_inter]
  exact Tiny.nz _ j (mem_inter.mpr ⟨hd hj,mem_filter.mpr ⟨mem_univ _, hf⟩⟩)

theorem restrict_tiny (D : Finset L) (p : P) :
    Tiny.code D &&& (wordP p).2.2.1 = Tiny.code (D ∩ freeLines p) :=
  Tiny.code_inter D (freeLines p)

theorem sound (s : Slot) (X : Row) (Y : Finset L)
    (hz : ∀ p ∈ X, ∀ j ∈ Y, extended p j)
    (l : List P) (S : Row) (D : Finset L) (E : Row)
    (hs : X ⊆ S) (hd : Y ⊆ D) (hm : maximal X Y S) (he : excluded Y S E)
    (hn : l.Nodup) (hl : ∀ p ∈ l, p ∈ S)
    (hc : test (l.map wordP) (val S D) (mask D) (Tiny.code D) (flags E) = true) :
    amountOf (price s) X Y ≤ 8191 := by
  induction l generalizing S D E with
  | nil =>
    simp only [List.map_nil, test, decode, decide_eq_true_eq] at hc
    exact le_trans (monotone _ hs hd) (bounded s S D hc)
  | cons p l ih =>
    obtain ⟨hp, hnl⟩ := List.nodup_cons.mp hn
    have hps := hl p (List.mem_cons_self ..)
    have hls : ∀ q ∈ l, q ∈ S := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, test] at hc
    split at hc
    next h =>
      rw [decode] at h
      exact le_trans (monotone _ hs hd) (bounded s S D h)
    next _ =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨hlc,hrc⟩ := hc
      by_cases hx : p ∈ X
      · have ht : Y ⊆ D ∩ freeLines p :=
          fun j hj => mem_inter.mpr ⟨hd hj, mem_filter.mpr ⟨mem_univ _, hz p hx j hj⟩⟩
        rw [restrict_val, restrict_mask, restrict_tiny] at hrc
        have ha := gate_ok E (D ∩ freeLines p) (fun q hq => (he q hq).2 _ ht)
        rw [ite_eq_left ha] at hrc
        exact ih S _ E hs ht hm he hnl hls hrc
      · have hpe : p ∉ E := fun h => (he p h).1 hps
        rw [ite_eq_right (hits hm hps hx D hd),erase_val _ _ _ hps,add_flags E p hpe] at hlc
        refine ih (S.erase p) D _ ?_ hd ?_ ?_ hnl ?_ hlc
        · intro q hq
          exact mem_erase.mpr ⟨fun h => hx (h ▸ hq), hs hq⟩
        · intro q hq
          exact hm q (mem_of_mem_erase hq)
        · intro a ha
          rcases mem_insert.mp ha with h | h
          · rw [h]
            exact ⟨notMem_erase _ _, hits hm hps hx⟩
          · exact ⟨fun h' => (he a h).1 (mem_of_mem_erase h'), (he a h).2⟩
        · intro q hq
          exact mem_erase.mpr ⟨fun h => hp (h ▸ hq), hls q hq⟩


theorem gatherP (front back : List WordP) (v y d : ℕ) (e : ℕ)
    (h : ∀ m < 2 ^ front.length, troute back front m v y d e = true) :
    test (front ++ back) v y d e = true := by
  induction front generalizing v y d e with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append, test]
    split
    · rfl
    · rw [Bool.and_eq_true]
      constructor
      · split
        · rfl
        · apply ih
          intro m hm
          have h' := h (2*m) (by rw [List.length_cons, Nat.pow_succ]; omega)
          rw [troute, ite_eq_left (by omega : 2*m%2=0), show 2*m/2=m by omega] at h'
          exact h'
      · split
        · apply ih
          intro m hm
          have h' := h (2*m+1) (by rw [List.length_cons, Nat.pow_succ]; omega)
          rw [troute, ite_eq_right (by omega : ¬ (2*m+1)%2=0), show (2*m+1)/2=m by omega] at h'
          exact h'
        · rfl


def fullTest := test data (val (univ.erase 10) univ) (mask univ) (Tiny.code (univ : Finset L)) (flags ∅)
def rowFee (s : Slot) (p : P) := price s p 30
def cellFee (s : Slot) (p : P) (j : J) := price s p j.castSucc

theorem row30 : ∀ p : P, extended p 30 := by decide +kernel
theorem perm_ok : perm.Nodup ∧ (∀ p ∈ perm, p ≠ 10) := by decide +kernel

theorem cap (hc : fullTest = true) (s : Slot) (X : Row) (D : Col)
    (hx : 10 ∉ X) (hz : ∀ p ∈ X, ∀ j ∈ D, free p j) :
    (∑ p ∈ X, (rowFee s p + ∑ j ∈ D, cellFee s p j)) ≤ 8191 := by
  let Y : Finset L := insert 30 (D.image Fin.castSucc)
  have he : ∀ p ∈ X, ∀ j ∈ Y, extended p j := by
    intro p hp j hj
    rcases mem_insert.mp hj with h|h
    · rw [h]; exact row30 p
    · obtain ⟨k,hk,hk'⟩ := mem_image.mp h
      rw [← hk']
      exact hz p hp k hk
  have hs : X ⊆ univ.erase 10 :=
    fun p hp => mem_erase.mpr ⟨fun h => hx (h ▸ hp),mem_univ _⟩
  let X' := (univ.erase (10 : P)).filter (fun p => ∀ j ∈ Y, extended p j)
  have he' : ∀ p ∈ X', ∀ j ∈ Y, extended p j := fun _ h => (mem_filter.mp h).2
  have hm : maximal X' Y (univ.erase 10) := fun _ hp h => mem_filter.mpr ⟨hp,h⟩
  have hee : excluded Y (univ.erase 10) ∅ := by intro p h; exact (notMem_empty _ h).elim
  have h' := sound s X' Y he' perm (univ.erase 10) univ ∅
    (filter_subset _ _) (subset_univ _) hm hee
    perm_ok.1 (fun p hp => mem_erase.mpr ⟨perm_ok.2 p hp,mem_univ _⟩) hc
  have hxx : X ⊆ X' := fun p hp => mem_filter.mpr ⟨hs hp,he p hp⟩
  have h := le_trans (monotone (price s) hxx (Subset.refl Y)) h'
  have h30 : (30 : L) ∉ D.image Fin.castSucc := by
    intro hm
    obtain ⟨k,_,he⟩ := mem_image.mp hm
    have hh := congrArg Fin.val he
    change k.val = 30 at hh
    exact Nat.ne_of_lt k.isLt hh
  have hi : Set.InjOn (Fin.castSucc : J → L) ↑D := by
    intro a _ b _ he
    have he' := congrArg Fin.val he
    exact Fin.ext he'
  apply le_trans _ h
  apply le_of_eq
  unfold amountOf
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show Y = insert 30 (D.image Fin.castSucc) from rfl, sum_insert h30, sum_image hi]
  rfl


/- Cache the codes for the 23 branch choices.  The equality below is
   checked once, so the disjoint subtrees no longer need to reconstruct
   the finite sets of visible columns from scratch. -/
def compact (p : P) : WordP :=
  let m := table.getD p.val 0
  let a := (amount.getD p.val []).foldr (fun x y => x + base*y) 0
  let b := (List.range 31).foldr
    (fun j y => (if m.testBit j then 0 else modulus) + base*y) 0
  (a,b,2147483647-m,m,1 <<< (31 + 32*p.val))

def fastData := perm.map compact
theorem data_eq : data = fastData := by decide +kernel

def initialAmount : ℕ := 0x18d80ee8022c818d810900f87081301b540e140774056201f780e140b2e036a8204c0f520f5202cb836a81bbe0000078e81a800e140f8707a903c740e7e0000
def initialMask : ℕ := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem start_ok : val (univ.erase 10) univ = initialAmount ∧
    mask univ = initialMask ∧ Tiny.code (univ : Finset L) = 2147483647 ∧ flags ∅ = 0 := by
  decide +kernel

def part (m : ℕ) := troute (fastData.drop 8) (fastData.take 8) m initialAmount initialMask 2147483647 0
def slice0 : List ℕ := [0,1,2,3]
theorem slice0_ok : slice0.all part = true := by decide +kernel

def slice1 : List ℕ := [4,5,6,7,8,9,10,11]
theorem slice1_ok : slice1.all part = true := by decide +kernel

def slice2 : List ℕ := [12,13,14,15,16,17,18,19,20,21,22,23]
theorem slice2_ok : slice2.all part = true := by decide +kernel

def slice3 : List ℕ := [24,25,26,27,28,29,30,31,32,33,34,35]
theorem slice3_ok : slice3.all part = true := by decide +kernel

def slice4 : List ℕ := [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56]
theorem slice4_ok : slice4.all part = true := by decide +kernel

def slice5 : List ℕ := [57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79]
theorem slice5_ok : slice5.all part = true := by decide +kernel

def slice6 : List ℕ := [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124]
theorem slice6_ok : slice6.all part = true := by decide +kernel

def slice7 : List ℕ := [125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143]
theorem slice7_ok : slice7.all part = true := by decide +kernel

def slice8 : List ℕ := [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175]
theorem slice8_ok : slice8.all part = true := by decide +kernel

def slice9 : List ℕ := [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247]
theorem slice9_ok : slice9.all part = true := by decide +kernel

def slice10 : List ℕ := [248,249,250,251,252,253,254,255]
theorem slice10_ok : slice10.all part = true := by decide +kernel

def groups := slice0 ++ slice1 ++ slice2 ++ slice3 ++ slice4 ++ slice5 ++ slice6 ++ slice7 ++ slice8 ++ slice9 ++ slice10

theorem groups_ok : groups.all part = true := by
  simp only [groups, List.all_append, Bool.and_true,
    slice0_ok,
    slice1_ok,
    slice2_ok,
    slice3_ok,
    slice4_ok,
    slice5_ok,
    slice6_ok,
    slice7_ok,
    slice8_ok,
    slice9_ok,
    slice10_ok]

theorem groups_eq : groups = List.range 256 := by decide +kernel

theorem groups_full : ∀ i : Fin 256, i.val ∈ groups := by
  intro i
  rw [groups_eq]
  exact List.mem_range.mpr i.isLt

theorem finish (h : ∀ m < 256, part m = true) : fullTest = true := by
  have hn : (fastData.take 8).length = 8 := by decide +kernel
  have hh : ∀ m < 2 ^ (fastData.take 8).length,
      troute (fastData.drop 8) (fastData.take 8) m initialAmount initialMask 2147483647 0 = true := by
    intro m hm
    rw [hn] at hm
    exact h m hm
  have hc := gatherP _ _ _ _ _ _ hh
  rw [List.take_append_drop] at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := start_ok
  unfold fullTest
  rw [h₁,h₂,h₃,h₄,data_eq]
  exact hc

theorem certificate : fullTest = true :=
  finish (fun m h => List.all_eq_true.mp groups_ok m (groups_full ⟨m,h⟩))

def R : List ℕ := [0x0,0x40300008110000000603207,0x3004667068800902400082000,0x300473065f502600060050700,0x7c09567004600860001400,0x41200010390100000203080,0x30000032000103407600003,0x8070133560007605070078000,0x0,0xa03302b010214004166002920,0x60231672080214015000b0610,0x31310030030002000304004,0x500a050727204000ab0065000,0x60000030060305013000028,0x600020000006000803284,0x100060003004a05040,0x6002233510600600431050700,0x62500001000000006002066,0x40000070060001000700076,0x5010270351204304500005500,0x80000063000000204326020,0x2000300080005007001008,0x4000102313803002500010000,0x5738a8306080034000b0200,0x1058058601800a0504000b300,0x400003330c0006004500000,0x10100020120000000007088,0x310000000004002600014,0x5014300000408607780082900,0x36111435200575060740]
def face (p : P) (j : J) :=
  Nat.mod (Nat.shiftRight (R.getD j.val 0) (4*p.val)) 16

theorem row_ok : ∀ p : P, ∀ j : J, p ≠ 10 → p ≠ 23 →
    53 * face p j = cellFee 0 p j := by decide +kernel

theorem solution :
    let z (i : Fin 25) (j : Fin 30) := (([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : List ℕ).getD i.val 0).testBit j.val = false
    let R : List ℕ := [0x0,0x40300008110000000603207,0x3004667068800902400082000,0x300473065f502600060050700,0x7c09567004600860001400,0x41200010390100000203080,0x30000032000103407600003,0x8070133560007605070078000,0x0,0xa03302b010214004166002920,0x60231672080214015000b0610,0x31310030030002000304004,0x500a050727204000ab0065000,0x60000030060305013000028,0x600020000006000803284,0x100060003004a05040,0x6002233510600600431050700,0x62500001000000006002066,0x40000070060001000700076,0x5010270351204304500005500,0x80000063000000204326020,0x2000300080005007001008,0x4000102313803002500010000,0x5738a8306080034000b0200,0x1058058601800a0504000b300,0x400003330c0006004500000,0x10100020120000000007088,0x310000000004002600014,0x5014300000408607780082900,0x36111435200575060740]
    ∀ P : Finset (Fin 25), 10 ∉ P → 23 ∉ P →
      let Q := Finset.univ.filter fun j => ∀ i ∈ P, z i j
      (∑ j ∈ Q, ∑ i ∈ P, Nat.mod (Nat.shiftRight (R.getD j.val 0) (4*i.val)) 16) ≤ 154 := by
  intro z₀ R₀ X hx hy Q
  have h := cap certificate 0 X Q hx (fun i hi j hj => (mem_filter.mp hj).2 i hi)
  change (∑ j ∈ Q, ∑ i ∈ X, face i j) ≤ 154
  have h₂ : 53 * (∑ j ∈ Q, ∑ i ∈ X, face i j) ≤ 8191 := by
    rw [sum_comm,mul_sum]
    refine le_trans ?_ h
    apply sum_le_sum
    intro i hi
    have h₁ : i ≠ 10 := fun h => hx (h ▸ hi)
    have h₂ : i ≠ 23 := fun h => hy (h ▸ hi)
    rw [mul_sum]
    exact le_trans (sum_le_sum (fun j _ => (row_ok i j h₁ h₂).le)) (Nat.le_add_left _ _)
  omega

end Channel

set_option maxHeartbeats 3200000 in
theorem OG.S5e8b86c338f125314d4bcf32f11506d5 : let z (i : Fin 25) (j : Fin 30) := (([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : List ℕ).getD i.val 0).testBit j.val = false
let R : List ℕ := [0x0,0x40300008110000000603207,0x3004667068800902400082000,0x300473065f502600060050700,0x7c09567004600860001400,0x41200010390100000203080,0x30000032000103407600003,0x8070133560007605070078000,0x0,0xa03302b010214004166002920,0x60231672080214015000b0610,0x31310030030002000304004,0x500a050727204000ab0065000,0x60000030060305013000028,0x600020000006000803284,0x100060003004a05040,0x6002233510600600431050700,0x62500001000000006002066,0x40000070060001000700076,0x5010270351204304500005500,0x80000063000000204326020,0x2000300080005007001008,0x4000102313803002500010000,0x5738a8306080034000b0200,0x1058058601800a0504000b300,0x400003330c0006004500000,0x10100020120000000007088,0x310000000004002600014,0x5014300000408607780082900,0x36111435200575060740]
∀ P : Finset (Fin 25), 10 ∉ P → 23 ∉ P →
  let Q := Finset.univ.filter fun j => ∀ i ∈ P, z i j
  (∑ j ∈ Q, ∑ i ∈ P, Nat.mod (Nat.shiftRight (R.getD j.val 0) (4*i.val)) 16) ≤ 154 := by
  exact Channel.solution
