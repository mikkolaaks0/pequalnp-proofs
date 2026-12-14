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
Two row sets through point 2 must cover the twelve lines missed by
the fixed block.  When a point goes into the first set, eliminate from
the second all points hitting any of the same required lines.  An upper
bound on both heights gives an early rejection by the reciprocal-height
condition.  Only surviving pairs reach the final numerical test.

Sets are encoded by one bit every five positions, so reduction modulo
31 gives the cardinality without carries.  The search is split into
prefixes to keep individual kernel checks small.
-/

namespace TwinPoints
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

def cols (s : Row) : Finset J := univ.filter (fun j => ∀ i ∈ s, free i j)


abbrev Pair := Row × Row
def B : Row := {2,3,5,6}
def cheap (h k : ℕ) := 500 * (h + k) ≤ 181 * h * k
instance (h k : ℕ) : Decidable (cheap h k) := by unfold cheap; infer_instance

def finalTest (h k x y t : ℕ) : Prop :=
  let e := x + y - 12
  let d := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
  500*(h+k)*d + 100*h*k*(43*(24+e))^2 ≤ 219*h*k*d

instance (h k x y t : ℕ) : Decidable (finalTest h k x y t) := by
  unfold finalTest
  infer_instance

def good (b : Pair) : Prop :=
  2 ∈ b.1 ∧ 2 ∈ b.2 ∧ 5 ∈ cols b.2 ∧
  (∀ j, free 2 j → j ∈ cols B ∨ j ∈ cols b.1 ∨ j ∈ cols b.2) ∧
  cheap b.1.card b.2.card ∧ finalTest b.1.card b.2.card
    (cols b.1).card (cols b.2).card (cols B ∩ cols b.1 ∩ cols b.2).card

abbrev Word := ℕ × ℕ × ℕ
def start : ℕ := 1372106318229590578481349223515194401
def pivot : ℕ := 46040205615211218082865828579145165885702177
def initial : ℕ := 42878321206734665139240382655136800
def fixed : ℕ := 46038844444164593403584793941098150029688832

def order : List P := [0,24,12,7,21,14,16,20,3,5,6,11,15,22,1,4,8,9,10,13,17,18,23,19]
def keys : List Word :=
  [(1372106318229590578481349223515194400, 46040205616508024685547155704477108719879200, 42877053556096657976850028849824800),
   (42878322444674705577542163234849825, 1438757713205536263457411951455767206331425, 42878321206696886171348594114692128),
   (1372106318229590577328427718908347425, 45996690679611281544044948222032288257441825, 42837716773446104666223691347002400),
   (1372106318229590578481349189155456033, 46038886980799059217279364128724996037050401, 42878322444636926609614089703392289),
   (1372065753410383275140501329012622369, 1438757754742603905740136988338193230234625, 1372065713795093090999767600332801025),
   (1372106318229589397889728506103890977, 45996692008798711273022441211588021495825441, 1370806975087729797240145975721329665),
   (1372106318228381652661734594340488225, 44646450247668997683545614264050675612681217, 1370767679194540642376564193383941121),
   (1372105050578990350251947726811989025, 1438756425515914147565745901287827624199200, 1372105050540265764499670017634206752),
   (1372106318229590578481349223515161633, 46040205574970916229966465659753970061542433, 1049633),
   (1372106318229590578481349223481639969, 46038887022296908841746275828224304539010080, 1329227995786124835616909836874155008),
   (1372106318229590578481349222441452577, 46038887021039398247064315506130047997084673, 41538414482359878161538667312579584),
   (1372106318229590578445320426496230433, 45996691967300902461853382725878508390745089, 1299382717256450193275745684423681),
   (1372106318229552799549486266353484833, 44646451535358618637658385957173517322585120, 41578980579402954578502205474604064),
   (1370808244014956871574216599432889377, 1438757754703346351175396379063999897042977, 1370808242775768910051088787979633665),
   (1372106318229590578481349223515194369, 46040205616468727515768933670376140755207169, 1370767677956599422500724285318923265),
   (1372106318229590578481349223514145825, 46040204287281256937186852239235703688430625, 1329269869107954808456924592500409377),
   (1372106318229590578481348124003566625, 46038885693109477914685590418564815602582561, 1330567942123371881274200511212422177),
   (1372106318229590578481314039143105569, 46038887022336206047830087088324934425936929, 1370808244013747945753439751000556577),
   (1372106318229590578480223323608351777, 45996692007541163501454819763610807780279328, 1370806976363109938592176432080749600),
   (1372106318229590541587861076096091169, 45996692008838009640882748790251776386270241, 1329269867908700395435240148732740641),
   (1372106318190904952253681089924596769, 44646451576895724618606845845807115908710433, 1330566675672024922368386107048985633),
   (1372106316991650539195968948616070177, 44646451576856389073858551770714672987112481, 41872123821119718753823563449344),
   (1330567943361311957453105252881433633, 1438757753445836954579026515488330948281377, 1330567942084686255010538800407381025),
   (1372106278615509321349180426743219233, 44646451575598919292475590664169139164185633, 1372065713796302016855411027600213025)]


def right (h x : ℕ) : List Word → ℕ → ℕ → ℕ
  | [], u, y =>
    if cheap h (u%31) ∧ finalTest h (u%31) (x%31) (y%31) ((fixed &&& x &&& y)%31)
      then 1 else 0
  | w :: ws, u, y =>
    if cheap h (u%31) then
      if u &&& w.1 = u then right h x ws u y
      else right h x ws (u &&& w.1) y + right h x ws u (y &&& w.2.1)
    else 0

def left : List Word → ℕ → ℕ → ℕ → ℕ
  | [], u, x, v => right (u%31) x keys v pivot
  | w :: ws, u, x, v =>
    if cheap (u%31) (v%31) then
      left ws (u &&& w.1) x v + left ws u (x &&& w.2.1) (v &&& w.2.2)
    else 0

def route (back : List Word) : List Word → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, u, x, v => left back u x v
  | w :: ws, m, u, x, v =>
    if cheap (u%31) (v%31) then
      if m%2 = 0 then route back ws (m/2) (u &&& w.1) x v
      else route back ws (m/2) u (x &&& w.2.1) (v &&& w.2.2)
    else 0

def combine : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | n+1, f => combine n (fun k => f (2*k)) + combine n (fun k => f (2*k+1))


theorem combine_zero (n : ℕ) (f : ℕ → ℕ) (h : ∀ m < 2 ^ n, f m = 0) :
    combine n f = 0 := by
  induction n generalizing f with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [combine]
    have h₀ := ih (fun k => f (2*k)) (fun k hk => h _ (by rw [Nat.pow_succ]; omega))
    have h₁ := ih (fun k => f (2*k+1)) (fun k hk => h _ (by rw [Nat.pow_succ]; omega))
    rw [h₀,h₁]

theorem gather (front back : List Word) (u x v : ℕ) (f : ℕ → ℕ)
    (h : ∀ m < 2 ^ front.length, route back front m u x v = f m) :
    left (front ++ back) u x v = combine front.length f := by
  induction front generalizing u x v f with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append, left]
    split
    next hc =>
      rw [List.length_cons, combine]
      apply congrArg₂ Nat.add
      · apply ih
        intro m hm
        have h' := h (2*m) (by rw [List.length_cons,Nat.pow_succ]; omega)
        rw [route, ite_eq_left hc, ite_eq_left (by omega : 2*m%2=0),
          show 2*m/2=m by omega] at h'
        exact h'
      · apply ih
        intro m hm
        have h' := h (2*m+1) (by rw [List.length_cons,Nat.pow_succ]; omega)
        rw [route, ite_eq_left hc, ite_eq_right (by omega : ¬ (2*m+1)%2=0),
          show (2*m+1)/2=m by omega] at h'
        exact h'
    next hc =>
      symm
      apply combine_zero
      intro m hm
      rw [← h m hm, route, ite_eq_right hc]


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

def freeCols (p : P) : Col := univ.filter (fun j => free p j)

def mates (p : P) : Row := univ.filter
  (fun q => ∀ j, free 2 j → j ∉ cols B → ¬ free p j → free q j)

def allowed (X : Row) : Row := univ.filter
  (fun q => free q 5 ∧ ∀ p ∈ X, q ∈ mates p)

def word (p : P) : Word :=
  (code (univ.erase p), code (freeCols p), code (mates p))

theorem words_ok : order.map word = keys := by decide +kernel
theorem order_ok : ∀ p : P, p ≠ 2 → p ∈ order := by decide +kernel
theorem pivot_ok : code (cols {2}) = pivot := by decide +kernel
theorem start_ok : code (univ : Row) = start := by decide +kernel
theorem fixed_ok : code (cols B) = fixed := by decide +kernel
theorem initial_ok : code (allowed {2}) = initial := by decide +kernel


theorem allowed_sub (b : Pair) (h : good b) : b.2 ⊆ allowed b.1 := by
  intro q hq
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h.2.2.1).2 q hq, ?_⟩
  intro p hp
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j hj hb hn
  rcases h.2.2.2.1 j hj with h₁ | h₂ | h₃
  · exact (hb h₁).elim
  · exact (hn ((mem_filter.mp h₂).2 p hp)).elim
  · exact (mem_filter.mp h₃).2 q hq

theorem allowed_mono {X Y : Row} (h : X ⊆ Y) : allowed Y ⊆ allowed X := by
  intro q hq
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_univ _,h₁,fun p hp => h₂ p (h hp)⟩

theorem trim (p : P) (U : Row) :
    code U &&& (word p).1 = code (U.erase p) := by
  change code U &&& code (univ.erase p) = _
  rw [code_inter]
  refine congrArg code ?_
  ext i
  simp [and_comm]

theorem add_col (p : P) (X : Row) :
    code (cols X) &&& (word p).2.1 = code (cols (insert p X)) := by
  change code (cols X) &&& code (freeCols p) = _
  rw [code_inter]
  refine congrArg code ?_
  ext i
  simp [cols,freeCols,and_comm]

theorem add_mate (p : P) (X : Row) :
    code (allowed X) &&& (word p).2.2 = code (allowed (insert p X)) := by
  change code (allowed X) &&& code (mates p) = _
  rw [code_inter]
  refine congrArg code ?_
  ext i
  simp [allowed,and_assoc,and_comm,and_left_comm]


theorem price_mono (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (h : cheap a b) : cheap c d := by
  unfold cheap at *
  have ha' : 500 ≤ 181*a := by
    by_contra hn
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) hb
    nlinarith only [h,hh]
  have hb' : 500 ≤ 181*b := by
    by_contra hn
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) ha
    nlinarith only [h,hh]
  have hc : 500 ≤ 181*c := ha'.trans (by omega)
  nlinarith only [h,ha',hb',hc,hac,hbd]

theorem upper_price (b : Pair) (h : good b) {U W : Row} (hx : b.1 ⊆ U) (hy : b.2 ⊆ W) :
    cheap U.card W.card := price_mono _ _ _ _
    (card_pos.mpr ⟨2,h.1⟩) (card_pos.mpr ⟨2,h.2.1⟩)
    (card_le_card hx) (card_le_card hy) h.2.2.2.2.1

def spans (l : List P) (X U : Row) : Prop :=
  ∀ p ∈ U, p ∉ X → p ∈ l

theorem starts (U : Row) : spans order {2} U := by
  intro p _ h
  exact order_ok p (fun he => h (mem_singleton.mpr he))

theorem spans_out {p : P} {l : List P} {X U : Row} (h : spans (p::l) X U) :
    spans l X (U.erase p) := by
  intro q hq hn
  obtain ⟨he,hq⟩ := mem_erase.mp hq
  exact (List.mem_cons.mp (h q hq hn)).resolve_left he

theorem spans_in {p : P} {l : List P} {X U : Row} (h : spans (p::l) X U) :
    spans l (insert p X) U := by
  intro q hq hn
  have he : q ≠ p := fun h => hn (mem_insert.mpr (.inl h))
  exact (List.mem_cons.mp (h q hq (fun h => hn (mem_insert_of_mem h)))).resolve_left he


theorem ends {X U Y : Row} (h : spans [] X U) (hy : X ⊆ Y) (hu : Y ⊆ U) :
    Y = X ∧ Y = U := by
  have he : U ⊆ X := by
    intro q hq
    by_contra ht
    exact List.not_mem_nil (h q hq ht)
  exact ⟨Subset.antisymm (hu.trans he) hy,Subset.antisymm hu (he.trans hy)⟩

theorem partition (S : Finset Pair) (r : Pair → Prop) [DecidablePred r] (a b : ℕ)
    (hl : (S.filter (fun x => ¬r x)).card ≤ a) (hr : (S.filter r).card ≤ b) :
    S.card ≤ a+b := by
  have he : S.filter (fun x => ¬r x) ∪ S.filter r = S := by
    ext x
    by_cases h : r x <;> simp [h]
  have hd : Disjoint (S.filter (fun x => ¬r x)) (S.filter r) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2 (mem_filter.mp h').2
  have hh := card_union_of_disjoint hd
  rw [he] at hh
  omega

theorem trim_iff {p : P} {U : Row} (h : code (U.erase p) = code U) :
    U.erase p = U := by
  apply eq_of_subset_of_card_le (erase_subset _ _)
  rw [← row_size U, ← row_size (U.erase p),h]

theorem singleton_price (X : Row) (S : Finset Pair) (Y U : Row)
    (ht : spans [] Y U)
    (hs : ∀ b ∈ S, good b ∧ b.1 = X ∧ Y ⊆ b.2 ∧ b.2 ⊆ U) :
    S.card ≤ right X.card (code (cols X)) [] (code U) (code (cols Y)) := by
  by_cases hn : S.Nonempty
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨hg,hx,hl,hu⟩ := hs b hb
    obtain ⟨he,hf⟩ := ends ht hl hu
    have hc : S ⊆ {(X,Y)} := by
      intro c h
      obtain ⟨_,hx,hl,hu⟩ := hs c h
      exact mem_singleton.mpr (Prod.ext hx (ends ht hl hu).1)
    have hh := card_le_card hc
    rw [card_singleton] at hh
    have h₁ := hg.2.2.2.2.1
    have h₂ := hg.2.2.2.2.2
    rw [hx,hf] at h₁
    rw [hx,he] at h₂
    have h₃ : U = Y := hf.symm.trans he
    rw [right,row_size,col_size,col_size,← fixed_ok,code_inter,code_inter,col_size]
    rw [h₃] at h₁ ⊢
    rw [ite_eq_left ⟨h₁,h₂⟩]
    exact hh
  · rw [eq_empty_iff_forall_notMem.mpr (show ∀ x, x ∉ S from fun x h => hn ⟨x,h⟩),card_empty]
    exact Nat.zero_le _


theorem right_sound (X : Row) (l : List P) (S : Finset Pair) (Y U : Row)
    (ht : spans l Y U)
    (hs : ∀ b ∈ S, good b ∧ b.1 = X ∧ Y ⊆ b.2 ∧ b.2 ⊆ U) :
    S.card ≤ right X.card (code (cols X)) (l.map word) (code U) (code (cols Y)) := by
  induction l generalizing S Y U with
  | nil => exact singleton_price _ _ _ _ ht hs
  | cons p l ih =>
    rw [List.map_cons,right,row_size,trim]
    split
    next hc =>
      split
      next he =>
        have ht' := spans_out ht
        rw [trim_iff he] at ht'
        exact ih S Y U ht' hs
      next _ =>
        rw [add_col]
        apply partition S (fun b => p ∈ b.2)
        · apply ih _ _ _ (spans_out ht)
          intro b hb
          obtain ⟨hb,hp⟩ := mem_filter.mp hb
          obtain ⟨hg,hx,hl,hu⟩ := hs b hb
          exact ⟨hg,hx,hl,fun q hq => mem_erase.mpr ⟨fun he => hp (he ▸ hq),hu hq⟩⟩
        · apply ih _ _ _ (spans_in ht)
          intro b hb
          obtain ⟨hb,hp⟩ := mem_filter.mp hb
          obtain ⟨hg,hx,hl,hu⟩ := hs b hb
          exact ⟨hg,hx,insert_subset hp hl,hu⟩
    next hc =>
      have he : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hg,hx,_,hu⟩ := hs b hb
        exact hc (upper_price b hg (show b.1 ⊆ X from fun _ h => hx ▸ h) hu)
      rw [he,card_empty]


theorem left_sound (l : List P) (S : Finset Pair) (X U : Row)
    (ht : spans l X U)
    (hs : ∀ b ∈ S, good b ∧ X ⊆ b.1 ∧ b.1 ⊆ U) :
    S.card ≤ left (l.map word) (code U) (code (cols X)) (code (allowed X)) := by
  induction l generalizing S X U with
  | nil =>
    rw [List.map_nil,left,row_size,← words_ok,← pivot_ok]
    by_cases hn : S.Nonempty
    · obtain ⟨b,hb⟩ := hn
      obtain ⟨_,hl,hu⟩ := hs b hb
      obtain ⟨he,hf⟩ := ends ht hl hu
      rw [show U = X from hf.symm.trans he]
      apply right_sound _ _ _ _ _ (starts _)
      intro c hc
      obtain ⟨hg,hl,hu⟩ := hs c hc
      exact ⟨hg,(ends ht hl hu).1,singleton_subset_iff.mpr hg.2.1,
        (allowed_sub c hg).trans (allowed_mono hl)⟩
    · rw [eq_empty_iff_forall_notMem.mpr (show ∀ x, x ∉ S from fun x h => hn ⟨x,h⟩),card_empty]
      exact Nat.zero_le _
  | cons p l ih =>
    rw [List.map_cons,left,row_size,row_size]
    split
    next _ =>
      rw [trim,add_col,add_mate]
      apply partition S (fun b => p ∈ b.1)
      · apply ih _ _ _ (spans_out ht)
        intro b hb
        obtain ⟨hb,hp⟩ := mem_filter.mp hb
        obtain ⟨hg,hl,hu⟩ := hs b hb
        exact ⟨hg,hl,fun q hq => mem_erase.mpr ⟨fun he => hp (he ▸ hq),hu hq⟩⟩
      · apply ih _ _ _ (spans_in ht)
        intro b hb
        obtain ⟨hb,hp⟩ := mem_filter.mp hb
        obtain ⟨hg,hl,hu⟩ := hs b hb
        exact ⟨hg,insert_subset hp hl,hu⟩
    next hc =>
      have he : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hg,hl,hu⟩ := hs b hb
        exact hc (upper_price b hg hu ((allowed_sub b hg).trans (allowed_mono hl)))
      rw [he,card_empty]


def results : List ℕ :=
  [0,1,0,3,0,1,3,7,0,2,9,21,1,1,21,2,
   0,0,0,0,3,0,9,0,0,0,1,0,0,0,5,0,
   0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,
   0,1,0,1,1,0,2,0,0,0,2,0,3,0,9,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,2,3,15,0,3,2,11,0,1,0,7,0,0,0,0,
   0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,
   2,9,0,0,0,14,0,1,0,0,0,0,0,0,0,0,
   0,0,0,0,3,11,1,1,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def result (m : ℕ) := results.getD m 0

def verify (m : ℕ) := decide
  (route (keys.drop 8) (keys.take 8) m start pivot initial = result m)

def part0 : List ℕ := [0,1]
theorem part0_ok : part0.all verify = true := by decide +kernel

def part1 : List ℕ := [2]
theorem part1_ok : part1.all verify = true := by decide +kernel

def part2 : List ℕ := [3]
theorem part2_ok : part2.all verify = true := by decide +kernel

def part3 : List ℕ := [4]
theorem part3_ok : part3.all verify = true := by decide +kernel

def part4 : List ℕ := [5]
theorem part4_ok : part4.all verify = true := by decide +kernel

def part5 : List ℕ := [6]
theorem part5_ok : part5.all verify = true := by decide +kernel

def part6 : List ℕ := [7,8]
theorem part6_ok : part6.all verify = true := by decide +kernel

def part7 : List ℕ := [9]
theorem part7_ok : part7.all verify = true := by decide +kernel

def part8 : List ℕ := [10]
theorem part8_ok : part8.all verify = true := by decide +kernel

def part9 : List ℕ := [11]
theorem part9_ok : part9.all verify = true := by decide +kernel

def part10 : List ℕ := [12,13]
theorem part10_ok : part10.all verify = true := by decide +kernel

def part11 : List ℕ := [14]
theorem part11_ok : part11.all verify = true := by decide +kernel

def part12 : List ℕ := [15,16,17,18,19]
theorem part12_ok : part12.all verify = true := by decide +kernel

def part13 : List ℕ := [20]
theorem part13_ok : part13.all verify = true := by decide +kernel

def part14 : List ℕ := [21,22,23]
theorem part14_ok : part14.all verify = true := by decide +kernel

def part15 : List ℕ := [24,25,26,27,28,29,30,31]
theorem part15_ok : part15.all verify = true := by decide +kernel

def part16 : List ℕ := [32,33,34]
theorem part16_ok : part16.all verify = true := by decide +kernel

def part17 : List ℕ := [35,36,37,38,39,40,41]
theorem part17_ok : part17.all verify = true := by decide +kernel

def part18 : List ℕ := [42,43,44,45,46,47,48,49,50,51,52]
theorem part18_ok : part18.all verify = true := by decide +kernel

def part19 : List ℕ := [53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68]
theorem part19_ok : part19.all verify = true := by decide +kernel

def part20 : List ℕ := [69,70,71,72,73,74,75,76,77]
theorem part20_ok : part20.all verify = true := by decide +kernel

def part21 : List ℕ := [78,79,80,81,82,83]
theorem part21_ok : part21.all verify = true := by decide +kernel

def part22 : List ℕ := [84,85,86,87,88]
theorem part22_ok : part22.all verify = true := by decide +kernel

def part23 : List ℕ := [89,90,91,92,93,94,95,96,97,98,99]
theorem part23_ok : part23.all verify = true := by decide +kernel

def part24 : List ℕ := [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
theorem part24_ok : part24.all verify = true := by decide +kernel

def part25 : List ℕ := [128,129]
theorem part25_ok : part25.all verify = true := by decide +kernel

def part26 : List ℕ := [130]
theorem part26_ok : part26.all verify = true := by decide +kernel

def part27 : List ℕ := [131,132]
theorem part27_ok : part27.all verify = true := by decide +kernel

def part28 : List ℕ := [133,134,135,136]
theorem part28_ok : part28.all verify = true := by decide +kernel

def part29 : List ℕ := [137,138]
theorem part29_ok : part29.all verify = true := by decide +kernel

def part30 : List ℕ := [139,140,141,142,143,144]
theorem part30_ok : part30.all verify = true := by decide +kernel

def part31 : List ℕ := [145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160]
theorem part31_ok : part31.all verify = true := by decide +kernel

def part32 : List ℕ := [161,162]
theorem part32_ok : part32.all verify = true := by decide +kernel

def part33 : List ℕ := [163,164,165,166]
theorem part33_ok : part33.all verify = true := by decide +kernel

def part34 : List ℕ := [167,168,169,170,171,172,173,174]
theorem part34_ok : part34.all verify = true := by decide +kernel

def part35 : List ℕ := [175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196]
theorem part35_ok : part35.all verify = true := by decide +kernel

def part36 : List ℕ := [197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226]
theorem part36_ok : part36.all verify = true := by decide +kernel

def part37 : List ℕ := [227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246]
theorem part37_ok : part37.all verify = true := by decide +kernel

def part38 : List ℕ := [247,248,249,250,251,252,253,254,255]
theorem part38_ok : part38.all verify = true := by decide +kernel

def groups := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21 ++ part22 ++ part23 ++ part24 ++ part25 ++ part26 ++ part27 ++ part28 ++ part29 ++ part30 ++ part31 ++ part32 ++ part33 ++ part34 ++ part35 ++ part36 ++ part37 ++ part38

theorem groups_ok : groups.all verify = true := by
  simp only [groups, List.all_append, Bool.and_true,
    part0_ok,
    part1_ok,
    part2_ok,
    part3_ok,
    part4_ok,
    part5_ok,
    part6_ok,
    part7_ok,
    part8_ok,
    part9_ok,
    part10_ok,
    part11_ok,
    part12_ok,
    part13_ok,
    part14_ok,
    part15_ok,
    part16_ok,
    part17_ok,
    part18_ok,
    part19_ok,
    part20_ok,
    part21_ok,
    part22_ok,
    part23_ok,
    part24_ok,
    part25_ok,
    part26_ok,
    part27_ok,
    part28_ok,
    part29_ok,
    part30_ok,
    part31_ok,
    part32_ok,
    part33_ok,
    part34_ok,
    part35_ok,
    part36_ok,
    part37_ok,
    part38_ok]

theorem groups_full : ∀ i : Fin 256, i.val ∈ groups := by decide +kernel

theorem certificate : left keys start pivot initial = 204 := by
  have h : ∀ m < 2 ^ (keys.take 8).length,
      route (keys.drop 8) (keys.take 8) m start pivot initial = result m := by
    intro m hm
    have hm' : m < 256 := hm
    exact of_decide_eq_true ((List.all_eq_true.mp groups_ok) m (groups_full ⟨m, hm'⟩))
  have hc := gather _ _ _ _ _ _ h
  rw [List.take_append_drop] at hc
  rw [hc]
  decide +kernel


theorem solution :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
    let R := Finset (Fin 25)
    let c := fun P : R => Finset.univ.filter fun j => ∀ i ∈ P, z i j
    let B : R := {2,3,5,6}
    let r := fun b : R × R =>
      let X := c b.1
      let Y := c b.2
      let h := b.1.card
      let k := b.2.card
      let e := X.card + Y.card - 12
      let t := (c B ∩ X ∩ Y).card
      let d := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
      2 ∈ b.1 ∧ 2 ∈ b.2 ∧ 5 ∈ Y ∧ (∀ j, z 2 j → j ∈ c B ∨ j ∈ X ∨ j ∈ Y) ∧
      500*(h+k) ≤ 181*h*k ∧ 500*(h+k)*d + 100*h*k*(43*(24+e))^2 ≤ 219*h*k*d
    ∀ S : Finset (R × R), (∀ b ∈ S, r b) → S.card ≤ 204 := by

  intro M z R c B r S hS
  have hh : ∀ b ∈ S, good b ∧ ({2} : Row) ⊆ b.1 ∧ b.1 ⊆ (univ : Row) := by
    intro b hb
    have hg : good b := hS b hb
    exact ⟨hg,singleton_subset_iff.mpr hg.1,subset_univ _⟩
  have hs := left_sound _ S _ _ (starts _) hh
  rw [words_ok,start_ok,pivot_ok,initial_ok,certificate] at hs
  exact hs

end TwinPoints

set_option maxHeartbeats 3200000 in
theorem OG.Sd81b02646bde706c07dd9c104afca2eb : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let R := Finset (Fin 25)
let c := fun P : R => Finset.univ.filter fun j => ∀ i ∈ P, z i j
let B : R := {2,3,5,6}
let r := fun b : R × R =>
  let X := c b.1
  let Y := c b.2
  let h := b.1.card
  let k := b.2.card
  let e := X.card + Y.card - 12
  let t := (c B ∩ X ∩ Y).card
  let d := 1089600 + 90800*e + 160000*(e+2*t) + 225*e^2
  2 ∈ b.1 ∧ 2 ∈ b.2 ∧ 5 ∈ Y ∧ (∀ j, z 2 j → j ∈ c B ∨ j ∈ X ∨ j ∈ Y) ∧
  500*(h+k) ≤ 181*h*k ∧ 500*(h+k)*d + 100*h*k*(43*(24+e))^2 ≤ 219*h*k*d
∀ S : Finset (R × R), (∀ b ∈ S, r b) → S.card ≤ 204 := by
  exact TwinPoints.solution
