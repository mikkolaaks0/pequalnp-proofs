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
After the fixed set has been removed, the four remaining column sets
have total size eighteen. A fee lower bound forces at least two of
the four into a short list. For these two, the shared column and the
columns still to be assigned follow from the multiplicities.
-/

namespace Repeated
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

def R : List ℕ := [0x0,0x40300008110000000603207,0x3004667068800902400082000,0x300473065f502600060050700,0x7c09567004600860001400,0x41200010390100000203080,0x30000032000103407600003,0x8070133560007605070078000,0x0,0xa03302b010214004166002920,0x60231672080214015000b0610,0x31310030030002000304004,0x500a050727204000ab0065000,0x60000030060305013000028,0x600020000006000803284,0x100060003004a05040,0x6002233510600600431050700,0x62500001000000006002066,0x40000070060001000700076,0x5010270351204304500005500,0x80000063000000204326020,0x2000300080005007001008,0x4000102313803002500010000,0x5738a8306080034000b0200,0x1058058601800a0504000b300,0x400003330c0006004500000,0x10100020120000000007088,0x310000000004002600014,0x5014300000408607780082900,0x36111435200575060740]
def D : Col := univ.filter (free 23)
def B : Col := {2,4,7,8,12,19,23,24,28}
def K (T : Col) := (univ.filter fun p => ∀ j ∈ T, free p j).erase 10
def bit (T : Col) (j : J) : ℕ := if j ∈ T then 1 else 0
def target (j i : J) : ℕ := if i = j then 4 else if i ∈ D then 1 else 0
def price (T : Col) := 100000 / (K T).card
def money (T : Col) :=
  ∑ j ∈ T, ∑ i ∈ K T, Nat.mod (Nat.shiftRight (R.getD j.val 0) (4*i.val)) 16

theorem fixed : B.card = 9 ∧ price B = 16666 ∧ money B = 0 := by decide +kernel

theorem total : ∀ j ∈ D, ∑ i, target j i = 27 := by decide +kernel

theorem bit_sum (X : Col) : (∑ i, bit X i) = X.card := by
  have he : univ.filter (fun i => i ∈ X) = X := by ext; simp
  simp [bit,← sum_filter,he]

theorem K_insert (X : Col) (j : J) : K (insert j X) = K X ∩ K {j} := by
  ext p
  simp only [K,mem_erase,mem_filter,mem_inter,mem_univ,true_and]
  simp [and_left_comm,and_assoc,and_comm]

theorem K_mono {X Y : Col} (h : X ⊆ Y) : K Y ⊆ K X := by
  intro p hp
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hp).2 j (h hj)⟩⟩

theorem K_positive {X : Col} (h : X ⊆ D) : 0 < (K X).card :=
  card_pos.mpr ⟨23,mem_erase.mpr ⟨by decide,
    mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp (h hj)).2⟩⟩⟩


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

theorem col_inj {X Y : Col} (h : code X = code Y) : X = Y := by
  have he : code (X ∩ Y) = code Y := by
    rw [← code_inter,h,code_inter]
    simp
  have hc : (X ∩ Y).card = Y.card := by rw [← col_size,← col_size,he]
  have hd : X.card = Y.card := by rw [← col_size,← col_size,h]
  have ha : X ∩ Y = X := eq_of_subset_of_card_le (fun _ hx => (mem_inter.mp hx).1) (by omega)
  have hb : X ∩ Y = Y := eq_of_subset_of_card_le (fun _ hx => (mem_inter.mp hx).2) (by omega)
  exact ha.symm.trans hb



def baseFee (n : ℕ) := (72686090633010182773889103478725951663869503180034907679384352692499124707479546957465219115116288681073992652739363665833620844014693802408 >>> (15*n)) % 32768

def otherFee (n : ℕ) := if n = 5 then 11111 else if n = 9 then 20000 else baseFee n

theorem upper_fee : ∀ i : Fin 31, baseFee i.val ≤ 25000 ∧ otherFee i.val ≤ 25000 :=
  by decide +kernel

theorem three_costly : ∀ i j k : Fin 19,
    39277 < baseFee i.val + otherFee j.val + otherFee k.val +
      otherFee (18 - (i.val+j.val+k.val)) := by decide +kernel

def winners : List Col :=
  [{1,2,5,11,17,20,21,26,27},
   {0,4,5,6,14,15,21,26,27},
   {1,6,8,13,15,18,20,26,27},
   {0,6,11,13,18,20,23,26,27},
   {1,5,8,11,13,15,20,21,27},
   {0,5,6,11,15,18,21,23,27},
   {2,11,17,21,27},
   {1,5,17,21,27},
   {5,11,15,21,27},
   {0,6,15,21,27},
   {0,5,14,21,27},
   {1,14,19,21,27},
   {6,13,19,21,27},
   {1,8,13,21,27},
   {0,13,18,20,27},
   {5,12,18,20,27},
   {1,8,18,20,27},
   {8,13,15,20,27},
   {4,11,15,20,27},
   {1,5,11,20,27},
   {1,6,13,18,27},
   {6,11,18,23,27},
   {1,11,18,24,27},
   {0,5,18,23,27},
   {1,7,11,17,27},
   {0,5,12,17,27},
   {4,5,14,15,27},
   {0,14,15,24,27},
   {0,7,13,15,27},
   {2,6,11,15,27},
   {0,6,13,23,27},
   {8,11,18,21,26},
   {2,5,11,21,26},
   {0,7,18,20,26},
   {1,11,17,20,26},
   {0,14,19,20,26},
   {0,6,11,20,26},
   {5,11,19,20,26},
   {4,6,11,18,26},
   {0,11,18,23,26},
   {0,6,14,15,26},
   {1,8,13,15,26},
   {0,5,11,14,17,18,21,24,25},
   {0,14,18,21,25},
   {8,11,17,20,25},
   {1,8,14,20,25},
   {5,11,18,24,25},
   {0,7,11,18,25},
   {0,8,14,17,25},
   {0,11,17,24,25},
   {0,6,17,23,25},
   {0,6,13,19,25},
   {0,1,5,11,13,15,18,21,28},
   {0,5,11,18,21},
   {0,11,15,21,28},
   {0,6,14,19,21},
   {0,8,14,18,20},
   {0,7,11,17,20},
   {1,8,11,15,20},
   {0,5,13,18,28},
   {0,5,14,17,24},
   {0,6,11,17,28},
   {0,6,11,15,23},
   {1,5,11,15,28}]

def tags : List ℕ :=
  [44917272475396385670323282127315252806688,
   44917272474128696423428312512563587842049,
   44917272434832765755248788314970172424224,
   44917313973207633996090920723681151811585,
   43556143007712593168659381381658681802784,
   43556184544821048787054572115161654493185,
   43556143006444981216241554296091443201024,
   43556143006444981216241518267294457790496,
   43556143006444942568394258490915047866368,
   43556143006444942568394222462119069089793,
   43556143006444942531795882219878278496257,
   43556143006484556613053014388675016917024,
   43556143006484556611909316256106098458624,
   43556143006444942530652184088407764369440,
   43556142967149011863616358021185352499201,
   43556142967149011863580617454542573797376,
   43556142967149011863579464534137445023776,
   43556142967147773961356004504967126712320,
   43556142967147773961319147044517215993856,
   43556142967147773923540215181560086790176,
   43556142965881361263388128619689723035680,
   43556184504256229541972299404309956657152,
   43557472193877146179224174967398529499168,
   43556184504256229541972263375511897505793,
   43556142965880162008938213448231300366368,
   43556142965880162008939330340904562065409,
   43556142965880123362271473234940938682368,
   43557472193875908278144377042001184423937,
   43556142965880123361127775102405271617537,
   43556142965880123361090917643021585482752,
   43556184504254991601969871483385457672193,
   1361129508249811001196160687793005133824,
   1361129508248573061156875306418627937280,
   1361129468952642394121013211533034913793,
   1361129468951443139707991528154385612832,
   1361129468991018536519451620737959329793,
   1361129468951404454081763860021868756993,
   1361129468991018535338896028817600544768,
   1361129467684991793892819838800065724416,
   1361171006059860072513848082769624694785,
   1361129467683753892813021913402719600641,
   1361129467683753891669323781931165286432,
   43864564426998057955307178806707486721,
   42535336431174456456139674815784026113,
   42535297132806593787414925455795421184,
   42535297132767909341742849242597163040,
   43864523862140163845147042061203013632,
   42535295866355247972243235035248852993,
   42535295865155994739741115879484555265,
   43864523860940909432089329919860932609,
   42576834240024272180177738034269126657,
   42535295904731389226947482874235846657,
   1393796574948730003531140879648593629151265,
   40566057147342662256966454214657,
   1393796574948728765591064700780171277369345,
   40604433289741064637409759592449,
   1268888541448106403588525260801,
   1267689285854493098461672505345,
   1267650638007197294350395506720,
   1393796574908165184286058570908944945905665,
   1329227995823602679723095911315800065,
   1393796574908163985031608655737454277427201,
   41538374868316399996135725888176129,
   1393796574908163946383761359932276808351776]

theorem tags_eq : winners.map code = tags := by decide +kernel

def order : List J := [0,1,5,6,11,13,14,15,17,18,20,21,25,26,27]
abbrev Word := ℕ × ℕ
def word (j : J) : Word := (code ({j} : Col),code (K {j}))
def keys : List Word :=
  [(1,1372105050578952571318958869709882400),
   (32,1372065753409174349283732001838367745),
   (33554432,42878321206734665138114482748294176),
   (1073741824,1372105010964909056225164848354329601),
   (36028797018963968,42878322405989079348747030225781761),
   (36893488147419103232,1372065713796302016854285127693370401),
   (1180591620717411303424,1370808244014919055747739593870443553),
   (37778931862957161709568,1370808204400875614404892006223479840),
   (38685626227668133590597632,42878322443465742863313486700642337),
   (1237940039285380274899124224,1372105050540303543431532974829470753),
   (1267650600228229401496703205376,1372065753371697612018183963723990048),
   (40564819207303340847894502572032,1370808242777015651696089707182064641),
   (42535295865117307932921825928971026432,1372106318229590578480223323607269376),
   (1361129467683753853853498429727072845824,1372106318229590578480187004257600545),
   (43556142965880123323311949751266331066368,1372106318229589359806164157152134177)]

theorem keys_eq : order.map word = keys := by decide +kernel
theorem order_ok : ∀ i ∈ D, i ∉ B → i ∈ order := by decide +kernel

def fine (T : Col) : Prop :=
  baseFee T.card ≤ price T ∧ (otherFee T.card ≤ price T ∨ T ∈ winners)

def sweep : List Word → ℕ → ℕ → Bool
  | [], x, y =>
    let w := x % 31
    let t := 100000 / (y % 31)
    decide (w = 0 ∨ (baseFee w ≤ t ∧ (otherFee w ≤ t ∨ x ∈ tags)))
  | t :: ts, x, y =>
    if y % 31 ≤ 4 then true
    else sweep ts x y && sweep ts (x ||| t.1) (y &&& t.2)


theorem swept (T : Col) (hT : T.Nonempty) (ht : T ⊆ D)
    (l : List J) (X : Col) (hx : X ⊆ T)
    (hl : ∀ i ∈ T, i ∉ X → i ∈ l)
    (hc : sweep (l.map word) (code X) (code (K X)) = true) :
    fine T := by
  induction l generalizing X with
  | nil =>
    have he : X = T := by
      exact Subset.antisymm hx (fun i hi =>
        Classical.byContradiction fun hn => List.not_mem_nil (hl i hi hn))
    subst X
    simp only [List.map_nil,sweep,col_size,row_size,decide_eq_true_eq] at hc
    obtain ⟨hl,hr⟩ := hc.resolve_left (ne_of_gt (card_pos.mpr hT))
    refine ⟨hl,hr.imp_right ?_⟩
    intro hm
    rw [← tags_eq] at hm
    obtain ⟨Y,hy,he⟩ := List.mem_map.mp hm
    rwa [← col_inj he]
  | cons j l ih =>
    rw [List.map_cons,sweep,row_size] at hc
    split at hc
    next h =>
      have hh := (card_le_card (K_mono hx)).trans h
      have hp : 25000 ≤ price T :=
        (Nat.le_div_iff_mul_le (K_positive ht)).mpr (by omega)
      have hn : T.card < 31 := by
        have h₀ : T.card ≤ 30 := by simpa using card_le_univ T
        omega
      obtain ⟨hu,hv⟩ := upper_fee ⟨T.card,hn⟩
      exact ⟨hu.trans hp,.inl (hv.trans hp)⟩
    next _ =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨ha,hb⟩ := hc
      by_cases hj : j ∈ T
      · change sweep (l.map word) (code X ||| code ({j} : Col))
          (code (K X) &&& code (K {j})) = true at hb
        have hi : X ∪ {j} = insert j X := by ext; simp [or_comm]
        rw [code_union,hi,code_inter,← K_insert] at hb
        refine ih _ (insert_subset hj hx) ?_ hb
        intro i hi hn
        have hne : i ≠ j := fun h => hn (mem_insert.mpr (.inl h))
        exact (List.mem_cons.mp (hl i hi (fun h => hn (mem_insert_of_mem h)))).resolve_left hne
      · refine ih _ hx ?_ ha
        intro i hi hn
        exact (List.mem_cons.mp (hl i hi hn)).resolve_left (fun h => hj (h ▸ hi))


def initial (S : Col) := sweep keys (code S) (code (K S))

theorem root0 : initial ∅ = true := by decide +kernel
theorem root1 : initial {2} = true := by decide +kernel
theorem root2 : initial {4} = true := by decide +kernel
theorem root3 : initial {7} = true := by decide +kernel
theorem root4 : initial {8} = true := by decide +kernel
theorem root5 : initial {12} = true := by decide +kernel
theorem root6 : initial {19} = true := by decide +kernel
theorem root7 : initial {23} = true := by decide +kernel
theorem root8 : initial {24} = true := by decide +kernel
theorem root9 : initial {28} = true := by decide +kernel

theorem one_mark (j : J) (hj : j ∈ B) : initial {j} = true := by
  have he : j = 2 ∨ j = 4 ∨ j = 7 ∨ j = 8 ∨ j = 12 ∨ j = 19 ∨ j = 23 ∨ j = 24 ∨ j = 28 := by
    simpa [B] using hj
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9

theorem bound (j : J) (T : Col) (hT : T.Nonempty) (ht : T ⊆ D)
    (hu : ∀ i, bit B i + bit T i ≤ target j i) :
    fine T := by
  have hx : ∀ i ∈ T ∩ B, i = j := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    by_contra hn
    have hh := hu i
    simp [bit,target,ha,hb,hn,ht ha] at hh
  have hs : initial (T ∩ B) = true := by
    by_cases hn : (T ∩ B).Nonempty
    · obtain ⟨i,hi⟩ := hn
      have he : T ∩ B = {i} := Subset.antisymm
        (fun v hv => mem_singleton.mpr ((hx v hv).trans (hx i hi).symm))
        (singleton_subset_iff.mpr hi)
      rw [he]
      exact one_mark i (mem_inter.mp hi).2
    · rw [eq_empty_iff_forall_notMem.mpr (fun x h => hn ⟨x,h⟩)]
      exact root0
  refine swept T hT ht order (T ∩ B) (fun _ h => (mem_inter.mp h).1) ?_ ?_
  · intro i hi hn
    exact order_ok i (ht hi) (fun h => hn (mem_inter.mpr ⟨hi,h⟩))
  · rw [keys_eq]
    exact hs

/- Assign the remaining columns to the last two sets.  The two
   numeric masks are the current sets K, encoded with five-bit
   spacing.  This makes both intersection and cardinality cheap. -/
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

def splitTest (p m : ℕ) : List J → Col → Col → ℕ → ℕ → Bool
  | [], c, d, x, y =>
    if p + 100000/(x%31) + 100000/(y%31) ≤ 39277 then
      decide (m + money c + money d ≤ 147)
    else true
  | j :: js, c, d, x, y =>
    splitTest p m js (insert j c) d (x &&& available j) y &&
    splitTest p m js c (insert j d) x (y &&& available j)

def report (p m : ℕ) (l : List J) (a b : Col) :=
  splitTest p m l a b (code (K a)) (code (K b))

theorem bit_insert (j i : J) (X : Col) (h : j ∉ X) :
    bit (insert j X) i = bit X i + if i = j then 1 else 0 := by
  by_cases hi : i = j
  · subst i; simp [bit,h]
  · simp [bit,hi]

theorem bit_subset {X Y : Col} (h : X ⊆ Y) (i : J) : bit X i ≤ bit Y i := by
  by_cases hx : i ∈ X
  · simp [bit,hx,h hx]
  · simp [bit,hx]

theorem bit_inj {X Y : Col} (h : ∀ i, bit X i = bit Y i) : X = Y := by
  ext i
  have hh := h i
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [bit,hx,hy] at hh ⊢


theorem bit_gap {X Y : Col} {i : J} (h : bit X i < bit Y i) :
    i ∈ Y ∧ i ∉ X := by
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [bit,hx,hy] at h ⊢

theorem split_sound (p m : ℕ) (c d : Col)
    (hp : p + price c + price d ≤ 39277)
    (l : List J) (a b : Col) (hl : l.Nodup)
    (ha : a ⊆ c) (hb : b ⊆ d)
    (ht : ∀ i, bit c i + bit d i = bit a i + bit b i + if i ∈ l then 1 else 0)
    (hc : report p m l a b = true) :
    m + money c + money d ≤ 147 := by
  unfold report at hc
  induction l generalizing a b with
  | nil =>
    have he : a = c := by
      apply bit_inj
      intro i
      have hh := ht i
      simp only [List.not_mem_nil,ite_false,add_zero] at hh
      have hx := bit_subset ha i
      have hy := bit_subset hb i
      omega
    have hf : b = d := by
      apply bit_inj
      intro i
      have hh := ht i
      simp only [List.not_mem_nil,ite_false,add_zero,he] at hh
      omega
    subst a b
    unfold price at hp
    rw [splitTest,row_size,row_size,ite_eq_left hp] at hc
    exact of_decide_eq_true hc
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    have hh := ht j
    rw [ite_eq_left (List.mem_cons_self ..)] at hh
    have hd : bit a j < bit c j ∨ bit b j < bit d j := by omega
    rw [splitTest,available_ok,code_inter,code_inter,← K_insert,← K_insert] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hx,hy⟩ := hc
    rcases hd with h|h
    · obtain ⟨h₁,h₂⟩ := bit_gap h
      refine ih _ _ hn (insert_subset h₁ ha) hb ?_ hx
      intro i
      rw [bit_insert j i _ h₂,ht]
      by_cases hi : i = j
      · subst i; simp [hj,add_assoc,add_comm]
      · simp [hi]
    · obtain ⟨h₁,h₂⟩ := bit_gap h
      refine ih _ _ hn ha (insert_subset h₁ hb) ?_ hy
      intro i
      rw [bit_insert j i _ h₂,ht]
      by_cases hi : i = j
      · subst i; simp [hj,add_assoc]
      · simp [hi]


def shared (a b : Col) := (B ∩ a) ∪ (B ∩ b) ∪ (a ∩ b)
def extra (a b : Col) :=
  shared a b \ (B ∩ a ∩ b)
def rest (a b : Col) :=
  (List.finRange 30).filter fun i => decide (i ∈ D ∧ i ∉ B ∧ i ∉ a ∧ i ∉ b)

def assess (a b : Col) :=
  if code b ≤ code a ∧ (shared a b).card = 1 then
    report (price a + price b) (money a + money b) (rest a b) (shared a b) (extra a b)
  else true
def challenge (a : Col) := winners.all (assess a)

/- Cache the mask, fee and score once for each admissible set. -/
abbrev Entry := Col × ℕ × ℕ × ℕ
def entry (a : Col) : Entry := (a,code a,price a,money a)
def records : List Entry :=
  [({1,2,5,11,17,20,21,26,27},44917272475396385670323282127315252806688,16666,89),
   ({0,4,5,6,14,15,21,26,27},44917272474128696423428312512563587842049,16666,59),
   ({1,6,8,13,15,18,20,26,27},44917272434832765755248788314970172424224,16666,17),
   ({0,6,11,13,18,20,23,26,27},44917313973207633996090920723681151811585,16666,82),
   ({1,5,8,11,13,15,20,21,27},43556143007712593168659381381658681802784,16666,27),
   ({0,5,6,11,15,18,21,23,27},43556184544821048787054572115161654493185,16666,62),
   ({2,11,17,21,27},43556143006444981216241554296091443201024,10000,110),
   ({1,5,17,21,27},43556143006444981216241518267294457790496,10000,44),
   ({5,11,15,21,27},43556143006444942568394258490915047866368,10000,43),
   ({0,6,15,21,27},43556143006444942568394222462119069089793,10000,50),
   ({0,5,14,21,27},43556143006444942531795882219878278496257,10000,34),
   ({1,14,19,21,27},43556143006484556613053014388675016917024,10000,101),
   ({6,13,19,21,27},43556143006484556611909316256106098458624,10000,102),
   ({1,8,13,21,27},43556143006444942530652184088407764369440,10000,47),
   ({0,13,18,20,27},43556142967149011863616358021185352499201,10000,51),
   ({5,12,18,20,27},43556142967149011863580617454542573797376,10000,115),
   ({1,8,18,20,27},43556142967149011863579464534137445023776,10000,40),
   ({8,13,15,20,27},43556142967147773961356004504967126712320,10000,31),
   ({4,11,15,20,27},43556142967147773961319147044517215993856,10000,110),
   ({1,5,11,20,27},43556142967147773923540215181560086790176,10000,83),
   ({1,6,13,18,27},43556142965881361263388128619689723035680,10000,74),
   ({6,11,18,23,27},43556184504256229541972299404309956657152,10000,114),
   ({1,11,18,24,27},43557472193877146179224174967398529499168,10000,104),
   ({0,5,18,23,27},43556184504256229541972263375511897505793,10000,82),
   ({1,7,11,17,27},43556142965880162008938213448231300366368,10000,106),
   ({0,5,12,17,27},43556142965880162008939330340904562065409,10000,88),
   ({4,5,14,15,27},43556142965880123362271473234940938682368,10000,117),
   ({0,14,15,24,27},43557472193875908278144377042001184423937,10000,83),
   ({0,7,13,15,27},43556142965880123361127775102405271617537,10000,74),
   ({2,6,11,15,27},43556142965880123361090917643021585482752,10000,105),
   ({0,6,13,23,27},43556184504254991601969871483385457672193,10000,89),
   ({8,11,18,21,26},1361129508249811001196160687793005133824,10000,49),
   ({2,5,11,21,26},1361129508248573061156875306418627937280,10000,104),
   ({0,7,18,20,26},1361129468952642394121013211533034913793,10000,94),
   ({1,11,17,20,26},1361129468951443139707991528154385612832,10000,73),
   ({0,14,19,20,26},1361129468991018536519451620737959329793,10000,83),
   ({0,6,11,20,26},1361129468951404454081763860021868756993,10000,50),
   ({5,11,19,20,26},1361129468991018535338896028817600544768,10000,94),
   ({4,6,11,18,26},1361129467684991793892819838800065724416,10000,94),
   ({0,11,18,23,26},1361171006059860072513848082769624694785,10000,87),
   ({0,6,14,15,26},1361129467683753892813021913402719600641,10000,26),
   ({1,8,13,15,26},1361129467683753891669323781931165286432,10000,32),
   ({0,5,11,14,17,18,21,24,25},43864564426998057955307178806707486721,16666,60),
   ({0,14,18,21,25},42535336431174456456139674815784026113,10000,32),
   ({8,11,17,20,25},42535297132806593787414925455795421184,10000,30),
   ({1,8,14,20,25},42535297132767909341742849242597163040,10000,34),
   ({5,11,18,24,25},43864523862140163845147042061203013632,10000,116),
   ({0,7,11,18,25},42535295866355247972243235035248852993,10000,99),
   ({0,8,14,17,25},42535295865155994739741115879484555265,10000,5),
   ({0,11,17,24,25},43864523860940909432089329919860932609,10000,88),
   ({0,6,17,23,25},42576834240024272180177738034269126657,10000,99),
   ({0,6,13,19,25},42535295904731389226947482874235846657,10000,89),
   ({0,1,5,11,13,15,18,21,28},1393796574948730003531140879648593629151265,16666,90),
   ({0,5,11,18,21},40566057147342662256966454214657,10000,51),
   ({0,11,15,21,28},1393796574948728765591064700780171277369345,10000,97),
   ({0,6,14,19,21},40604433289741064637409759592449,10000,72),
   ({0,8,14,18,20},1268888541448106403588525260801,10000,21),
   ({0,7,11,17,20},1267689285854493098461672505345,10000,90),
   ({1,8,11,15,20},1267650638007197294350395506720,10000,44),
   ({0,5,13,18,28},1393796574908165184286058570908944945905665,10000,109),
   ({0,5,14,17,24},1329227995823602679723095911315800065,10000,100),
   ({0,6,11,17,28},1393796574908163985031608655737454277427201,10000,80),
   ({0,6,11,15,23},41538374868316399996135725888176129,10000,76),
   ({1,5,11,15,28},1393796574908163946383761359932276808351776,10000,115)]
def fixedCode : ℕ := 1393797945674574213621734609182988759467008
theorem fixedCode_eq : code B = fixedCode := by decide +kernel
def win0 := (winners.drop 0).take 8
def rec0 := (records.drop 0).take 8
theorem win0_ok : win0.map entry = rec0 := by decide +kernel

def win1 := (winners.drop 8).take 8
def rec1 := (records.drop 8).take 8
theorem win1_ok : win1.map entry = rec1 := by decide +kernel

def win2 := (winners.drop 16).take 8
def rec2 := (records.drop 16).take 8
theorem win2_ok : win2.map entry = rec2 := by decide +kernel

def win3 := (winners.drop 24).take 8
def rec3 := (records.drop 24).take 8
theorem win3_ok : win3.map entry = rec3 := by decide +kernel

def win4 := (winners.drop 32).take 8
def rec4 := (records.drop 32).take 8
theorem win4_ok : win4.map entry = rec4 := by decide +kernel

def win5 := (winners.drop 40).take 8
def rec5 := (records.drop 40).take 8
theorem win5_ok : win5.map entry = rec5 := by decide +kernel

def win6 := (winners.drop 48).take 8
def rec6 := (records.drop 48).take 8
theorem win6_ok : win6.map entry = rec6 := by decide +kernel

def win7 := (winners.drop 56).take 8
def rec7 := (records.drop 56).take 8
theorem win7_ok : win7.map entry = rec7 := by decide +kernel

theorem records_eq : winners.map entry = records := by
  have he : winners = win0 ++ win1 ++ win2 ++ win3 ++ win4 ++ win5 ++ win6 ++ win7 := by decide +kernel
  have hf : records = rec0 ++ rec1 ++ rec2 ++ rec3 ++ rec4 ++ rec5 ++ rec6 ++ rec7 := by decide +kernel
  rw [he,hf]
  simp only [List.map_append,
    win0_ok,
    win1_ok,
    win2_ok,
    win3_ok,
    win4_ok,
    win5_ok,
    win6_ok,
    win7_ok]


def common (x y : ℕ) :=
  ((fixedCode &&& x) ||| (fixedCode &&& y)) ||| (x &&& y)

theorem common_eq (a b : Col) : common (code a) (code b) = code (shared a b) := by
  simp only [common,← fixedCode_eq,code_inter,code_union,shared]

def quick (a b : Entry) :=
  if b.2.1 ≤ a.2.1 ∧ common a.2.1 b.2.1 % 31 = 1 then
    report (a.2.2.1+b.2.2.1) (a.2.2.2+b.2.2.2)
      (rest a.1 b.1) (shared a.1 b.1) (extra a.1 b.1)
  else true
def run (a : Entry) := records.all (quick a)

theorem quick_eq (a b : Col) : quick (entry a) (entry b) = assess a b := by
  simp only [entry,quick,common_eq,col_size,assess]
def pool0 := (records.drop 0).take 2
theorem pool0_ok : pool0.all run = true := by decide +kernel

def pool1 := (records.drop 2).take 2
theorem pool1_ok : pool1.all run = true := by decide +kernel

def pool2 := (records.drop 4).take 2
theorem pool2_ok : pool2.all run = true := by decide +kernel

def pool3 := (records.drop 6).take 2
theorem pool3_ok : pool3.all run = true := by decide +kernel

def pool4 := (records.drop 8).take 2
theorem pool4_ok : pool4.all run = true := by decide +kernel

def pool5 := (records.drop 10).take 2
theorem pool5_ok : pool5.all run = true := by decide +kernel

def pool6 := (records.drop 12).take 2
theorem pool6_ok : pool6.all run = true := by decide +kernel

def pool7 := (records.drop 14).take 2
theorem pool7_ok : pool7.all run = true := by decide +kernel

def pool8 := (records.drop 16).take 2
theorem pool8_ok : pool8.all run = true := by decide +kernel

def pool9 := (records.drop 18).take 2
theorem pool9_ok : pool9.all run = true := by decide +kernel

def pool10 := (records.drop 20).take 2
theorem pool10_ok : pool10.all run = true := by decide +kernel

def pool11 := (records.drop 22).take 2
theorem pool11_ok : pool11.all run = true := by decide +kernel

def pool12 := (records.drop 24).take 2
theorem pool12_ok : pool12.all run = true := by decide +kernel

def pool13 := (records.drop 26).take 2
theorem pool13_ok : pool13.all run = true := by decide +kernel

def pool14 := (records.drop 28).take 2
theorem pool14_ok : pool14.all run = true := by decide +kernel

def pool15 := (records.drop 30).take 2
theorem pool15_ok : pool15.all run = true := by decide +kernel

def pool16 := (records.drop 32).take 2
theorem pool16_ok : pool16.all run = true := by decide +kernel

def pool17 := (records.drop 34).take 2
theorem pool17_ok : pool17.all run = true := by decide +kernel

def pool18 := (records.drop 36).take 2
theorem pool18_ok : pool18.all run = true := by decide +kernel

def pool19 := (records.drop 38).take 2
theorem pool19_ok : pool19.all run = true := by decide +kernel

def pool20 := (records.drop 40).take 2
theorem pool20_ok : pool20.all run = true := by decide +kernel

def pool21 := (records.drop 42).take 2
theorem pool21_ok : pool21.all run = true := by decide +kernel

def pool22 := (records.drop 44).take 2
theorem pool22_ok : pool22.all run = true := by decide +kernel

def pool23 := (records.drop 46).take 2
theorem pool23_ok : pool23.all run = true := by decide +kernel

def pool24 := (records.drop 48).take 2
theorem pool24_ok : pool24.all run = true := by decide +kernel

def pool25 := (records.drop 50).take 2
theorem pool25_ok : pool25.all run = true := by decide +kernel

def pool26 := (records.drop 52).take 2
theorem pool26_ok : pool26.all run = true := by decide +kernel

def pool27 := (records.drop 54).take 2
theorem pool27_ok : pool27.all run = true := by decide +kernel

def pool28 := (records.drop 56).take 2
theorem pool28_ok : pool28.all run = true := by decide +kernel

def pool29 := (records.drop 58).take 2
theorem pool29_ok : pool29.all run = true := by decide +kernel

def pool30 := (records.drop 60).take 2
theorem pool30_ok : pool30.all run = true := by decide +kernel

def pool31 := (records.drop 62).take 2
theorem pool31_ok : pool31.all run = true := by decide +kernel

theorem fast_checked : records.all run = true := by
  have he : records = pool0 ++ pool1 ++ pool2 ++ pool3 ++ pool4 ++ pool5 ++ pool6 ++ pool7 ++ pool8 ++ pool9 ++ pool10 ++ pool11 ++ pool12 ++ pool13 ++ pool14 ++ pool15 ++ pool16 ++ pool17 ++ pool18 ++ pool19 ++ pool20 ++ pool21 ++ pool22 ++ pool23 ++ pool24 ++ pool25 ++ pool26 ++ pool27 ++ pool28 ++ pool29 ++ pool30 ++ pool31 := by decide +kernel
  rw [he]
  simp only [List.all_append,Bool.and_true,
    pool0_ok,
    pool1_ok,
    pool2_ok,
    pool3_ok,
    pool4_ok,
    pool5_ok,
    pool6_ok,
    pool7_ok,
    pool8_ok,
    pool9_ok,
    pool10_ok,
    pool11_ok,
    pool12_ok,
    pool13_ok,
    pool14_ok,
    pool15_ok,
    pool16_ok,
    pool17_ok,
    pool18_ok,
    pool19_ok,
    pool20_ok,
    pool21_ok,
    pool22_ok,
    pool23_ok,
    pool24_ok,
    pool25_ok,
    pool26_ok,
    pool27_ok,
    pool28_ok,
    pool29_ok,
    pool30_ok,
    pool31_ok]

theorem checked : winners.all challenge = true := by
  have he (a : Col) (ha : a ∈ winners) : entry a ∈ records := by
    rw [← records_eq]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  apply List.all_eq_true.mpr
  intro a ha
  have hh := List.all_eq_true.mp fast_checked (entry a) (he a ha)
  unfold run at hh
  unfold challenge
  apply List.all_eq_true.mpr
  intro b hb
  rw [← quick_eq]
  exact List.all_eq_true.mp hh (entry b) (he b hb)

theorem rest_ok (a b : Col) (i : J) :
    i ∈ rest a b ↔ i ∈ D ∧ i ∉ B ∧ i ∉ a ∧ i ∉ b := by
  have hh : ∀ i : J, i ∈ List.finRange 30 := by decide +kernel
  simp only [rest,List.mem_filter,hh i,decide_eq_true_eq,true_and]

theorem rest_distinct (a b : Col) : (rest a b).Nodup := by
  have hn : (List.finRange 30).Nodup := by decide +kernel
  exact hn.filter _


def fit (j : J) (a b c d : Col) :=
  ∀ i, bit B i + bit a i + bit b i + bit c i + bit d i = target j i

theorem bit_le (a : Col) (i : J) : bit a i ≤ 1 := by unfold bit; split <;> decide

theorem shares (a b : Col) (i : J) :
    (i ∈ shared a b ↔ 2 ≤ bit B i + bit a i + bit b i) ∧
    (i ∈ extra a b ↔ bit B i + bit a i + bit b i = 2) := by
  by_cases hi : i ∈ B <;> by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [shared,extra,bit,hi,ha,hb]

theorem overlap {j : J} {a b c d : Col} (h : fit j a b c d) :
    shared a b = {j} := by
  ext i
  rw [(shares a b i).1,mem_singleton]
  have hi := h i
  have hc := bit_le c i
  have hd := bit_le d i
  unfold target at hi
  by_cases he : i = j
  · rw [ite_eq_left he] at hi
    exact ⟨fun _ => he,fun _ => by omega⟩
  · rw [ite_eq_right he] at hi
    refine ⟨fun h => ?_,fun h => (he h).elim⟩
    split at hi <;> omega


theorem lower_first {j : J} {a b c d : Col} (ha : a ∈ winners) (hb : b ∈ winners)
    (h : fit j a b c d) (hj : j ∈ c) (hle : code b ≤ code a)
    (hp : price a + price b + price c + price d ≤ 39277) :
    money a + money b + money c + money d ≤ 147 := by
  have he := overlap h
  have hh' := List.all_eq_true.mp checked a ha
  unfold challenge at hh'
  have hh := List.all_eq_true.mp hh' b hb
  unfold assess at hh
  rw [ite_eq_left (And.intro hle (show (shared a b).card = 1 by rw [he,card_singleton]))] at hh
  have hs : shared a b ⊆ c := by rw [he]; exact singleton_subset_iff.mpr hj
  have hv : extra a b ⊆ d := by
    intro i hi
    have hu := (shares a b i).2.mp hi
    have hi' : i ∈ shared a b := (shares a b i).1.mpr hu.ge
    rw [he,mem_singleton] at hi'
    subst i
    have ht := h j
    by_contra hn
    simp only [target,ite_true,show bit d j = 0 by simp [bit,hn]] at ht
    have hw := bit_le c j
    omega
  refine split_sound _ _ c d hp _ _ _ (rest_distinct _ _) hs hv ?_ hh
  intro i
  have hi := h i
  by_cases hij : i = j
  · subst i
    have h₁ : bit c j = 1 := by simp [bit,hj]
    have h₂ : bit (shared a b) j = 1 := by simp [bit,he]
    have h₃ : j ∉ rest a b := by
      intro hm
      obtain ⟨_,hB,ha,hb⟩ := (rest_ok _ _ _).mp hm
      have hh : j ∈ shared a b := by rw [he]; simp
      simp [shared,hB,ha,hb] at hh
    simp only [target,ite_true] at hi
    rw [h₂,ite_eq_right h₃]
    have hd := bit_le d j
    have ht := (shares a b j).2
    by_cases hn : j ∈ extra a b
    · have hhh := ht.mp hn
      rw [show bit (extra a b) j = 1 by simp [bit,hn]]
      omega
    · have hhh := mt ht.mpr hn
      rw [show bit (extra a b) j = 0 by simp [bit,hn]]
      omega
  · have hne : i ∉ shared a b := by simp [he,hij]
    have hne' : i ∉ extra a b := fun h => hne (mem_sdiff.mp h).1
    have hz : bit (shared a b) i = 0 := by simp [bit,hne]
    have hz' : bit (extra a b) i = 0 := by simp [bit,hne']
    rw [hz,hz']
    unfold target at hi
    rw [ite_eq_right hij] at hi
    by_cases hm : i ∈ rest a b
    · obtain ⟨hd,hB,ha,hb⟩ := (rest_ok _ _ _).mp hm
      simp only [ite_eq_left hd,show bit B i = 0 by simp [bit,hB],
        show bit a i = 0 by simp [bit,ha],show bit b i = 0 by simp [bit,hb]] at hi
      rw [ite_eq_left hm]
      omega
    · rw [ite_eq_right hm]
      by_cases hd : i ∈ D
      · rw [ite_eq_left hd] at hi
        have hn : 0 < bit B i + bit a i + bit b i := by
          by_contra hn
          apply hm
          refine (rest_ok _ _ _).mpr ⟨hd,?_,?_,?_⟩
          · intro h
            have hh : bit B i = 1 := by simp [bit,h]
            omega
          · intro h
            have hh : bit a i = 1 := by simp [bit,h]
            omega
          · intro h
            have hh : bit b i = 1 := by simp [bit,h]
            omega
        omega
      · rw [ite_eq_right hd] at hi
        omega


theorem ordered {j : J} {a b c d : Col} (ha : a ∈ winners) (hb : b ∈ winners)
    (h : fit j a b c d) (hj : j ∈ c)
    (hp : price a + price b + price c + price d ≤ 39277) :
    money a + money b + money c + money d ≤ 147 := by
  rcases Nat.le_total (code b) (code a) with hba | hab
  · exact lower_first ha hb h hj hba hp
  · have hs : fit j b a c d := by
      intro i
      have hi := h i
      omega
    have hh := lower_first hb ha hs hj hab (by omega)
    omega


theorem matched {j : J} {a b c d : Col} (ha : a ∈ winners) (hb : b ∈ winners)
    (h : fit j a b c d)
    (hp : price a + price b + price c + price d ≤ 39277) :
    money a + money b + money c + money d ≤ 147 := by
  by_cases hj : j ∈ c
  · exact ordered ha hb h hj hp
  have hd : j ∈ d := by
    by_contra hn
    have hh := h j
    rw [target,ite_eq_left rfl,show bit c j = 0 by simp [bit,hj],
      show bit d j = 0 by simp [bit,hn]] at hh
    have h₀ := bit_le B j
    have h₁ := bit_le a j
    have h₂ := bit_le b j
    omega
  have hm : fit j a b d c := by
    intro i
    rw [add_right_comm _ (bit d i)]
    exact h i
  have hh := ordered ha hb hm hd (by omega)
  omega

theorem too_dear (a b c d : Col)
    (hs : a.card + b.card + c.card + d.card = 18)
    (h₁ : fine a) (h₂ : fine b) (h₃ : fine c) (h₄ : fine d)
    (hb : b ∉ winners) (hc : c ∉ winners) (hd : d ∉ winners) :
    39277 < price a + price b + price c + price d := by
  have ha := h₁.1
  have hx := h₂.2.resolve_right hb
  have hy := h₃.2.resolve_right hc
  have hz := h₄.2.resolve_right hd
  have he := three_costly ⟨a.card,by omega⟩ ⟨b.card,by omega⟩ ⟨c.card,by omega⟩
  change 39277 < baseFee a.card + otherFee b.card + otherFee c.card +
      otherFee (18 - (a.card+b.card+c.card)) at he
  rw [show 18 - (a.card+b.card+c.card) = d.card by omega] at he
  omega


theorem finish_four (j : J) (a b c d : Col) (hj : j ∈ D)
    (va : a.Nonempty ∧ a ⊆ D) (vb : b.Nonempty ∧ b ⊆ D)
    (vc : c.Nonempty ∧ c ⊆ D) (vd : d.Nonempty ∧ d ⊆ D)
    (h : fit j a b c d)
    (hp : price a + price b + price c + price d ≤ 39277) :
    money a + money b + money c + money d ≤ 147 := by
  have hh : (∑ i, (bit B i + bit a i + bit b i + bit c i + bit d i)) =
      ∑ i, target j i := sum_congr rfl (fun i _ => h i)
  simp only [sum_add_distrib,bit_sum,fixed.1,total j hj] at hh
  have hs : a.card + b.card + c.card + d.card = 18 := by omega
  have ha := bound j a va.1 va.2 (by intro i; rw [← h i]; omega)
  have hb := bound j b vb.1 vb.2 (by intro i; rw [← h i]; omega)
  have hc := bound j c vc.1 vc.2 (by intro i; rw [← h i]; omega)
  have hd := bound j d vd.1 vd.2 (by intro i; rw [← h i]; omega)
  by_cases wa : a ∈ winners
  · by_cases wb : b ∈ winners
    · have hm : fit j a b c d := by
        intro i
        have hi := h i
        omega
      have hz := matched wa wb hm (by omega)
      omega
    · by_cases wc : c ∈ winners
      · have hm : fit j a c b d := by
          intro i
          have hi := h i
          omega
        have hz := matched wa wc hm (by omega)
        omega
      · by_cases wd : d ∈ winners
        · have hm : fit j a d b c := by
            intro i
            have hi := h i
            omega
          have hz := matched wa wd hm (by omega)
          omega
        · have hz := too_dear a b c d (by omega) ha hb hc hd wb wc wd
          omega
  · by_cases wb : b ∈ winners
    · by_cases wc : c ∈ winners
      · have hm : fit j b c a d := by
          intro i
          have hi := h i
          omega
        have hz := matched wb wc hm (by omega)
        omega
      · by_cases wd : d ∈ winners
        · have hm : fit j b d a c := by
            intro i
            have hi := h i
            omega
          have hz := matched wb wd hm (by omega)
          omega
        · have hz := too_dear b a c d (by omega) hb ha hc hd wa wc wd
          omega
    · by_cases wc : c ∈ winners
      · by_cases wd : d ∈ winners
        · have hm : fit j c d a b := by
            intro i
            have hi := h i
            omega
          have hz := matched wc wd hm (by omega)
          omega
        · have hz := too_dear c a b d (by omega) hc ha hb hd wa wb wd
          omega
      · have hz := too_dear d a b c (by omega) hd ha hb hc wa wb wc
        omega


def mult (L : List Col) (j : J) := L.countP fun T => j ∈ T

theorem mult_cons (X : Col) (L : List Col) (j : J) :
    mult (X :: L) j = bit X j + mult L j := by
  by_cases h : j ∈ X <;> simp [mult,bit,h,Nat.add_comm]

theorem mult_zero (L : List Col) (j : J) (h : ∀ T ∈ L, j ∉ T) : mult L j = 0 := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    rw [mult_cons,ih (fun T ht => h T (List.mem_cons_of_mem _ ht))]
    simp [bit,h X (List.mem_cons_self ..)]

theorem peel (L : List Col) (hB : B ∈ L) :
    ∃ M : List Col, M.length + 1 = L.length ∧ (∀ X ∈ M, X ∈ L) ∧
      (∀ i, mult L i = bit B i + mult M i) ∧
      ∀ f : Col → ℕ, (L.map f).sum = f B + (M.map f).sum := by
  induction L with
  | nil => simp at hB
  | cons x l ih =>
    rcases List.mem_cons.mp hB with he | h
    · subst x
      exact ⟨l,rfl,fun _ ht => List.mem_cons_of_mem _ ht,mult_cons _ _,fun _ => by simp⟩
    · obtain ⟨M,hM,hsub,hm,hf⟩ := ih h
      refine ⟨x :: M,?_,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · intro X hX
        exact List.mem_cons.mpr ((List.mem_cons.mp hX).imp_right (hsub X))
      · intro i
        rw [mult_cons,mult_cons,hm,add_left_comm]
      · intro f
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,hf,add_left_comm]

theorem four (L : List Col) (hl : L.length = 4) :
    ∃ a b c d, L = [a,b,c,d] := by
  cases L with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        cases l with
        | nil => simp at hl
        | cons d l =>
          have he : l = [] := by simpa using hl
          subst l
          exact ⟨a,b,c,d,rfl⟩


theorem finish (L : List Col) (hl : L.length = 5) (hB : B ∈ L)
    (hv : ∀ X ∈ L, X.Nonempty ∧ X ⊆ D)
    (j : J) (hj : j ∈ D) (hm : mult L j = 4) (hn : ∀ i ∈ D, i ≠ j → mult L i = 1)
    (hp : (L.map price).sum ≤ 55943) : (L.map money).sum ≤ 147 := by
  obtain ⟨M,hlen,hsub,hcount,hsum⟩ := peel L hB
  obtain ⟨a,b,c,d,he⟩ := four M (by omega)
  subst M
  have ha := hv a (hsub a (by simp))
  have hb := hv b (hsub b (by simp))
  have hc := hv c (hsub c (by simp))
  have hd := hv d (hsub d (by simp))
  have h : fit j a b c d := by
    intro i
    have hc := hcount i
    simp only [mult_cons,show mult [] i = 0 from rfl,add_zero] at hc
    have ht : mult L i = target j i := by
      by_cases he : i = j
      · subst i; simp [target,hm]
      · by_cases hi : i ∈ D
        · simp [target,he,hi,hn i hi he]
        · have hz := mult_zero L i (fun T hT hh => hi ((hv T hT).2 hh))
          simp [target,he,hi,hz]
    omega
  rw [hsum price,fixed.2.1] at hp
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp
  have hz := finish_four j a b c d hj ha hb hc hd h (by omega)
  rw [hsum money,fixed.2.2]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega

theorem solution :
    let R : List ℕ := [0x0,0x40300008110000000603207,0x3004667068800902400082000,0x300473065f502600060050700,0x7c09567004600860001400,0x41200010390100000203080,0x30000032000103407600003,0x8070133560007605070078000,0x0,0xa03302b010214004166002920,0x60231672080214015000b0610,0x31310030030002000304004,0x500a050727204000ab0065000,0x60000030060305013000028,0x600020000006000803284,0x100060003004a05040,0x6002233510600600431050700,0x62500001000000006002066,0x40000070060001000700076,0x5010270351204304500005500,0x80000063000000204326020,0x2000300080005007001008,0x4000102313803002500010000,0x5738a8306080034000b0200,0x1058058601800a0504000b300,0x400003330c0006004500000,0x10100020120000000007088,0x310000000004002600014,0x5014300000408607780082900,0x36111435200575060740]
    let z (i : Fin 25) (j : Fin 30) := (([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : List ℕ).getD i.val 0).testBit j.val = false
    let C := Finset (Fin 30)
    let D := Finset.univ.filter (z 23)
    let B : C := {2,4,7,8,12,19,23,24,28}
    let K (T : C) := (Finset.univ.filter fun i => ∀ j ∈ T, z i j).erase 10
    let m (L : List C) (j : Fin 30) := L.countP fun T => j ∈ T
    let f (L : List C) := (L.map fun T => 100000/(K T).card).sum
    ∀ L : List C, (L.length = 5 ∧ B ∈ L ∧ (∀ T ∈ L, T.Nonempty ∧ T ⊆ D)) →
      (∃ j ∈ D, m L j = 4 ∧ ∀ k ∈ D, k ≠ j → m L k = 1) → f L ≤ 55943 →
      (L.map fun T => ∑ j ∈ T, ∑ i ∈ K T, Nat.mod (Nat.shiftRight (R.getD j.val 0) (4*i.val)) 16).sum ≤ 147 := by
  intro R₀ z₀ C₀ D₀ B₀ K₀ m₀ f₀ L hL he hp
  obtain ⟨j,hj,hm,hn⟩ := he
  exact finish L hL.1 hL.2.1 hL.2.2 j hj hm hn hp

end Repeated

set_option maxHeartbeats 3200000 in
theorem OG.Sab8279f918f93dd3d19e048abe8a7259 : let R : List ℕ := [0x0,0x40300008110000000603207,0x3004667068800902400082000,0x300473065f502600060050700,0x7c09567004600860001400,0x41200010390100000203080,0x30000032000103407600003,0x8070133560007605070078000,0x0,0xa03302b010214004166002920,0x60231672080214015000b0610,0x31310030030002000304004,0x500a050727204000ab0065000,0x60000030060305013000028,0x600020000006000803284,0x100060003004a05040,0x6002233510600600431050700,0x62500001000000006002066,0x40000070060001000700076,0x5010270351204304500005500,0x80000063000000204326020,0x2000300080005007001008,0x4000102313803002500010000,0x5738a8306080034000b0200,0x1058058601800a0504000b300,0x400003330c0006004500000,0x10100020120000000007088,0x310000000004002600014,0x5014300000408607780082900,0x36111435200575060740]
let z (i : Fin 25) (j : Fin 30) := (([34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : List ℕ).getD i.val 0).testBit j.val = false
let C := Finset (Fin 30)
let D := Finset.univ.filter (z 23)
let B : C := {2,4,7,8,12,19,23,24,28}
let K (T : C) := (Finset.univ.filter fun i => ∀ j ∈ T, z i j).erase 10
let m (L : List C) (j : Fin 30) := L.countP fun T => j ∈ T
let f (L : List C) := (L.map fun T => 100000/(K T).card).sum
∀ L : List C, (L.length = 5 ∧ B ∈ L ∧ (∀ T ∈ L, T.Nonempty ∧ T ⊆ D)) →
  (∃ j ∈ D, m L j = 4 ∧ ∀ k ∈ D, k ≠ j → m L k = 1) → f L ≤ 55943 →
  (L.map fun T => ∑ j ∈ T, ∑ i ∈ K T, Nat.mod (Nat.shiftRight (R.getD j.val 0) (4*i.val)) 16).sum ≤ 147 := by
  exact Repeated.solution
