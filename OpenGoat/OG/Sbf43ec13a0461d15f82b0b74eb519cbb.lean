import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Enumerate closed rectangles by splitting on their row supports. An
overestimate of remaining gain is carried at each node, packed as 30
ten-bit counters. The branch is eliminated if their sum is below 48.
This certificate counts all qualifying row sets, even before imposing
closedness. The column constraints are tested from their exact masks.
-/

namespace Gains

open Finset

abbrev Word := ℕ × ℕ

def hole : ℕ := 2037035976334486086268445688409378161051468393665936250636140448117650186297571060458979327
def startVal : ℕ := 35830623024340239209918737924988900538958540787684360381885609559721461807520096586844180
def startMask : ℕ := 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375
def keys : List Word :=
  [(1991237513521637558250556413253297725342228409015106986332804284412084416418334296245249, 2037035976332635222090319210758123573025099662422454447018458784190293471461721630783307775),
   (1991237513521635791405176631534095783094625359581620280970611683048015121864641582466049, 2037035976332633414607495694059379986105801742851997547432935752994850583133293984587186175),
   (1991237511670773380124078761997141956035191361232563909108780458491964080402621081322497, 2037035974439201167866932573523076221024000762540912879018282410274010367717647011917332479),
   (1991237511670771615002450570312022595030224826826570684836775120199000620522689214284801, 2037035974439199362147506933429199114715919997843581810588020949200308748260476711937769471),
   (1991235616385856743732592068988828609265360861852719814073219746712602371382160892362753, 2037034035562731448838441686575571667278464161675332369796903802123723339389716238611514367),
   (1991235616385854978610963877302139972825089010112462352504090756591552744673779304629249, 2037034035562729643119016046480089192200066057345048986611684845229889571267041874360139775),
   (1991235616385856745458027010181910702422468233811629296675075287250622575512964352181249, 2037034035562731450603561631416094648578185003189296770498602020094118008215528178005835775),
   (1989294844631221078850218426869023472699940647205662993768479606737922224747247328822272, 2035048626057739163663773450687011012572039282091393242625154638929625549382199663109602304),
   (1989294844631221080575655011959724842805559974375226382721359275555265325183960321360897, 2035048626057739165428895077234798514190087853785856589523950540129767541128957054476615679),
   (1989294844631221080575653368060537822920202290645904000773321796704634002844833704576001, 2035048626057739165428893395525930192847366943330759792791108199265571698376030525505667071),
   (1989294844631221080573970016899967504572923000114054272362957347294165243591237773034497, 2035048626057739165427171327288666757178100229116677520627305367518662157659601887538708479),
   (1944567884298474177980704501873462271867310648332589408100574953483249379957665694720, 1989292945637339084074260705416551904120258793244238964486889414144477581462337730116608),
   (1944567884300241025045481277697258372071973721425935302372112816236373759492701028353, 1989292945639146568621527347084295314629629117018731814326672647740923821726678876423167),
   (1944567884300239299608896188563629709642277259607151815595659419721687275916548375553, 1989292945639144803499900800900593192964049636578116307354360823106399549028274712608767),
   (1989294844629410060608820581322693273070302285777452225714440715556247086976499290473472, 2037035976332635222092042960704256899311021635935027279561736129392769205641111897609600000),
   (1989294844629410060608818937425073996121790331960593562449969144762357784128177148264449, 2037035976332635222092041278996992378992693907180380867042181712470620448827278346129769471),
   (1989294842778545884206092876201431531128428379877606337818140392915210711887798442394624, 2037035974439201169632052518365206137304484630199484936243820899330988993925370930024938496),
   (1989294842778545884204409525039290406348340655749400952704610217964868143719725026770945, 2037035974439201169630330450126335766654454888416330827272679530356788546689431825841914879),
   (1991237511668964128729745694838278358072284639793801700653375177508052198008759044277249, 2037035974439201169632054200072470659150822549869195047678364295986788050491396397820018687),
   (1989292947493629247814607827089168185871804515589282350182251620735047549010736706487297, 2037034035562731450603563313123360735106958417032529496892306685390682078302136774191742975),
   (1989294844629410060608820582931199058771022116241003224543996667079766655325399550001153, 2035048626057737357944347810591528535965630988274682206618470079818651940326319635175572479),
   (1944567882490987905274185130511480863874755825353071810580379469710259580321849672705, 1989292945639146568619845641425143766619238569472100372185217593564247479105147739570175),
   (1898992072743379939659229144338579601943857653867928721858305733713900317674832897, 1989292945639146566897777402556339327035186151073559546945738425494024984178104809291775),
   (1897137590064190230816455284572763695626609326437425979675237197667422525087285249, 2037035976332635220326921334156466262208593030305800342726180225135468649131645116006531071),
   (0, 2037034035562731450601839563175622043114207767644595305149363240349996972524327896166169600)]


def run : List Word → ℕ → ℕ → ℕ
  | [], v, y => if v % 1023 ≤ 47 then 0 else if y &&& hole = y then 1 else 0
  | w :: ws, v, y =>
    if v % 1023 ≤ 47 then 0
    else run ws (v - (w.1 &&& y)) y + run ws (v &&& w.2) (y &&& w.2)

def route (back : List Word) : List Word → ℕ → ℕ → ℕ → ℕ
  | [], _, v, y => run back v y
  | w :: ws, m, v, y =>
    if v % 1023 ≤ 47 then 0
    else if m % 2 = 0 then route back ws (m/2) (v - (w.1 &&& y)) y
    else route back ws (m/2) (v &&& w.2) (y &&& w.2)

def combine : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | n+1, f => combine n (fun k => f (2*k)) + combine n (fun k => f (2*k+1))


def results : List ℕ :=
  [2, 5, 6, 2, 3, 3, 3, 2, 5, 1, 2, 2, 4, 1, 3, 0,
   4, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0,
   2, 1, 2, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0,
   5, 2, 2, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0,
   3, 0, 0, 1, 3, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0,
   1, 2, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0,
   2, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def lookup (m : ℕ) := results.getD m 0

def verify (m : ℕ) := decide
  (route (keys.drop 7) (keys.take 7) m startVal startMask = lookup m)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192


theorem combine_zero (n : ℕ) (f : ℕ → ℕ) (h : ∀ m < 2 ^ n, f m = 0) :
    combine n f = 0 := by
  induction n generalizing f with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [combine]
    have h₀ := ih (fun k => f (2*k)) (fun k hk => h _ (by rw [Nat.pow_succ]; omega))
    have h₁ := ih (fun k => f (2*k+1)) (fun k hk => h _ (by rw [Nat.pow_succ]; omega))
    rw [h₀,h₁]

theorem gather (front back : List Word) (v y : ℕ) (f : ℕ → ℕ)
    (h : ∀ m < 2 ^ front.length, route back front m v y = f m) :
    run (front ++ back) v y = combine front.length f := by
  induction front generalizing v y f with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append, run]
    split
    next hc =>
      symm
      apply combine_zero
      intro m hm
      rw [← h m hm, route, ite_eq_left hc]
    next hc =>
      rw [List.length_cons, combine]
      apply congrArg₂ Nat.add
      · apply ih
        intro m hm
        have h' := h (2*m) (by rw [List.length_cons,Nat.pow_succ]; omega)
        rw [route, ite_eq_right hc, ite_eq_left (by omega : 2*m%2=0),
          show 2*m/2=m by omega] at h'
        exact h'
      · apply ih
        intro m hm
        have h' := h (2*m+1) (by rw [List.length_cons,Nat.pow_succ]; omega)
        rw [route, ite_eq_right hc, ite_eq_right (by omega : ¬ (2*m+1)%2=0),
          show (2*m+1)/2=m by omega] at h'
        exact h'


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

def A : Row := {0, 1, 5, 6, 13, 23}
def E : Col := {2, 4, 7, 8, 12, 19, 23, 24, 28}
def B : Row := {3,10}
def C : Row := {9,10,16,22}

def H : Finset (P × J) :=
  (univ.filter fun e => free e.1 e.2 ∧ e.1 ≠ 10) \
    (A.product E ∪ B.product (cols B) ∪ C.product (cols C))


def residual : List ℕ := [744974922,743892521,1035857787,138938369,1022868975,710265962,708030025,997718971,989820791,963300359,0,931098109,922673115,644197923,937163631,796835710,746182677,803993083,802680791,801071023,519827390,535289725,492510227,238479459,528349135]
def live (p : P) (j : J) : Bool := (residual.getD p.val 0).testBit j.val

theorem live_table : ∀ (p : P) (j : J), live p j = true ↔
    (free p j ∧ p ≠ 10) ∧ ¬
    ((p ∈ A ∧ j ∈ E ∨ p ∈ B ∧ j ∈ cols B) ∨ p ∈ C ∧ j ∈ cols C) := by
  decide +kernel

theorem in_product {p : P} {j : J} {X : Row} {Y : Col} :
    (p,j) ∈ X.product Y ↔ p ∈ X ∧ j ∈ Y := mem_product

theorem live_iff (p : P) (j : J) : live p j = true ↔ (p,j) ∈ H := by
  simp only [H, mem_sdiff, mem_filter, mem_univ, true_and, mem_union, in_product]
  exact live_table p j

def hits (X : Row) (D : Col) : ℕ := ∑ p ∈ X, ∑ j ∈ D, if live p j then 1 else 0

theorem hits_eq (X : Row) (D : Col) : (H ∩ X.product D).card = hits X D := by
  have hh : H ∩ X.product D = (X ×ˢ D).filter (fun e => e ∈ H) := by
    ext e
    simp [and_comm]
  calc
    _ = ∑ _ ∈ (X ×ˢ D).filter (fun e => e ∈ H), (1 : ℕ) := by rw [hh]; simp
    _ = _ := by
      rw [sum_filter, sum_product]
      simp only [hits, live_iff]


def wt (p : P) (j : J) : ℕ := if j = 8 then 0 else if live p j then 1 else 0

def score (S : Row) (D : Col) := ∑ j ∈ D, ∑ p ∈ S, wt p j

def order : List P := [2,4,7,8,11,12,14,15,17,18,19,20,21,24,0,1,5,6,9,13,16,22,23,3,10]

def indices : List J := List.finRange 30

def put (f : J → ℕ) : List J → ℕ
  | [] => 0
  | j :: js => f j + 1024 * put f js

def pack (f : J → ℕ) := put f indices
def shade (D : Col) (j : J) : ℕ := if j ∈ D then 1023 else 0
def mask (D : Col) := pack (shade D)
def cut (D : Col) (f : J → ℕ) (j : J) : ℕ := if j ∈ D then f j else 0
def sums (S : Row) (j : J) : ℕ := ∑ p ∈ S, wt p j
def value (S : Row) (D : Col) := pack (cut D (sums S))
def freeCols (p : P) : Col := univ.filter (fun j => free p j)
def word (p : P) : Word := (pack (wt p), mask (freeCols p))




theorem order_ok : order.Nodup := by decide +kernel

theorem indices_ok : indices.Nodup := by decide +kernel

theorem indices_all : indices.toFinset = univ := by decide +kernel

theorem words_ok : order.map word = keys := by decide +kernel

theorem mask_ok : mask univ = startMask := by decide +kernel

theorem total : score univ univ = 462 := by decide +kernel

theorem value_ok : value univ univ = startVal := by decide +kernel


theorem full_order : order.toFinset = univ := by decide +kernel

theorem hole_ok : mask (univ.erase 8) = hole := by decide +kernel



theorem low_bit (a b k : ℕ) (ha : a < 1024) (hk : k < 10) :
    (a + 1024*b).testBit k = a.testBit k := by
  have hm : (a + 1024*b) % 2^10 = a := by
    change (a + 1024*b) % 1024 = a
    omega
  have h := Nat.testBit_mod_two_pow (a + 1024*b) 10 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < 1024) (hk : 10 ≤ k) :
    (a + 1024*b).testBit k = b.testBit (k-10) := by
  have hm : (a + 1024*b) >>> 10 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + 1024*b) / 1024 = b
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-10)) hm
  simpa [Nat.testBit_shiftRight, show 10+(k-10)=k by omega,
    show k-10+10=k by omega] using h

theorem and_digit (a x y : ℕ) (c : Prop) [Decidable c] (ha : a < 1024) :
    (a + 1024*x) &&& ((if c then 1023 else 0) + 1024*y) =
    (if c then a else 0) + 1024*(x &&& y) := by
  have hc : (if c then 1023 else 0 : ℕ) < 1024 := by split <;> decide
  have hd : (if c then a else 0) < 1024 := by split <;> omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 10
  · rw [low_bit _ _ _ ha hk, low_bit _ _ _ hc hk, low_bit _ _ _ hd hk]
    have hall : ∀ i : Fin 10, (1023 : ℕ).testBit i.val = true := by decide +kernel
    have h : (1023 : ℕ).testBit k = true := hall ⟨k,hk⟩
    by_cases h' : c <;> simp [h', h]
  · have hl : 10 ≤ k := by omega
    rw [high_bit _ _ _ ha hl, high_bit _ _ _ hc hl, high_bit _ _ _ hd hl,
      Nat.testBit_and]


theorem and_pack (f : J → ℕ) (D : Col) (hf : ∀ j, f j < 1024) :
    pack f &&& mask D = pack (cut D f) := by
  unfold pack mask pack
  induction indices with
  | nil => simp [put]
  | cons j js ih =>
    rw [put, put, put]
    simp only [shade, cut] at ih ⊢
    rw [and_digit _ _ _ _ (hf j), ih]

theorem pack_add (f g : J → ℕ) :
    pack (fun j => f j + g j) = pack f + pack g := by
  unfold pack
  induction indices with
  | nil => rfl
  | cons j js ih =>
    rw [put, put, put, ih]
    omega

theorem put_mod (f : J → ℕ) (l : List J) (hl : l.Nodup) :
    put f l % 1023 = (∑ j ∈ l.toFinset, f j) % 1023 := by
  induction l with
  | nil => simp [put]
  | cons j js ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hl
    have hh := ih hs
    rw [put, List.toFinset_cons, sum_insert (by simpa using hj)]
    have he : (f j + 1024 * put f js) % 1023 =
        (f j + put f js) % 1023 := by omega
    rw [he, Nat.add_mod, hh, ← Nat.add_mod]


theorem mono {S U : Row} {D E : Col} (h : S ⊆ U) (k : D ⊆ E) :
    score S D ≤ score U E := by
  unfold score
  refine le_trans (sum_le_sum (g := fun j => ∑ p ∈ U, wt p j) ?_) ?_
  · intro j _
    exact sum_le_sum_of_subset_of_nonneg h (by intros; omega)
  · exact sum_le_sum_of_subset_of_nonneg k (by intros; omega)

theorem score_bound (S : Row) (D : Col) : score S D < 1023 :=
  lt_of_le_of_lt (mono (subset_univ S) (subset_univ D)) (by rw [total]; decide)

theorem weight_bound (p : P) (j : J) : wt p j < 1024 := by
  have h := score_bound {p} {j}
  simpa [score] using Nat.lt_succ_of_lt h

theorem col_bound (S : Row) (D : Col) (j : J) : cut D (sums S) j < 1024 := by
  have h := score_bound S {j}
  unfold cut
  split
  · simpa [score, sums] using Nat.lt_succ_of_lt h
  · decide

theorem read_value (S : Row) (D : Col) : value S D % 1023 = score S D := by
  rw [value, pack, put_mod _ _ indices_ok, indices_all]
  have hD : univ.filter (fun j => j ∈ D) = D := by ext; simp
  simp only [cut, ← sum_filter, hD]
  exact Nat.mod_eq_of_lt (score_bound S D)


theorem erase_value (S : Row) (D : Col) (p : P) (hp : p ∈ S) :
    value S D - ((word p).1 &&& mask D) = value (S.erase p) D := by
  have he : cut D (sums S) =
      fun j => cut D (sums (S.erase p)) j + cut D (wt p) j := by
    funext j
    by_cases hj : j ∈ D
    · simp only [cut, hj, ite_true, sums]
      exact (sum_erase_add _ (fun q => wt q j) hp).symm
    · simp [cut, hj]
  change pack (cut D (sums S)) - (pack (wt p) &&& mask D) = pack (cut D (sums (S.erase p)))
  rw [and_pack _ _ (weight_bound p), he, pack_add, Nat.add_sub_cancel]

theorem restrict_value (S : Row) (D : Col) (p : P) :
    value S D &&& (word p).2 = value S (D ∩ freeCols p) := by
  change pack (cut D (sums S)) &&& mask (freeCols p) = pack (cut (D ∩ freeCols p) (sums S))
  rw [and_pack _ _ (col_bound S D)]
  congr 1
  funext j
  by_cases hj : j ∈ freeCols p <;> simp [cut, hj]

theorem restrict_mask (D : Col) (p : P) :
    mask D &&& (word p).2 = mask (D ∩ freeCols p) := by
  have h : ∀ j, shade D j < 1024 := by
    intro j
    unfold shade
    split <;> decide
  change pack (shade D) &&& mask (freeCols p) = pack (shade (D ∩ freeCols p))
  rw [and_pack _ _ h]
  congr 1
  funext j
  by_cases hj : j ∈ freeCols p <;> simp [cut, shade, hj]


theorem decode (D E : Col) (l : List J)
    (h : put (shade D) l = put (shade E) l) :
    ∀ j ∈ l, j ∈ D ↔ j ∈ E := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [put, put] at h
    have hh : shade D j = shade E j ∧ put (shade D) l = put (shade E) l := by
      have hd : shade D j < 1024 := by unfold shade; split <;> decide
      have he : shade E j < 1024 := by unfold shade; split <;> decide
      omega
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · have h' := hh.1
      unfold shade at h'
      split at h' <;> split at h' <;> first | omega | simp_all
    · exact ih hh.2 k hk

theorem mask_unique {D E : Col} (h : mask D = mask E) : D = E := by
  ext j
  apply decode D E indices h j
  exact List.mem_toFinset.mp (by rw [indices_all]; exact mem_univ _)

theorem submask (D E : Col) :
    mask D &&& mask E = mask D ↔ D ⊆ E := by
  have he : mask D &&& mask E = mask (D ∩ E) := by
    have h : ∀ j, shade D j < 1024 := by
      intro j
      unfold shade
      split <;> decide
    change pack (shade D) &&& mask E = pack (shade (D ∩ E))
    rw [and_pack _ _ h]
    congr 1
    funext j
    by_cases hj : j ∈ E <;> simp [shade, cut, hj]
  rw [he]
  exact ⟨fun h => inter_eq_left.mp (mask_unique h),
    fun h => congrArg mask (inter_eq_left.mpr h)⟩


theorem hole_test (D : Col) : mask D &&& hole = mask D ↔ 8 ∉ D := by
  rw [← hole_ok, submask]
  exact ⟨fun h hp => (mem_erase.mp (h hp)).1 rfl,
    fun h j hj => mem_erase.mpr ⟨fun he => h (he ▸ hj), mem_univ _⟩⟩

def rows (L U : Row) : Finset Row :=
  U.powerset.filter (fun X => L ⊆ X ∧ 8 ∉ cols X ∧ 47 < score X (cols X))

theorem mem_rows (L U X : Row) : X ∈ rows L U ↔
    X ⊆ U ∧ L ⊆ X ∧ 8 ∉ cols X ∧ 47 < score X (cols X) := by
  simp [rows]

theorem split_card (L U : Row) (p : P) :
    (rows L U).card = (rows L (U.erase p)).card + (rows (insert p L) U).card := by
  have he : rows L U = rows L (U.erase p) ∪ rows (insert p L) U := by
    ext X
    rw [mem_union,mem_rows,mem_rows,mem_rows]
    constructor
    · rintro ⟨hu,hl,hc⟩
      by_cases hp : p ∈ X
      · exact .inr ⟨hu,insert_subset hp hl,hc⟩
      · exact .inl ⟨fun q hq => mem_erase.mpr ⟨fun h => hp (h ▸ hq),hu hq⟩,hl,hc⟩
    · rintro (⟨hu,hl,hc⟩|⟨hu,hl,hc⟩)
      · exact ⟨fun _ hq => (mem_erase.mp (hu hq)).2,hl,hc⟩
      · exact ⟨hu,fun _ hq => hl (mem_insert_of_mem hq),hc⟩
  have hd : Disjoint (rows L (U.erase p)) (rows (insert p L) U) := by
    refine disjoint_left.mpr ?_
    intro X hx hy
    exact (mem_erase.mp (((mem_rows ..).mp hx).1
      (((mem_rows ..).mp hy).2.1 (mem_insert_self ..)))).1 rfl
  rw [he, card_union_of_disjoint hd]

theorem cols_mono {X Y : Row} (h : X ⊆ Y) : cols Y ⊆ cols X := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,fun p hp => (mem_filter.mp hj).2 p (h hp)⟩

theorem cols_insert (L : Row) (p : P) : cols (insert p L) = cols L ∩ freeCols p := by
  ext j
  simp [cols, freeCols, and_comm]


theorem prune (L U : Row) (h : score U (cols L) ≤ 47) : (rows L U).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro X hx
  obtain ⟨hu,hl,_,hg⟩ := (mem_rows ..).mp hx
  exact Nat.not_lt_of_ge ((mono hu (cols_mono hl)).trans h) hg

theorem leaf (L : Row) :
    run [] (value L (cols L)) (mask (cols L)) = (rows L L).card := by
  rw [run, read_value]
  split
  next h => exact (prune L L h).symm
  next h =>
    split
    next ht =>
      have he : rows L L = {L} := by
        ext X
        rw [mem_rows, mem_singleton]
        constructor
        · exact fun ⟨hu,hl,_⟩ => Subset.antisymm hu hl
        · rintro rfl
          exact ⟨Subset.rfl,Subset.rfl,(hole_test _).mp ht, by omega⟩
      rw [he,card_singleton]
    next ht =>
      symm
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hu,hl,hc,_⟩ := (mem_rows ..).mp hx
      have he := Subset.antisymm hu hl
      subst X
      exact ht ((hole_test _).mpr hc)


theorem sound (l : List P) (L U : Row) (hs : L ⊆ U) (hn : l.Nodup)
    (hl : ∀ q : P, q ∈ l ↔ q ∈ U ∧ q ∉ L) :
    run (l.map word) (value U (cols L)) (mask (cols L)) = (rows L U).card := by
  induction l generalizing L U with
  | nil =>
    have he : U = L := Subset.antisymm (by
      intro q hq
      by_contra ht
      exact List.not_mem_nil ((hl q).mpr ⟨hq,ht⟩)) hs
    subst U
    exact leaf L
  | cons p l ih =>
    obtain ⟨hp,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hu,hh⟩ := (hl p).mp (List.mem_cons_self ..)
    have hq (q : P) : q ∈ l ↔ q ≠ p ∧ q ∈ U ∧ q ∉ L := by
      constructor
      · intro h
        exact ⟨fun h' => hp (h' ▸ h),(hl q).mp (List.mem_cons_of_mem _ h)⟩
      · rintro ⟨hne,h⟩
        exact (List.mem_cons.mp ((hl q).mpr h)).resolve_left hne
    rw [List.map_cons, run, read_value]
    split
    next h => exact (prune L U h).symm
    next _ =>
      rw [erase_value _ _ _ hu, restrict_value, restrict_mask, ← cols_insert,
        split_card L U p]
      apply congrArg₂ Nat.add
      · have hs' : L ⊆ U.erase p := by
          intro q h
          exact mem_erase.mpr ⟨fun he => hh (he ▸ h),hs h⟩
        apply ih _ _ hs' hn'
        intro q
        rw [hq,mem_erase,and_assoc]
      · apply ih _ _ (insert_subset hu hs) hn'
        intro q
        rw [hq,mem_insert]
        constructor
        · exact fun ⟨hne,hu,hl⟩ => ⟨hu,fun h => hl (h.resolve_left hne)⟩
        · exact fun ⟨hu,hl⟩ =>
            ⟨fun h => hl (.inl h),hu,fun h => hl (.inr h)⟩


def group0 : List ℕ := [0]
theorem group0_ok : group0.all verify = true := by decide +kernel

def group1 : List ℕ := [1]
theorem group1_ok : group1.all verify = true := by decide +kernel

def group2 : List ℕ := [2,3]
theorem group2_ok : group2.all verify = true := by decide +kernel

def group3 : List ℕ := [4,5]
theorem group3_ok : group3.all verify = true := by decide +kernel

def group4 : List ℕ := [6,7]
theorem group4_ok : group4.all verify = true := by decide +kernel

def group5 : List ℕ := [8,9]
theorem group5_ok : group5.all verify = true := by decide +kernel

def group6 : List ℕ := [10,11,12]
theorem group6_ok : group6.all verify = true := by decide +kernel

def group7 : List ℕ := [13,14,15,16]
theorem group7_ok : group7.all verify = true := by decide +kernel

def group8 : List ℕ := [17,18,19,20,21,22]
theorem group8_ok : group8.all verify = true := by decide +kernel

def group9 : List ℕ := [23,24,25,26,27,28,29,30,31]
theorem group9_ok : group9.all verify = true := by decide +kernel

def group10 : List ℕ := [32,33,34]
theorem group10_ok : group10.all verify = true := by decide +kernel

def group11 : List ℕ := [35,36,37,38,39,40,41]
theorem group11_ok : group11.all verify = true := by decide +kernel

def group12 : List ℕ := [42,43,44,45,46,47,48,49,50]
theorem group12_ok : group12.all verify = true := by decide +kernel

def group13 : List ℕ := [51,52,53,54,55,56,57,58,59,60,61,62,63]
theorem group13_ok : group13.all verify = true := by decide +kernel

def group14 : List ℕ := [64,65,66,67]
theorem group14_ok : group14.all verify = true := by decide +kernel

def group15 : List ℕ := [68,69,70,71,72,73,74,75]
theorem group15_ok : group15.all verify = true := by decide +kernel

def group16 : List ℕ := [76,77,78,79,80,81,82,83]
theorem group16_ok : group16.all verify = true := by decide +kernel

def group17 : List ℕ := [84,85,86,87,88,89,90,91,92,93,94,95]
theorem group17_ok : group17.all verify = true := by decide +kernel

def group18 : List ℕ := [96,97,98,99,100,101,102]
theorem group18_ok : group18.all verify = true := by decide +kernel

def group19 : List ℕ := [103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
theorem group19_ok : group19.all verify = true := by decide +kernel

def groups := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19

theorem groups_ok : groups.all verify = true := by
  simp only [groups, List.all_append, Bool.and_true, group0_ok,
    group1_ok,
    group2_ok,
    group3_ok,
    group4_ok,
    group5_ok,
    group6_ok,
    group7_ok,
    group8_ok,
    group9_ok,
    group10_ok,
    group11_ok,
    group12_ok,
    group13_ok,
    group14_ok,
    group15_ok,
    group16_ok,
    group17_ok,
    group18_ok,
    group19_ok]

theorem groups_full : ∀ i : Fin 128, i.val ∈ groups := by decide +kernel

theorem certificate : run keys startVal startMask = 101 := by
  have h : ∀ m < 2 ^ (keys.take 7).length,
      route (keys.drop 7) (keys.take 7) m startVal startMask = lookup m := by
    intro m hm
    have hm' : m < 128 := hm
    exact of_decide_eq_true ((List.all_eq_true.mp groups_ok) m (groups_full ⟨m, hm'⟩))
  have hc := gather _ _ _ _ _ h
  rw [List.take_append_drop] at hc
  rw [hc]
  decide +kernel


theorem counted : (rows ∅ univ).card = 101 := by
  have hh : ∀ q : P, q ∈ order ↔ q ∈ (univ : Row) ∧ q ∉ (∅ : Row) := by
    intro q
    rw [← List.mem_toFinset, full_order]
    simp
  have hc := sound _ _ _ (empty_subset _) order_ok hh
  have h0 : cols ∅ = univ := by ext; simp [cols]
  rw [h0,words_ok,value_ok,mask_ok,certificate] at hc
  exact hc.symm

theorem score_eq (X : Row) (D : Col) (h : 8 ∉ D) :
    score X D = (H ∩ X.product D).card := by
  rw [hits_eq,score,hits,sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro j hj
  have he : j ≠ 8 := fun h' => h (h' ▸ hj)
  simp [wt, he]

theorem solution :
    let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
    let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
    let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
    let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
    let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
    let gain := fun u => (rem ∩ rect u).card
    ∃ K : Finset (Finset (Fin 30)), K.card ≤ 101 ∧
      ∀ u, (∀ i, (∀ j ∈ cols u, ok i j) → i ∈ u) → 8 ∉ cols u → 48 ≤ gain u → cols u ∈ K := by

  intro m ok cols rect fixed rem gain
  refine ⟨(rows ∅ univ).image Gains.cols, card_image_le.trans counted.le, ?_⟩
  intro X _ hc hg
  refine mem_image.mpr ⟨X,(mem_rows ..).mpr ⟨subset_univ _,empty_subset _,hc,?_⟩,rfl⟩
  rw [score_eq X (Gains.cols X) hc]
  exact hg

end Gains

set_option maxHeartbeats 3200000 in
theorem OG.Sbf43ec13a0461d15f82b0b74eb519cbb : let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
let gain := fun u => (rem ∩ rect u).card
∃ K : Finset (Finset (Fin 30)), K.card ≤ 101 ∧
  ∀ u, (∀ i, (∀ j ∈ cols u, ok i j) → i ∈ u) → 8 ∉ cols u → 48 ≤ gain u → cols u ∈ K := by
  exact Gains.solution
