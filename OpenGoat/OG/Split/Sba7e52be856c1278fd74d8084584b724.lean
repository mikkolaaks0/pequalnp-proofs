import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
The column mask of a lower row set L and the 30 separate residual
column counts on an upper row set U give an upper bound on the
gain of every X between L and U. Each digit has 10 bits. Passing
to a smaller U subtracts one masked row, and enlarging L can only
remove columns. Reduction modulo 1023 reads the total without
wraparound. The final lookup compares the full row code, with
no hash collisions or assumptions about closedness.
-/
namespace SixRows
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Word := ℕ × ℕ × ℕ
def startVal : ℕ := 35830623024340239209918737924988900538958540787684360381885609576646423282124905032730644
def startMask : ℕ := 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375
def keys : List Word := [
    (1991237513521637558250556413253297725342228409015106986332804285621010236032963470951425, 2037035976332635222090319210758123573025099662422454447018458784190293471461721630783307775, 4),
    (1991237513521635791405176631534095783094625359581620280970611684256940941479270757172225, 2037035976332633414607495694059379986105801742851997547432935752994850583133293984587186175, 16),
    (1991237511670773380124078761997141956035191361232563909108780459700889900017250256028673, 2037035974439201167866932573523076221024000762540912879018282410274010367717647011917332479, 128),
    (1991237511670771615002450570312022595030224826826570684836775121407926440137318388990977, 2037035974439199362147506933429199114715919997843581810588020949200308748260476711937769471, 256),
    (1991235616385856743732592068988828609265360861852719814073219747921528190996790067068929, 2037034035562731448838441686575571667278464161675332369796903802123723339389716238611514367, 2048),
    (1991235616385854978610963877302139972825089010112462352504090757800478564288408479335425, 2037034035562729643119016046480089192200066057345048986611684845229889571267041874360139775, 4096),
    (1991235616385856745458027010181910702422468233811629296675075288459548395127593526887425, 2037034035562731450603561631416094648578185003189296770498602020094118008215528178005835775, 16384),
    (1989294844631221078850218426869023472699940647205662993768479607946848044361876503528448, 2035048626057739163663773450687011012572039282091393242625154638929625549382199663109602304, 32768),
    (1989294844631221080575655011959724842805559974375226382721359276764191144798589496067073, 2035048626057739165428895077234798514190087853785856589523950540129767541128957054476615679, 131072),
    (1989294844631221080575653368060537822920202290645904000773321797913559822459462879282177, 2035048626057739165428893395525930192847366943330759792791108199265571698376030525505667071, 262144),
    (1989294844631221080573970016899967504572923000114054272362957348503091063205866947740673, 2035048626057739165427171327288666757178100229116677520627305367518662157659601887538708479, 524288),
    (1944567884298474177980704501873462271867310648332589408100576162409068994586840400896, 1989292945637339084074260705416551904120258793244238964486889414144477581462337730116608, 1048576),
    (1944567884300241025045481277697258372071973721425935302372114025162193374121875734529, 1989292945639146568621527347084295314629629117018731814326672647740923821726678876423167, 2097152),
    (1944567884300239299608896188563629709642277259607151815595660628647506890545723081729, 1989292945639144803499900800900593192964049636578116307354360823106399549028274712608767, 16777216),
    (1989294844629410060608820581322693273070302285777452225714440715556247086976499290473472, 2037035976332635222092042960704256899311021635935027279561736129392769205641111897609600000, 1),
    (1989294844629410060608818937425073996121790331960593562449969144762357784128177148264449, 2037035976332635222092041278996992378992693907180380867042181712470620448827278346129769471, 2),
    (1989294842778545884206092876201431531128428379877606337818140392915210711887798442394624, 2037035974439201169632052518365206137304484630199484936243820899330988993925370930024938496, 32),
    (1989294842778545884204409525039290406348340655749400952704610217964868143719725026770945, 2037035974439201169630330450126335766654454888416330827272679530356788546689431825841914879, 64),
    (1991237511668964128729745694838278358072284639793801700653375177508052198008759044277249, 2037035974439201169632054200072470659150822549869195047678364295986788050491396397820018687, 512),
    (1989292947493629247814607827089168185871804515589282350182251620735047549010736706487297, 2037034035562731450603563313123360735106958417032529496892306685390682078302136774191742975, 8192),
    (1989294844629410060608820582931199058771022116241003224543996667079766655325399550001153, 2035048626057737357944347810591528535965630988274682206618470079818651940326319635175572479, 65536),
    (1944567882490987905274185130511480863874755825353071810580379469710259580321849672705, 1989292945639146568619845641425143766619238569472100372185217593564247479105147739570175, 4194304),
    (1898992072743379939659229144338579601943857653867928721858305733713900317674832897, 1989292945639146566897777402556339327035186151073559546945738425494024984178104809291775, 8388608),
    (1897137590064190230816455284572763695626609326437425979675237197667422525087285249, 2037035976332635220326921334156466262208593030305800342726180225135468649131645116006531071, 8),
    (0, 2037034035562731450601839563175622043114207767644595305149363240349996972524327896166169600, 1024)]

def bank0 : List ℕ := [6801,10644,18644,18834,18836,20596,20690,39012,45441,53424,98482,104453,141636,149904,150146,156048,164241,170304,180370,180624,182275,184337,184464,188576,207232,268674,280912,280976,285056,286916,295110,295299,295697,297234,299060,301076,301328,301344,301440,303237,307360,313361,313616,315412,315536,315776,317456]
def bank1 : List ℕ := [320128,328070,333984,344148,393509,393556,399744,405522,409873,409876,410000,411920,412032,413716,413968,414080,414464,416000,417812,432384,446480,526740,530580,530640,537348,542868,542884,557236,557362,557460,557701,559142,559252,561297,561300,561552,563220,563344,569349,577680,577728,577920,592020,610310,655569,655764,662080,663828]
def bank2 : List ℕ := [672144,673798,673924,674176,676224,688528,786597,786740,786770,786836,790790,790804,790916,792594,792596,792720,792960,798740,803204,804996,805056,805248,806932,807044,807172,807296,809088,811013,823316,823680,825360,839808,917780,934272,936064,938240,1050833,1065140,1067156,1067408,1097876,1099794,1099920,1101968,1147076,1198464,1212564]
def bank3 : List ℕ := [1212816,1213072,1214848,1218816,1222912,1228944,1329536,1331584,1335313,1343810,1347968,1360016,1360256,1361936,1363984,1364096,1442177,1444224,1458560,1474944,1593349,1605780,1607700,1609748,1611780,1611792,1611840,1624080,1626116,1626240,1628160,1656864,1704212,1704228,1736724,1742848,1851776,1855492,1855616,1855744,1888256,2101844,2136081,2136084,2207872,2234752,2247040,2248722]
def bank4 : List ℕ := [2267152,2267392,2281488,2365824,2371590,2398224,2398464,2492800,2496768,2508928,2509056,2510864,2511104,2512896,2529280,2623636,2627604,2631700,2640004,2654401,2656276,2660368,2752788,2752848,2752912,2754580,2754692,2754944,2769280,2770948,2771072,2884354,2902144,3033088,3145844,3145925,3152001,3152256,3164177,3164304,3164320,3164544,3166211,3166848,3168384,3182784,3184656]
def bank5 : List ℕ := [3184768,3196944,3199104,3276838,3279232,3283072,3283200,3295360,3309586,3309588,3309712,3309952,3311632,3311744,3311872,3313680,3313792,3315712,3342496,3428480,3444864,3446784,3452928,3461120,3497984,3539232,3539328,3541248,3543042,3543296,3545088,3559424,3575808,3670097,3672084,3688464,3688576,3702804,3703360,3704848,3708928,3721216,3735557,3801108,3801348,3801360,3801472,3803140]
def bank6 : List ℕ := [3803152,3803264,3803392,3807232,3819520,3833872,3835904,3932480,3948545,3948800,3950592,3952640,4063488,4588304,5261456,5407488,5408770,5538176,5636113,5767220,5820416,6298128,6310528,6311953,6592512,6684992,6832320,6946834,7086084,8391046,8397460,8671252,8683684,8702016,8946064,9064704,9181312,9461780,9470100,9601408,9609220,9703584,9732288,9748496,10012672,10093312,10244096,10491909]
def bank7 : List ℕ := [10492288,10498068,10817540,10899456,11012736,11042833,11053056,11141504,11290624,13373456,16779604,16779668,16783636,16785809,16793798,16816148,16926725,16941636,16945172,16961552,16961568,16974032,17039764,17041684,17049618,17056132,17058064,17058176,17060224,17072404,17072432,17074448,17076244,17123584,17170708,17186836,17186948,17187200,17188868,17188992,17189120,17195136,17203220,17301908,17305988,17307654,17307668]
def bank8 : List ℕ := [17307908,17322368,17338388,17338628,17338752,17340420,17346816,17438724,17451012,17563924,17564036,17568004,17568128,17580164,17580416,17826004,17826181,17826196,17842324,17842564,17844512,17844608,17846278,17846404,17846432,17846656,17858630,17858708,17862676,17867520,17879044,17879168,17940482,17957009,17957012,17961504,17989652,17989776,17993732,17993744,17995776,18001920,18010112,18024449,18088324,18104452,18104704,18106624]
def bank9 : List ℕ := [18108544,18120722,18120724,18120976,18121088,18137104,18137216,18137344,18141184,18145280,18219028,18219152,18219168,18219392,18227216,18235520,18251792,18350468,18354436,18356228,18370564,18382868,18383108,18383168,18386948,18387200,18388992,18403328,18481157,18481172,18481412,18483204,18485252,18487296,18513924,18518016,18612484,18612512,18612608,18628864,18645248,18875014,18876692,18880532,18880772,18880784,18880896]
def bank10 : List ℕ := [18881280,18884880,18886674,18887040,18894978,18895232,18907186,18911252,18913296,18972689,19005524,19007508,19009556,19011588,19011600,19011840,19021984,19023876,19024000,19025936,19026048,19027968,19038228,19038304,19042320,19044352,19058688,19091456,19138832,19138848,19142912,19155200,19169824,19177474,19267604,19269636,19269888,19273728,19283972,19284096,19286016,19288064,19398789,19399044,19400724,19400836,19403136,19404804]
def bank11 : List ℕ := [19407168,19464576,19529748,19529860,19529920,19530112,19531780,19531904,19535872,19546240,19548160,19660806,19660932,19661060,19661184,19662852,19663104,19671040,19679232,19791876,19793920,19943552,20054036,20060160,20086800,20090880,20578308,20580352,20709632,20977682,20990020,20996480,21008672,21151745,21233940,21374976,21528582,25166228,25172228,25198865,25329669,25428102,25460756,25559680,25575428,25694592,25761792,25952416]

def banks : List (ℕ × ℕ × List ℕ) := [
    (6801, 317456, bank0),
    (320128, 663828, bank1),
    (672144, 1212564, bank2),
    (1212816, 2248722, bank3),
    (2267152, 3184656, bank4),
    (3184768, 3803140, bank5),
    (3803152, 10491909, bank6),
    (10492288, 17307668, bank7),
    (17307908, 18106624, bank8),
    (18108544, 18880896, bank9),
    (18881280, 19404804, bank10),
    (19407168, 25952416, bank11)]

def found (c : ℕ) : Bool :=
  banks.any fun b => decide (b.1 ≤ c) && decide (c ≤ b.2.1) && b.2.2.contains c

def run : List Word → ℕ → ℕ → ℕ → ℕ → Bool
  | [], v, _, n, c =>
    if v % 1023 ≤ 47 then true else if n = 6 then found c else true
  | w :: ws, v, y, n, c =>
    if v % 1023 ≤ 47 then true else if 6 < n then true else
    run ws (v - (w.1 &&& y)) y n c &&
    run ws (v &&& w.2.1) (y &&& w.2.1) (n+1) (c+w.2.2)

def route (back : List Word) : List Word → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, v, y, n, c => run back v y n c
  | w :: ws, m, v, y, n, c =>
    if v % 1023 ≤ 47 then true else if 6 < n then true else
    if m % 2 = 0 then route back ws (m/2) (v - (w.1 &&& y)) y n c
    else route back ws (m/2) (v &&& w.2.1) (y &&& w.2.1) (n+1) (c+w.2.2)

def verify (m : ℕ) :=
  route (keys.drop 7) (keys.take 7) m startVal startMask 0 0

theorem gather (front back : List Word) (v y n c : ℕ)
    (h : ∀ m < 2 ^ front.length, route back front m v y n c = true) :
    run (front ++ back) v y n c = true := by
  induction front generalizing v y n c with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append, run]
    split
    · rfl
    next hc =>
      split
      · rfl
      next hn =>
        simp only [Bool.and_eq_true]
        constructor
        · apply ih
          intro m hm
          have h' := h (2*m) (by rw [List.length_cons,Nat.pow_succ]; omega)
          rw [route, ite_eq_right hc, ite_eq_right hn, ite_eq_left (by omega : 2*m%2=0),
            show 2*m/2=m by omega] at h'
          exact h'
        · apply ih
          intro m hm
          have h' := h (2*m+1) (by rw [List.length_cons,Nat.pow_succ]; omega)
          rw [route, ite_eq_right hc, ite_eq_right hn, ite_eq_right (by omega : ¬ (2*m+1)%2=0),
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

def wt (p : P) (j : J) : ℕ := if live p j then 1 else 0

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
def word (p : P) : Word := (pack (wt p), mask (freeCols p), 2^p.val)

theorem order_ok : order.Nodup := by decide +kernel

theorem indices_ok : indices.Nodup := by decide +kernel

theorem indices_all : indices.toFinset = univ := by decide +kernel

theorem words_ok : order.map word = keys := by decide +kernel

theorem mask_ok : mask univ = startMask := by decide +kernel

theorem total : score univ univ = 476 := by decide +kernel

theorem value_ok : value univ univ = startVal := by decide +kernel

theorem full_order : order.toFinset = univ := by decide +kernel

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
    value S D &&& (word p).2.1 = value S (D ∩ freeCols p) := by
  change pack (cut D (sums S)) &&& mask (freeCols p) = pack (cut (D ∩ freeCols p) (sums S))
  rw [and_pack _ _ (col_bound S D)]
  congr 1
  funext j
  by_cases hj : j ∈ freeCols p <;> simp [cut, hj]

theorem restrict_mask (D : Col) (p : P) :
    mask D &&& (word p).2.1 = mask (D ∩ freeCols p) := by
  have h : ∀ j, shade D j < 1024 := by
    intro j
    unfold shade
    split <;> decide
  change pack (shade D) &&& mask (freeCols p) = pack (shade (D ∩ freeCols p))
  rw [and_pack _ _ h]
  congr 1
  funext j
  by_cases hj : j ∈ freeCols p <;> simp [cut, shade, hj]

theorem cols_mono {X Y : Row} (h : X ⊆ Y) : cols Y ⊆ cols X := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,fun p hp => (mem_filter.mp hj).2 p (h hp)⟩

theorem cols_insert (L : Row) (p : P) : cols (insert p L) = cols L ∩ freeCols p := by
  ext j
  simp [cols, freeCols, and_comm]

def code (X : Row) : ℕ := ∑ p ∈ X, 2^p.val

theorem code_step (p : P) (L : Row) (h : p ∉ L) :
    code L + (word p).2.2 = code (insert p L) := by
  rw [code, code, sum_insert h, Nat.add_comm]
  rfl

theorem sound (X : Row) (hx : X.card = 6) (hg : 48 ≤ score X (cols X))
    (l : List P) (L U : Row) (hL : L ⊆ X) (hU : X ⊆ U) (hn : l.Nodup)
    (hl : ∀ q : P, q ∈ l ↔ q ∈ U ∧ q ∉ L)
    (hr : run (l.map word) (value U (cols L)) (mask (cols L)) L.card (code L) = true) :
    found (code X) = true := by
  induction l generalizing L U with
  | nil =>
    have he : U = L := Subset.antisymm (by
      intro q hq
      by_contra ht
      exact List.not_mem_nil ((hl q).mpr ⟨hq,ht⟩)) (hL.trans hU)
    subst U
    have hh := Subset.antisymm hU hL
    subst L
    rw [List.map_nil, run, read_value, ite_eq_right (by omega : ¬ score X (cols X) ≤ 47),
      ite_eq_left hx] at hr
    exact hr
  | cons p l ih =>
    obtain ⟨hp,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hu,hh⟩ := (hl p).mp (List.mem_cons_self ..)
    have hq (q : P) : q ∈ l ↔ q ≠ p ∧ q ∈ U ∧ q ∉ L := by
      constructor
      · intro h
        exact ⟨fun h' => hp (h' ▸ h),(hl q).mp (List.mem_cons_of_mem _ h)⟩
      · rintro ⟨hne,h⟩
        exact (List.mem_cons.mp ((hl q).mpr h)).resolve_left hne
    have hg' := hg.trans (mono hU (cols_mono hL))
    have hc := card_le_card hL
    rw [List.map_cons, run, read_value, ite_eq_right (by omega : ¬ score U (cols L) ≤ 47),
      ite_eq_right (by omega : ¬ 6 < L.card)] at hr
    simp only [Bool.and_eq_true] at hr
    by_cases h : p ∈ X
    · have h' := hr.2
      rw [restrict_value, restrict_mask, ← cols_insert, ← card_insert_of_notMem hh,
        code_step _ _ hh] at h'
      refine ih (insert p L) U (insert_subset h hL) hU hn' ?_ h'
      intro q
      rw [hq,mem_insert]
      constructor
      · exact fun ⟨hne,hu,hl⟩ => ⟨hu,fun h => hl (h.resolve_left hne)⟩
      · exact fun ⟨hu,hl⟩ =>
          ⟨fun h => hl (.inl h),hu,fun h => hl (.inr h)⟩
    · have h' := hr.1
      rw [erase_value _ _ _ hu] at h'
      have hs : X ⊆ U.erase p := by
        intro q hq
        exact mem_erase.mpr ⟨fun e => h (e ▸ hq),hU hq⟩
      refine ih L (U.erase p) hL hs hn' ?_ h'
      intro q
      rw [hq,mem_erase,and_assoc]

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

theorem certificate : run keys startVal startMask 0 0 = true := by
  have h : ∀ m < 2 ^ (keys.take 7).length,
      route (keys.drop 7) (keys.take 7) m startVal startMask 0 0 = true := by
    intro m hm
    have hm' : m < 128 := hm
    exact (List.all_eq_true.mp groups_ok) m (groups_full ⟨m, hm'⟩)
  have hc := gather _ _ _ _ _ _ h
  rw [List.take_append_drop] at hc
  exact hc

theorem classify (X : Row) (hx : X.card = 6)
    (hg : 48 ≤ (H ∩ X.product (cols X)).card) :
    ∃ b ∈ banks, code X ∈ b.2.2 := by
  have hh : ∀ q : P, q ∈ order ↔ q ∈ (univ : Row) ∧ q ∉ (∅ : Row) := by
    intro q
    rw [← List.mem_toFinset, full_order]
    simp
  have h0 : cols ∅ = univ := by ext; simp [cols]
  have hg' : 48 ≤ score X (cols X) := by
    rw [hits_eq, hits, sum_comm] at hg
    exact hg
  have hc := sound X hx hg' order ∅ univ (empty_subset _) (subset_univ _) order_ok hh
  have hz : code ∅ = 0 := by simp [code]
  rw [h0,words_ok,value_ok,mask_ok,hz,card_empty] at hc
  obtain ⟨b,hb,hf⟩ := List.any_eq_true.mp (hc certificate)
  simp only [Bool.and_eq_true] at hf
  exact ⟨b,hb,List.contains_iff_mem.mp hf.2⟩

end SixRows

theorem OG.Split.Sba7e52be856c1278fd74d8084584b724 : (let I:=Fin 25
let J:=Fin 30
let m:List ℕ:=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let f:=fun (i:I) (j:J)=>(m.getD i.val 0).testBit j.val=false
let c:=fun u:Finset I=>Finset.univ.filter fun j=>∀i∈u,f i j
let r:=fun u:Finset I=>u.product (c u)
let a:Finset I:={0,1,5,6,13,23}
let b:Finset J:={2,4,7,8,12,19,23,24,28}
let H:=(Finset.univ.filter fun e:I×J=>f e.1 e.2 ∧ e.1≠10)\(a.product b∪r {3,10}∪r {9,10,16,22})
∀u:Finset I,(∑i∈u,(2:ℕ)^i.val)∈(([6801,10644,18644,18834,18836,20596,20690,39012,45441,53424,98482,104453,141636,149904,150146,156048,164241,170304,180370,180624,182275,184337,184464,188576,207232,268674,280912,280976,285056,286916,295110,295299,295697,297234,299060,301076,301328,301344,301440,303237,307360,313361,313616,315412,315536,315776,317456]++[18881280,18884880,18886674,18887040,18894978,18895232,18907186,18911252,18913296,18972689,19005524,19007508,19009556,19011588,19011600,19011840,19021984,19023876,19024000,19025936,19026048,19027968,19038228,19038304,19042320,19044352,19058688,19091456,19138832,19138848,19142912,19155200,19169824,19177474,19267604,19269636,19269888,19273728,19283972,19284096,19286016,19288064,19398789,19399044,19400724,19400836,19403136,19404804])++[19407168,19464576,19529748,19529860,19529920,19530112,19531780,19531904,19535872,19546240,19548160,19660806,19660932,19661060,19661184,19662852,19663104,19671040,19679232,19791876,19793920,19943552,20054036,20060160,20086800,20090880,20578308,20580352,20709632,20977682,20990020,20996480,21008672,21151745,21233940,21374976,21528582,25166228,25172228,25198865,25329669,25428102,25460756,25559680,25575428,25694592,25761792,25952416])→
∃p:I×J→ℝ,(∀e,0≤p e ∧ p e≤33) ∧ 5044≤(∑e∈H\r u,p e) ∧
∀v:Finset I,(∀i,(∀j∈c v,f i j)→i∈v)→(∑e∈(H\r u)∩r v,p e)≤500) →
(let I:=Fin 25
let J:=Fin 30
let m:List ℕ:=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let f:=fun (i:I) (j:J)=>(m.getD i.val 0).testBit j.val=false
let c:=fun u:Finset I=>Finset.univ.filter fun j=>∀i∈u,f i j
let r:=fun u:Finset I=>u.product (c u)
let a:Finset I:={0,1,5,6,13,23}
let b:Finset J:={2,4,7,8,12,19,23,24,28}
let H:=(Finset.univ.filter fun e:I×J=>f e.1 e.2 ∧ e.1≠10)\(a.product b∪r {3,10}∪r {9,10,16,22})
∀u:Finset I,(∑i∈u,(2:ℕ)^i.val)∈(([320128,328070,333984,344148,393509,393556,399744,405522,409873,409876,410000,411920,412032,413716,413968,414080,414464,416000,417812,432384,446480,526740,530580,530640,537348,542868,542884,557236,557362,557460,557701,559142,559252,561297,561300,561552,563220,563344,569349,577680,577728,577920,592020,610310,655569,655764,662080,663828]++[17307908,17322368,17338388,17338628,17338752,17340420,17346816,17438724,17451012,17563924,17564036,17568004,17568128,17580164,17580416,17826004,17826181,17826196,17842324,17842564,17844512,17844608,17846278,17846404,17846432,17846656,17858630,17858708,17862676,17867520,17879044,17879168,17940482,17957009,17957012,17961504,17989652,17989776,17993732,17993744,17995776,18001920,18010112,18024449,18088324,18104452,18104704,18106624])++[18108544,18120722,18120724,18120976,18121088,18137104,18137216,18137344,18141184,18145280,18219028,18219152,18219168,18219392,18227216,18235520,18251792,18350468,18354436,18356228,18370564,18382868,18383108,18383168,18386948,18387200,18388992,18403328,18481157,18481172,18481412,18483204,18485252,18487296,18513924,18518016,18612484,18612512,18612608,18628864,18645248,18875014,18876692,18880532,18880772,18880784,18880896])→
∃p:I×J→ℝ,(∀e,0≤p e ∧ p e≤33) ∧ 5044≤(∑e∈H\r u,p e) ∧
∀v:Finset I,(∀i,(∀j∈c v,f i j)→i∈v)→(∑e∈(H\r u)∩r v,p e)≤500) →
(let I:=Fin 25
let J:=Fin 30
let m:List ℕ:=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let f:=fun (i:I) (j:J)=>(m.getD i.val 0).testBit j.val=false
let c:=fun u:Finset I=>Finset.univ.filter fun j=>∀i∈u,f i j
let r:=fun u:Finset I=>u.product (c u)
let a:Finset I:={0,1,5,6,13,23}
let b:Finset J:={2,4,7,8,12,19,23,24,28}
let H:=(Finset.univ.filter fun e:I×J=>f e.1 e.2 ∧ e.1≠10)\(a.product b∪r {3,10}∪r {9,10,16,22})
∀u:Finset I,(∑i∈u,(2:ℕ)^i.val)∈(([672144,673798,673924,674176,676224,688528,786597,786740,786770,786836,790790,790804,790916,792594,792596,792720,792960,798740,803204,804996,805056,805248,806932,807044,807172,807296,809088,811013,823316,823680,825360,839808,917780,934272,936064,938240,1050833,1065140,1067156,1067408,1097876,1099794,1099920,1101968,1147076,1198464,1212564]++[3803152,3803264,3803392,3807232,3819520,3833872,3835904,3932480,3948545,3948800,3950592,3952640,4063488,4588304,5261456,5407488,5408770,5538176,5636113,5767220,5820416,6298128,6310528,6311953,6592512,6684992,6832320,6946834,7086084,8391046,8397460,8671252,8683684,8702016,8946064,9064704,9181312,9461780,9470100,9601408,9609220,9703584,9732288,9748496,10012672,10093312,10244096,10491909])++[10492288,10498068,10817540,10899456,11012736,11042833,11053056,11141504,11290624,13373456,16779604,16779668,16783636,16785809,16793798,16816148,16926725,16941636,16945172,16961552,16961568,16974032,17039764,17041684,17049618,17056132,17058064,17058176,17060224,17072404,17072432,17074448,17076244,17123584,17170708,17186836,17186948,17187200,17188868,17188992,17189120,17195136,17203220,17301908,17305988,17307654,17307668])→
∃p:I×J→ℝ,(∀e,0≤p e ∧ p e≤33) ∧ 5044≤(∑e∈H\r u,p e) ∧
∀v:Finset I,(∀i,(∀j∈c v,f i j)→i∈v)→(∑e∈(H\r u)∩r v,p e)≤500) →
(let I:=Fin 25
let J:=Fin 30
let m:List ℕ:=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let f:=fun (i:I) (j:J)=>(m.getD i.val 0).testBit j.val=false
let c:=fun u:Finset I=>Finset.univ.filter fun j=>∀i∈u,f i j
let r:=fun u:Finset I=>u.product (c u)
let a:Finset I:={0,1,5,6,13,23}
let b:Finset J:={2,4,7,8,12,19,23,24,28}
let H:=(Finset.univ.filter fun e:I×J=>f e.1 e.2 ∧ e.1≠10)\(a.product b∪r {3,10}∪r {9,10,16,22})
∀u:Finset I,(∑i∈u,(2:ℕ)^i.val)∈(([1212816,1213072,1214848,1218816,1222912,1228944,1329536,1331584,1335313,1343810,1347968,1360016,1360256,1361936,1363984,1364096,1442177,1444224,1458560,1474944,1593349,1605780,1607700,1609748,1611780,1611792,1611840,1624080,1626116,1626240,1628160,1656864,1704212,1704228,1736724,1742848,1851776,1855492,1855616,1855744,1888256,2101844,2136081,2136084,2207872,2234752,2247040,2248722]++[2267152,2267392,2281488,2365824,2371590,2398224,2398464,2492800,2496768,2508928,2509056,2510864,2511104,2512896,2529280,2623636,2627604,2631700,2640004,2654401,2656276,2660368,2752788,2752848,2752912,2754580,2754692,2754944,2769280,2770948,2771072,2884354,2902144,3033088,3145844,3145925,3152001,3152256,3164177,3164304,3164320,3164544,3166211,3166848,3168384,3182784,3184656])++[3184768,3196944,3199104,3276838,3279232,3283072,3283200,3295360,3309586,3309588,3309712,3309952,3311632,3311744,3311872,3313680,3313792,3315712,3342496,3428480,3444864,3446784,3452928,3461120,3497984,3539232,3539328,3541248,3543042,3543296,3545088,3559424,3575808,3670097,3672084,3688464,3688576,3702804,3703360,3704848,3708928,3721216,3735557,3801108,3801348,3801360,3801472,3803140])→
∃p:I×J→ℝ,(∀e,0≤p e ∧ p e≤33) ∧ 5044≤(∑e∈H\r u,p e) ∧
∀v:Finset I,(∀i,(∀j∈c v,f i j)→i∈v)→(∑e∈(H\r u)∩r v,p e)≤500) →
(let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
let gain := fun u => (rem ∩ rect u).card
∀ u : Finset (Fin 25), (∀ i, (∀ j ∈ cols u, ok i j) → i ∈ u) → 48 ≤ gain u →
  u.card = 6 → ∃ p : Fin 25 × Fin 30 → ℝ, (∀ e, 0 ≤ p e ∧ p e ≤ 33) ∧
    5044 ≤ (∑ e ∈ rem \ rect u, p e) ∧
    ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
      (∑ e ∈ (rem \ rect u) ∩ rect v, p e) ≤ 500) := by
  intro h0 h1 h2 h3 m ok cols rect fixed rem gain X _ hg hx
  obtain ⟨b,hb,hc⟩ := SixRows.classify X hx hg
  simp only [SixRows.banks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))
  · exact h1 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))
  · exact h2 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))
  · exact h3 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))
  · exact h3 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc))))
  · exact h3 X (List.mem_append.mpr (Or.inr hc))
  · exact h2 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc))))
  · exact h2 X (List.mem_append.mpr (Or.inr hc))
  · exact h1 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc))))
  · exact h1 X (List.mem_append.mpr (Or.inr hc))
  · exact h0 X (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc))))
  · exact h0 X (List.mem_append.mpr (Or.inr hc))
