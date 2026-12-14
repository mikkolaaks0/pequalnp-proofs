import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
An integer fractional-cover dual certificate for the residual cells.
The 30 column totals are packed in base 2^21, large enough to prevent
carries and make the residue modulo 2^21-1 equal the total weight.
-/

namespace Weight

open Finset

abbrev Word := ℕ × ℕ

def check : List Word → ℕ → ℕ → Bool
  | [], v, _ => decide (v % 2097151 ≤ 100040)
  | w :: ws, v, y =>
    if v % 2097151 ≤ 100040 then true
    else check ws (v - (w.1 &&& y)) y && check ws (v &&& w.2) (y &&& w.2)

def route (suffix : List Word) : List Word → ℕ → ℕ → ℕ → Bool
  | [], _, v, y => check suffix v y
  | w :: ws, m, v, y =>
    if m % 2 = 0 then route suffix ws (m/2) (v - (w.1 &&& y)) y
    else route suffix ws (m/2) (v &&& w.2) (y &&& w.2)

def startVal : ℕ := 83834853090837608437596760664988665755094652664596185243321941391037924085278002581218289878018614601271582835417013868805477679577720141221958046927164886375995178474588556056688198705990
def startMask : ℕ := 4455508415646675018204269146191690746966043464109921807206242693261010905477224010259680479802120507596330380442963288389344438204468201170168614570041224793214838549179946240315306828365823
def keys : List Word :=
  [(2641061745221246424851090286476298495576773013912352578335116187785139702328265551606871309847389560466450342103524959998267841388081753086055238986277262011099334930094683888550808, 2124551971267068394758352826209874509318372470908122014370242994663906761894614140749184957239260881496111139592832225634954509312950592218726998378652917747717924467782591290829438975),
   (3877309988624145041260040253961191185730600389792879590357025090111871084999021245409426492392421449564865396941863699169482634192224624270258322636546204602357545977568619565426684199832, 4455508415646675017721202186158919734438405052890645115298874764372051282573146173986271735687401952261994239646805752761625090119536836300157792344295663387735155033245073844663838700470271),
   (3877309988623700619865271774213667490272959929406463358606893349718488425777239656318345086934579597849489245105145528169908163788292932479252932588192638852484693008714865058140810904472, 4455508415645661953362902500397336221674491750833686459845416861681563529941486082909179982764442853150434639436764161645103447546058158914740491462595790025018396175202904945018685473423359),
   (2641061745221246424851090286476234387348543724695893867380880388020846399447747126960960125829353014648900593721776409153002094982800089108664431372733693109878000399095372785386392, 2124551971267068394758352826209822135093620121040735419613680089053523487960607816220447082899385480542450772583159729537792086309065474906946398485406569844092464194926997362846990335),
   (3877309988624145041680418528815153348557451126117350176336527353869726117074187186351130364535397302713984030666777773058733564409595643531904294736467297585434813721815641895743516574616, 4455508415646675018204268915847304466406762913936688483604182551574076077814639450384933924965058111911437302971906993839726487223755619234809136560536978531889085240293468491413270063742975),
   (3877307347562844242669519627612931322294486105358235158887657100777477366956116671606140166948339405796419309467353868697344994402838437178994830811863064107756428289648390368279654302616, 4455506291095716816460308224010376355417630620627822888564488024783326817811970011214829789301981207137996145062555558966407549041324954260032471437420090188959448917159102921908891410235391),
   (3877309988623700619865271774213530950668031593766070584901911757613683628459068319202143244602432068805339116669656188568894481608325186809338619238505517340328532265927335740168250327960, 4455508415645661953362902500397226385016678135556934886745115778635792553502285889213655060414088870477960941287416833017744132972210026519087476502593711571235928587691093073927538439356415),
   (3877307347562844242669519627612931322294486105358245522012964322054526203745240117290085008722970387953320702899373121599696231990681654306097858239517366310046389048271591814247282115480, 4455506291095716816460308224010376355417630620627834797078790034354870634348859355835189779735739277160338044586470186786542206470650991162761129400297374262685133431671023230836528889462783),
   (3877307347562844242669519627612931322294486094402401915867420416453116792910071072119166672207650742702043696420759035975679450857350134980850754679684818968510183100219695207851136910232, 4455506291095716816460308224010376355417630595653858303082189467351263027916679064962251446436345720254059227977178884817587146451649156199799280872669369832026733197205538340871570953601023),
   (2641061745221246424851090149936629459012903331922188885788775581933728717287062560697723032460365500049129372668226334532202236822415901818439389964698444459967232236922665563062272, 2124551971267068394758352716373164321478343369467635118530634316785960580036151633517644500612611374017738673249716299372569078428272712796544506134105363934112873241977550824213053440),
   (3877309988624145041260040253961054646125672054152486816652043498904398120316050643454127203349955054919986025602303430908250754830685156641187776966132336274839306099252790917075363169176, 4455508415646675017721202186158809897780591437613893542198573684033964263173865198437064489974415641590198266800671998485554067292734949290207638143875409168515889033637563240043771217313791),
   (3877309988623700619865271774213667490337068157635742211940297084471900438951191629485932627832717684746119526749932768178216528435586760682050912218126203799677843080306933623836519695256, 4455508415645661953362902500397336221726865975586024418717709614088290655618446677732442039203076125291505349276759941470387458375099832275714553196320950869316800267150655109197728246136831),
   (3877307347562844242669519627612931322230377877128956305554253366921395896617318847987983311037841429334435891291318453825182422600176712917916420343806704090109127608054882695213440040960, 4455506291095716816460308224010376355365256395875484929692195275084282358050605246843274299505328090705186336590048760920927707777237984320957723536503166035818220484058940492050311162101760),
   (3877309988624145041680418528815289888226487679031188560354675996403583643319775720716310673929998182889561912657979796955466387577535068156255409679872547792304923420966080472478770004888, 4455508415646675018204268915847414303116950728991813430094477829594511681159217023411800341340704933537550072993232859848282886063795283162537645627682429209524845933028609270884961288716287),
   (2947008239344938300172501545596357513534329965274797008976861285677064559015919619377037813701020305563463046456873298244006301000340086007884119055255041197234231222337184542493130, 2124551971267068394758352826209874509318372458999607712366086817470325387598591805002030546996947478223257927521143183437191679667536130414405295720741718856030291242764958060456706047),
   (4886472480922496652352719584338850161750001202753570804908499026269300109231621456414742788795315190502622289909047100382147381438927960897508686394863480373076737479126076613044891290058, 4455508415646675017721202186158919734490779277642994982685469526350324807035642887351278288156919173542839099095234750269947122975281887904876580704239114532894632219490780298560051169198079),
   (4886469533915467874853088744904593996451860172632174917612180589417746220879544390545960283775927325502248761998079374631639002143830310912815692702171848042977247917374570608931333212618, 4455506291095716816460308224010266518707442780598733356591894192038511381610789397681633762005464049341158665276526324881791501610681446068068017983968089708286109144957640430285798609256447),
   (6282300179036913021656157388779723094135317934277041255410988283917529221186997549093727729404365763730195608581309503173379165247029846960966442569377867742223040418255001612869536055296, 4455508415646675018204268915847414303116950753965789924091078396598120578716336357445465399784996065395971060280593161730305400779824445881042831245352944382671320161543288669401037710295040),
   (6282300179036913021656157388779723094135317934277024464308778173965295251202401818315777942215894397496282591505277149547427066494902783841658232679418690650395089691922814685261357646221, 4455508415646675018204268915847414303116950753965778015576776389734259428095042843276811975993284900644933888256908057515066034828692260471030915803234215958700740453494219996452808126627839),
   (6282300179036913020975029226808165462313855724738626622455007812166768027146699853426802863203573261179937407647174513644615481708716455610758284212084158040536426432061189668303626305536, 4455508415646675017721202186158919734490779277642983074171167519486463656413733717716509249215631200473546799045468994161673863844040330783871961038863161018844997934140418319664000563937280),
   (6282300179036913020975029226808165462313855720010958726998112899378056284206354831551591050265387031631846528919975097411285188625845549717195366061025149974306899377331816210252815139213, 4455508415646675017721202186158919734490779252669018488688868959346714618354815822556955449260332987987912832690515016683191133877931626276242814303368424827976925524347855147738548555218943),
   (6282300179036721243981577845594578618719571258068727935150379192477714527016783734637899933944233687985013517396229878709366637348467525554027516306867739534204513427557200177825270727053, 4455508415645661953362902500397336221726865975586036327232011620952153097363447922661753243446948844612960148152287208746800110494420680758179713978399315858076457075080871406778983636795391),
   (191778355708269937335201502731356737670495256985584939204928592014383693006582930190588661287784284349143726110930780026038897905616690256145976847268779203958546992029761933, 2124551971267068394758352826209874509293398494414125413805947069723390177434192908982527610587689564735731242817124331741151353398488252187873472262473368661456771268071314184447459327),
   (2544797958906864619981889220178776400334014517000009572698379910925374603131208397142209178202762759753492071649283618207163237184056129205727353137391152210312124839130829972, 4455508415646675018204268915847414303064576529213440056704483637327529720169435474532165413957525749354602226025095570234284284838038821884002446846997821483979462436564263209753141401616383)]

def verify (m : ℕ) := route (keys.drop 7) (keys.take 7) m startVal startMask


theorem gather (front back : List Word) (v y : ℕ)
    (h : ∀ m < 2 ^ front.length, route back front m v y = true) :
    check (front ++ back) v y = true := by
  induction front generalizing v y with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append, check]
    split
    · rfl
    · rw [Bool.and_eq_true]
      constructor
      · apply ih
        intro m hm
        have h' := h (2*m) (by rw [List.length_cons, Nat.pow_succ]; omega)
        rw [route, ite_eq_left (by omega : 2*m%2=0), show 2*m/2=m by omega] at h'
        exact h'
      · apply ih
        intro m hm
        have h' := h (2*m+1) (by rw [List.length_cons, Nat.pow_succ]; omega)
        rw [route, ite_eq_right (by omega : ¬ (2*m+1)%2=0), show (2*m+1)/2=m by omega] at h'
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
  (univ.filter fun e => e.1 ≠ 10 ∧ free e.1 e.2) \
    (A.product E ∪ B.product (cols B) ∪ C.product (cols C))

def amounts : List (List ℕ) :=
  [[0,2957,0,1714,0,0,4516,0,0,4516,0,397,0,1714,2957,0,2957,2957,1714,0,0,2957,397,0,0,0,2957,397,0,2957],
   [397,0,0,1714,0,4516,0,0,0,4516,2957,0,0,1714,2957,2957,0,2957,1714,0,2957,0,397,0,0,0,2957,397,0,2957],
   [920,1825,0,2095,2607,2542,2542,0,695,2542,1825,920,0,2095,1825,1825,1825,0,2095,695,1825,1825,0,2567,2607,0,1825,920,2607,1825],
   [5268,0,0,0,0,0,0,0,0,0,0,5268,0,0,0,0,0,0,0,4128,0,0,5268,0,0,0,0,5268,0,0],
   [920,1825,2607,2095,0,2542,2542,3787,695,0,1825,920,2607,2095,0,1825,1825,1825,2095,0,1825,1825,920,2567,0,0,1825,920,2607,1825],
   [0,2957,0,1714,0,4516,4516,0,0,0,2957,397,0,0,2957,2957,2957,0,1714,0,2957,0,397,0,0,1714,0,397,0,2957],
   [397,0,0,1714,0,0,4516,0,0,4516,2957,397,0,1714,0,2957,2957,2957,0,0,2957,2957,0,0,0,1714,0,397,0,2957],
   [920,1825,0,2095,2607,2542,0,3787,695,2542,0,920,2607,2095,1825,1825,1825,1825,2095,0,1825,1825,920,0,2607,2095,0,920,2607,1825],
   [920,1825,2607,0,2607,2542,2542,0,695,2542,1825,0,2607,2095,1825,0,1825,1825,2095,695,1825,1825,920,2567,0,2095,0,920,2607,1825],
   [2506,2300,2909,0,0,0,0,0,0,0,2300,2506,0,0,2300,2300,0,2300,0,3976,0,2300,2506,0,2909,0,0,2506,2909,2300],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [920,0,2607,2095,2607,2542,2542,3787,695,0,1825,920,0,2095,1825,0,1825,1825,2095,695,1825,1825,920,0,2607,2095,1825,0,2607,1825],
   [920,1825,0,2095,2607,0,2542,3787,695,2542,1825,920,2607,0,1825,1825,0,1825,2095,695,1825,1825,920,2567,0,2095,1825,0,2607,1825],
   [397,2957,0,0,0,4516,0,0,0,4516,2957,397,0,1714,0,2957,2957,0,1714,0,0,2957,397,0,0,1714,2957,0,0,2957],
   [920,1825,2607,2095,0,2542,2542,0,695,2542,0,920,2607,2095,1825,1825,1825,1825,0,695,1825,0,920,2567,2607,2095,1825,0,2607,1825],
   [0,1825,2607,2095,2607,2542,2542,0,695,2542,1825,920,2607,2095,0,1825,0,1825,2095,695,1825,1825,920,0,2607,2095,1825,920,0,1825],
   [2506,0,2909,0,2909,0,0,0,0,0,0,2506,2909,0,2300,2300,2300,0,0,3976,2300,2300,2506,0,0,0,2300,2506,0,2300],
   [920,1825,0,2095,2607,2542,2542,3787,695,0,1825,0,2607,2095,1825,1825,1825,1825,0,695,0,1825,920,2567,2607,2095,1825,920,0,1825],
   [920,1825,2607,0,2607,0,2542,3787,695,2542,1825,920,0,2095,1825,1825,1825,1825,2095,0,1825,0,920,2567,2607,2095,1825,920,0,1825],
   [920,1825,2607,2095,0,2542,0,3787,695,2542,1825,920,2607,0,1825,0,1825,1825,2095,695,1825,1825,0,2567,2607,2095,1825,920,0,1825],
   [0,1825,2607,2095,2607,2542,0,3787,695,2542,1825,920,0,2095,1825,1825,1825,1825,0,695,1825,1825,920,2567,0,2095,1825,920,2607,0],
   [920,0,2607,2095,2607,2542,2542,0,695,2542,1825,920,2607,0,1825,1825,1825,1825,2095,0,0,1825,920,2567,2607,2095,1825,920,2607,0],
   [2506,2300,0,0,2909,0,0,0,0,0,2300,2506,2909,0,0,0,2300,2300,0,3976,2300,0,2506,0,2909,0,2300,2506,2909,0],
   [397,2957,0,0,0,4516,4516,0,0,0,0,397,0,1714,2957,2957,0,2957,1714,0,2957,2957,0,0,0,1714,2957,397,0,0],
   [920,1825,2607,2095,0,0,2542,3787,695,2542,1825,0,2607,2095,1825,1825,1825,0,2095,695,1825,1825,920,0,2607,2095,1825,920,2607,0]]

def wt (p : P) (j : J) : ℕ := (amounts.getD p.val []).getD j.val 0

def score (S : Row) (D : Col) := ∑ j ∈ D, ∑ p ∈ S, wt p j

def order : List P := [21,7,11,24,4,18,12,17,19,20,8,14,15,2,22,9,16,0,1,5,6,13,23,3]

def indices : List J := List.finRange 30

def put (f : J → ℕ) : List J → ℕ
  | [] => 0
  | j :: js => f j + 2097152 * put f js

def pack (f : J → ℕ) := put f indices
def shade (D : Col) (j : J) : ℕ := if j ∈ D then 2097151 else 0
def mask (D : Col) := pack (shade D)
def cut (D : Col) (f : J → ℕ) (j : J) : ℕ := if j ∈ D then f j else 0
def sums (S : Row) (j : J) : ℕ := ∑ p ∈ S, wt p j
def value (S : Row) (D : Col) := pack (cut D (sums S))
def freeCols (p : P) : Col := univ.filter (fun j => free p j)
def word (p : P) : Word := (pack (wt p), mask (freeCols p))


set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem order_ok : order.Nodup := by decide +kernel

theorem indices_ok : indices.Nodup := by decide +kernel

theorem indices_all : indices.toFinset = univ := by decide +kernel

theorem words_ok : order.map word = keys := by decide +kernel

theorem mask_ok : mask univ = startMask := by decide +kernel

theorem total : score univ univ = 1003383 := by decide +kernel

theorem value_ok : value univ univ = startVal := by decide +kernel

theorem support : ∀ (p : P) (j : J), wt p j ≠ 0 →
    (p ≠ 10 ∧ free p j) ∧
    ¬ ((p ∈ A ∧ j ∈ E ∨ p ∈ B ∧ j ∈ cols B) ∨ p ∈ C ∧ j ∈ cols C) := by
  decide +kernel

theorem in_product {p : P} {j : J} {X : Row} {Y : Col} :
    (p,j) ∈ X.product Y ↔ p ∈ X ∧ j ∈ Y := mem_product

theorem in_H (p : P) (j : J) (h : wt p j ≠ 0) : (p,j) ∈ H := by
  simp only [H, mem_sdiff, mem_filter, mem_univ, true_and, mem_union, in_product]
  exact support p j h


theorem low_bit (a b k : ℕ) (ha : a < 2097152) (hk : k < 21) :
    (a + 2097152*b).testBit k = a.testBit k := by
  have hm : (a + 2097152*b) % 2^21 = a := by
    change (a + 2097152*b) % 2097152 = a
    omega
  have h := Nat.testBit_mod_two_pow (a + 2097152*b) 21 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < 2097152) (hk : 21 ≤ k) :
    (a + 2097152*b).testBit k = b.testBit (k-21) := by
  have hm : (a + 2097152*b) >>> 21 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + 2097152*b) / 2097152 = b
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-21)) hm
  simpa [Nat.testBit_shiftRight, show 21+(k-21)=k by omega,
    show k-21+21=k by omega] using h

theorem and_digit (a x y : ℕ) (c : Prop) [Decidable c] (ha : a < 2097152) :
    (a + 2097152*x) &&& ((if c then 2097151 else 0) + 2097152*y) =
    (if c then a else 0) + 2097152*(x &&& y) := by
  have hc : (if c then 2097151 else 0 : ℕ) < 2097152 := by split <;> decide
  have hd : (if c then a else 0) < 2097152 := by split <;> omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 21
  · rw [low_bit _ _ _ ha hk, low_bit _ _ _ hc hk, low_bit _ _ _ hd hk]
    have hall : ∀ i : Fin 21, (2097151 : ℕ).testBit i.val = true := by decide +kernel
    have h : (2097151 : ℕ).testBit k = true := hall ⟨k,hk⟩
    by_cases h' : c <;> simp [h', h]
  · have hl : 21 ≤ k := by omega
    rw [high_bit _ _ _ ha hl, high_bit _ _ _ hc hl, high_bit _ _ _ hd hl,
      Nat.testBit_and]


theorem and_pack (f : J → ℕ) (D : Col) (hf : ∀ j, f j < 2097152) :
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
    put f l % 2097151 = (∑ j ∈ l.toFinset, f j) % 2097151 := by
  induction l with
  | nil => simp [put]
  | cons j js ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hl
    have hh := ih hs
    rw [put, List.toFinset_cons, sum_insert (by simpa using hj)]
    have he : (f j + 2097152 * put f js) % 2097151 =
        (f j + put f js) % 2097151 := by omega
    rw [he, Nat.add_mod, hh, ← Nat.add_mod]


theorem mono {S U : Row} {D E : Col} (h : S ⊆ U) (k : D ⊆ E) :
    score S D ≤ score U E := by
  unfold score
  refine le_trans (sum_le_sum (g := fun j => ∑ p ∈ U, wt p j) ?_) ?_
  · intro j _
    exact sum_le_sum_of_subset_of_nonneg h (by intros; omega)
  · exact sum_le_sum_of_subset_of_nonneg k (by intros; omega)

theorem score_bound (S : Row) (D : Col) : score S D < 2097151 :=
  lt_of_le_of_lt (mono (subset_univ S) (subset_univ D)) (by rw [total]; decide)

theorem weight_bound (p : P) (j : J) : wt p j < 2097152 := by
  have h := score_bound {p} {j}
  simpa [score] using Nat.lt_succ_of_lt h

theorem col_bound (S : Row) (D : Col) (j : J) : cut D (sums S) j < 2097152 := by
  have h := score_bound S {j}
  unfold cut
  split
  · simpa [score, sums] using Nat.lt_succ_of_lt h
  · decide

theorem read_value (S : Row) (D : Col) : value S D % 2097151 = score S D := by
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
  have h : ∀ j, shade D j < 2097152 := by
    intro j
    unfold shade
    split <;> decide
  change pack (shade D) &&& mask (freeCols p) = pack (shade (D ∩ freeCols p))
  rw [and_pack _ _ h]
  congr 1
  funext j
  by_cases hj : j ∈ freeCols p <;> simp [cut, shade, hj]


theorem sound (X : Row) (Y : Col) (hz : ∀ p ∈ X, ∀ j ∈ Y, free p j)
    (l : List P) (S : Row) (D : Col) (hs : X ⊆ S) (hd : Y ⊆ D)
    (hn : l.Nodup) (hl : ∀ p ∈ l, p ∈ S)
    (hc : check (l.map word) (value S D) (mask D) = true) :
    score X Y ≤ 100040 := by
  induction l generalizing S D with
  | nil =>
    simp only [List.map_nil, check, read_value, decide_eq_true_eq] at hc
    exact le_trans (mono hs hd) hc
  | cons p l ih =>
    obtain ⟨hp, hnl⟩ := List.nodup_cons.mp hn
    have hps := hl p (List.mem_cons_self ..)
    have hls : ∀ q ∈ l, q ∈ S := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, check] at hc
    split at hc
    next h =>
      rw [read_value] at h
      exact le_trans (mono hs hd) h
    next _ =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨hlc,hrc⟩ := hc
      by_cases hx : p ∈ X
      · rw [restrict_value, restrict_mask] at hrc
        refine ih S (D ∩ freeCols p) hs ?_ hnl hls hrc
        intro j hj
        exact mem_inter.mpr ⟨hd hj, mem_filter.mpr ⟨mem_univ _, hz p hx j hj⟩⟩
      · rw [erase_value _ _ _ hps] at hlc
        refine ih (S.erase p) D ?_ hd hnl ?_ hlc
        · intro q hq
          exact mem_erase.mpr ⟨fun h => hx (h ▸ hq), hs hq⟩
        · intro q hq
          exact mem_erase.mpr ⟨fun h => hp (h ▸ hq), hls q hq⟩

theorem rectangle (hc : check keys startVal startMask = true)
    (X : Row) (Y : Col) (hz : ∀ p ∈ X, ∀ j ∈ Y, free p j) :
    score X Y ≤ 100040 := by
  apply sound X Y hz order univ univ (subset_univ _) (subset_univ _) order_ok
      (fun p _ => mem_univ p)
  rw [words_ok, value_ok, mask_ok]
  exact hc

/-! Separate kernel reductions keep the peak memory bounded. -/

def group0 : List ℕ := [0]
theorem group0_ok : group0.all verify = true := by decide +kernel

def group1 : List ℕ := [1]
theorem group1_ok : group1.all verify = true := by decide +kernel

def group2 : List ℕ := [2]
theorem group2_ok : group2.all verify = true := by decide +kernel

def group3 : List ℕ := [3]
theorem group3_ok : group3.all verify = true := by decide +kernel

def group4 : List ℕ := [4,5]
theorem group4_ok : group4.all verify = true := by decide +kernel

def group5 : List ℕ := [6,7]
theorem group5_ok : group5.all verify = true := by decide +kernel

def group6 : List ℕ := [8,9]
theorem group6_ok : group6.all verify = true := by decide +kernel

def group7 : List ℕ := [10,11,12,13,14]
theorem group7_ok : group7.all verify = true := by decide +kernel

def group8 : List ℕ := [15,16]
theorem group8_ok : group8.all verify = true := by decide +kernel

def group9 : List ℕ := [17,18,19]
theorem group9_ok : group9.all verify = true := by decide +kernel

def group10 : List ℕ := [20,21,22,23]
theorem group10_ok : group10.all verify = true := by decide +kernel

def group11 : List ℕ := [24,25,26,27,28,29,30,31]
theorem group11_ok : group11.all verify = true := by decide +kernel

def group12 : List ℕ := [32,33]
theorem group12_ok : group12.all verify = true := by decide +kernel

def group13 : List ℕ := [34,35,36,37,38]
theorem group13_ok : group13.all verify = true := by decide +kernel

def group14 : List ℕ := [39,40,41,42,43]
theorem group14_ok : group14.all verify = true := by decide +kernel

def group15 : List ℕ := [44,45,46,47,48,49,50,51]
theorem group15_ok : group15.all verify = true := by decide +kernel

def group16 : List ℕ := [52,53,54,55,56,57,58,59,60,61,62,63]
theorem group16_ok : group16.all verify = true := by decide +kernel

def group17 : List ℕ := [64,65]
theorem group17_ok : group17.all verify = true := by decide +kernel

def group18 : List ℕ := [66,67,68,69,70]
theorem group18_ok : group18.all verify = true := by decide +kernel

def group19 : List ℕ := [71,72,73,74,75]
theorem group19_ok : group19.all verify = true := by decide +kernel

def group20 : List ℕ := [76,77,78,79,80,81,82,83,84]
theorem group20_ok : group20.all verify = true := by decide +kernel

def group21 : List ℕ := [85,86,87,88,89,90,91,92,93,94,95,96]
theorem group21_ok : group21.all verify = true := by decide +kernel

def group22 : List ℕ := [97,98,99,100,101,102,103,104]
theorem group22_ok : group22.all verify = true := by decide +kernel

def group23 : List ℕ := [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
theorem group23_ok : group23.all verify = true := by decide +kernel

def groups := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23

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
    group19_ok,
    group20_ok,
    group21_ok,
    group22_ok,
    group23_ok]

theorem groups_full : ∀ i : Fin 128, i.val ∈ groups := by decide +kernel

theorem certificate : check keys startVal startMask = true := by
  have h : ∀ m < 2 ^ (keys.take 7).length,
      route (keys.drop 7) (keys.take 7) m startVal startMask = true := by
    intro m hm
    have hm' : m < 128 := hm
    exact (List.all_eq_true.mp groups_ok) m (groups_full ⟨m, hm'⟩)
  have hc := gather _ _ _ _ h
  rw [List.take_append_drop] at hc
  exact hc


def cell (e : P × J) := wt e.1 e.2
def mass (F : Finset (P × J)) := ∑ e ∈ F, cell e

theorem mass_rect (S : Row) (D : Col) : mass (S.product D) = score S D := by
  change (∑ e ∈ S ×ˢ D, cell e) = _
  rw [sum_product]
  exact Finset.sum_comm

theorem mass_full : mass H = 1003383 := by
  rw [← total, ← mass_rect]
  apply sum_subset
  · intro e _
    exact mem_product.mpr ⟨mem_univ _,mem_univ _⟩
  · rintro ⟨p,j⟩ _ h
    by_contra he
    exact h (in_H p j he)

theorem mass_le {F G : Finset (P × J)} (h : F ⊆ G) : mass F ≤ mass G :=
  sum_le_sum_of_subset_of_nonneg h (by intros; omega)

theorem mass_union (F G : Finset (P × J)) : mass (F ∪ G) ≤ mass F + mass G := by
  have h : mass (F ∪ G) + mass (F ∩ G) = mass F + mass G :=
    sum_union_inter (s₁:=F) (s₂:=G) (f:=cell)
  omega

abbrev Rect := Row × Col
def segment (r : Rect) := H ∩ r.1.product r.2

theorem upper (T : Finset Rect) (hz : ∀ r ∈ T, ∀ p ∈ r.1, ∀ j ∈ r.2, free p j) :
    mass (T.biUnion segment) ≤ T.card * 100040 := by
  induction T using Finset.induction_on with
  | empty => simp [mass]
  | @insert r T hr ih =>
    have hu : (insert r T).biUnion segment = segment r ∪ T.biUnion segment := by
      ext e
      simp only [mem_biUnion, mem_insert, mem_union]
      constructor
      · rintro ⟨q,hq,h⟩
        rcases hq with rfl | hq
        · exact .inl h
        · exact .inr ⟨q,hq,h⟩
      · rintro (h|⟨q,hq,h⟩)
        · exact ⟨r,.inl rfl,h⟩
        · exact ⟨q,.inr hq,h⟩
    have h1 := ih (fun q hq => hz q (mem_insert_of_mem hq))
    have h2 : mass (segment r) ≤ 100040 := by
      have he : segment r ⊆ r.1.product r.2 := inter_subset_right
      apply le_trans (mass_le he)
      rw [mass_rect]
      exact rectangle certificate _ _ (hz r (mem_insert_self ..))
    rw [hu, card_insert_of_notMem hr]
    exact le_trans (mass_union _ _) (by omega)


theorem solution :
    let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
    let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
    let a : Finset (Fin 25) × Finset (Fin 30) := ({0, 1, 5, 6, 13, 23}, {2, 4, 7, 8, 12, 19, 23, 24, 28})
    let valid := fun r : Finset (Fin 25) × Finset (Fin 30) => (∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ (∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2)
    let R := Finset (Fin 25) × Finset (Fin 30)
    let box := fun S : Finset (Fin 25) => (S, Finset.univ.filter (fun j => ∀ i ∈ S, z i j))
    let B : Finset (Fin 25) := {3,10}
    let C : Finset (Fin 25) := {9,10,16,22}
    let H := (Finset.univ.filter (fun e : Fin 25 × Fin 30 => e.1 ≠ 10 ∧ z e.1 e.2)) \ (a.1.product a.2 ∪ B.product (box B).2 ∪ C.product (box C).2)
    let g := fun r : R => H ∩ r.1.product r.2
    ∀ T : Finset R, T.card ≤ 11 → (∀ r ∈ T, (10 : Fin 25) ∉ r.1 ∧ valid r) → H ⊆ T.biUnion g → T.card = 11 := by
  intro M z a valid R box B C H g T hT hv hcov
  have hh : mass Weight.H ≤ mass (T.biUnion segment) := mass_le hcov
  have hk := upper T (fun r hr => (hv r hr).2.1)
  rw [mass_full] at hh
  omega

end Weight

set_option maxHeartbeats 3200000 in
theorem OG.S0822f636f5ec845b5e2c4c2362519388 : let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]; let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false; let a : Finset (Fin 25) × Finset (Fin 30) := ({0, 1, 5, 6, 13, 23}, {2, 4, 7, 8, 12, 19, 23, 24, 28}); let valid := fun r : Finset (Fin 25) × Finset (Fin 30) => (∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ (∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2); let R := Finset (Fin 25) × Finset (Fin 30); let box := fun S : Finset (Fin 25) => (S, Finset.univ.filter (fun j => ∀ i ∈ S, z i j)); let B : Finset (Fin 25) := {3,10}; let C : Finset (Fin 25) := {9,10,16,22}; let H := (Finset.univ.filter (fun e : Fin 25 × Fin 30 => e.1 ≠ 10 ∧ z e.1 e.2)) \ (a.1.product a.2 ∪ B.product (box B).2 ∪ C.product (box C).2); let g := fun r : R => H ∩ r.1.product r.2; ∀ T : Finset R, T.card ≤ 11 → (∀ r ∈ T, (10 : Fin 25) ∉ r.1 ∧ valid r) → H ⊆ T.biUnion g → T.card = 11 := by
  exact Weight.solution
