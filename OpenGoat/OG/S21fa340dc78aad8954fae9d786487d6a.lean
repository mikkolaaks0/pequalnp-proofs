import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
A weight certificate for the remaining cells after three six-point ovals.
Every free rectangle of area a has weight at most 381 + 20*a.
The eleven pieces in the assertion cover weight 14454 in total.
-/
namespace Area54
open Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev P := Fin 25
abbrev J := Fin 30
abbrev Row := Finset P
abbrev Col := Finset J
abbrev X := P × J

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (p : P) (j : J) := (table.getD p.val 0).testBit j.val = false
instance (p : P) (j : J) : Decidable (free p j) := by unfold free; infer_instance

def weights : List (List ℕ) :=
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [25,0,0,32,0,29,0,0,0,39,33,0,0,50,43,27,0,44,51,0,27,0,34,0,0,0,43,70,0,35],
   [36,42,0,0,52,23,40,0,45,0,16,0,0,26,0,31,0,0,38,51,29,0,0,0,40,0,0,0,53,37],
   [17,32,40,0,24,18,29,26,0,36,24,29,27,0,22,22,26,27,0,20,21,35,31,0,28,0,38,40,21,25],
   [31,0,0,45,0,41,0,39,47,0,25,44,38,0,0,27,34,0,0,0,38,41,0,61,0,0,42,0,34,0],
   [0,42,0,34,0,27,34,0,0,0,41,47,0,0,39,25,38,0,44,0,31,0,45,0,0,38,0,61,0,41],
   [32,0,0,34,0,0,48,0,0,41,40,23,0,37,0,31,41,47,0,0,31,35,0,0,0,34,0,65,0,38],
   [19,34,0,33,31,25,0,30,35,35,0,23,32,20,33,14,32,30,17,0,13,25,27,0,28,22,0,20,36,27],
   [31,0,0,0,35,40,0,0,23,37,31,0,41,0,47,0,48,0,0,41,34,38,0,65,0,32,0,0,34,0],
   [27,0,0,34,0,33,0,43,0,50,27,51,0,0,44,29,0,0,0,39,0,35,0,70,43,25,0,0,32,0],
   [0,38,40,21,25,22,26,27,0,20,18,0,29,36,26,24,27,22,29,0,17,24,0,40,32,21,28,0,31,35],
   [22,0,20,36,27,14,32,30,17,0,25,35,0,35,30,0,32,33,23,20,19,31,33,0,34,13,28,0,27,25],
   [13,28,0,27,25,0,32,33,23,20,14,17,32,0,30,25,0,30,35,35,22,27,36,20,0,19,34,0,33,31],
   [29,40,0,0,0,16,0,0,0,26,31,38,0,51,0,23,40,0,45,0,0,37,53,0,0,36,42,0,0,52],
   [13,24,38,28,0,8,31,0,32,24,0,28,22,30,27,23,30,31,0,28,20,0,39,30,33,15,28,0,29,28],
   [0,0,0,53,37,31,0,0,38,51,23,45,40,0,0,16,0,0,0,26,36,52,0,0,42,29,40,0,0,0],
   [34,0,65,0,38,31,41,47,0,0,0,0,48,41,0,40,0,0,23,37,32,0,34,0,0,31,0,0,0,35],
   [21,28,0,31,35,24,27,22,29,0,22,0,26,20,27,18,29,26,0,36,0,25,21,40,38,17,32,40,0,24],
   [23,0,0,0,44,0,0,41,51,56,16,41,0,0,49,22,42,0,0,0,34,0,0,62,32,19,43,0,0,0],
   [34,32,62,0,0,16,0,49,41,0,22,0,42,0,0,0,0,41,51,56,19,0,0,0,43,23,0,0,0,44],
   [0,43,70,0,35,27,0,44,51,0,29,0,0,39,0,33,0,43,0,50,25,0,32,0,0,27,0,0,34,0],
   [38,0,61,0,41,25,38,0,44,0,27,0,34,0,0,41,0,39,47,0,0,0,34,0,42,31,0,0,45,0],
   [15,28,0,29,28,23,30,31,0,28,8,32,31,24,0,0,22,27,28,30,13,0,28,38,24,20,33,30,39,0],
   [19,43,0,0,0,22,42,0,0,0,0,51,0,56,41,16,0,49,41,0,23,44,0,0,0,34,32,62,0,0],
   [20,33,30,39,0,0,22,27,28,30,23,0,30,28,31,8,31,0,32,24,15,28,29,0,28,13,24,38,28,0]]
def cell (p : P) (j : J) : ℕ := (weights.getD p.val []).getD j.val 0

def pos (p : P) (j : J) := cell p j - 20
def neg (p : P) (j : J) := 20 - cell p j

def high : ℕ := 1353925261122292551829781692800138535524110150949553354169800198066103306015076908033925120480566234803096483409096537546956800
def positivePart (v : ℕ) :=
  let b := v &&& high
  (v &&& (b - (b >>> 13))) % 16383

abbrev WordP := ℕ × ℕ × ℕ
def test : List WordP → ℕ → ℕ → Bool
  | [], v, _ => decide (positivePart v ≤ 381)
  | w :: l, v, y =>
    if positivePart v ≤ 381 then true
    else test l (v - (w.1 &&& y)) y &&
      test l ((v - (w.2.1 &&& y)) &&& w.2.2) (y &&& w.2.2)

def descend (back : List WordP) : List WordP → ℕ → ℕ → ℕ → Bool
  | [], _, v, y => test back v y
  | w :: l, m, v, y =>
    if m%2 = 0 then descend back l (m/2) (v - (w.1 &&& y)) y
    else descend back l (m/2) ((v - (w.2.1 &&& y)) &&& w.2.2) (y &&& w.2.2)

theorem gather (front back : List WordP) (v y : ℕ)
    (h : ∀ m < 2 ^ front.length, descend back front m v y = true) :
    test (front ++ back) v y = true := by
  induction front generalizing v y with
  | nil => exact h 0 (by decide)
  | cons w ws ih =>
    rw [List.cons_append,test]
    split
    · rfl
    · rw [Bool.and_eq_true]
      constructor
      · apply ih
        intro m hm
        have h' := h (2*m) (by rw [List.length_cons, Nat.pow_succ]; omega)
        rw [descend, ite_eq_left (by omega : 2*m%2=0), show 2*m/2=m by omega] at h'
        exact h'
      · apply ih
        intro m hm
        have h' := h (2*m+1) (by rw [List.length_cons, Nat.pow_succ]; omega)
        rw [descend, ite_eq_right (by omega : ¬ (2*m+1)%2=0), show (2*m+1)/2=m by omega] at h'
        exact h'

def order : List P := [4,5,21,1,9,20,18,19,23,6,8,16,2,13,15,3,10,14,17,22,24,7,11,12]
def data : List WordP :=
  [(141216791034564802633547677810571348598540016051580712363045643634097215273560539101566412726569973465210112059344158731,3305279856264369977005623294740637342115352378129704957664955329471299730498039700353018934568417392022834543212389781012480,2707685248164858223730363917304944919018217250082124845356708928520117508189421579204717305091529729808794018708437369299664895),
   (3470543861390715405345743700372632262518313363819538512251698415654947726460094112317128654219779360522891257083751483932672,201738272477073362854347124923134603402966515170423774695577294980001783094179157437019545731471767872012333063602176020,2707685248164242642536907762345869443917889131587164965086723890385766346438143201545419003824369937954735723869370128929898496),
   (252172839656949898523010775222764576081640118662590962129556515330947996397521608879021317385242457808499547377607114770,3305279856265121464759339091512943374513280262152725451506063966833585402157334814265477950946949037717410619063428794613760,165263992197562149737978827008192728128414159085824585888482431058328832492278398508568481460977869148582234972106317119487),
   (2478959913747113850673330060351055543406115802963799115369957217784224187118891906780171195322051024614042849628466718965765,201738271725585606339040293428733028848284708140187594219739723218423187004695306967170231940081159260533099717711953920,2707685248164858223732657275936888082967685599189393783053960672732674843545129902241531380889762155571779817083365414905331711),
   (121042963035335310853261425833454400715689998196616786082862838436524295611651431496510758994765529362136000207458926599,3305279856265121464759338920644409488465561263508542806523560046329797925195514375383611817028427590408340579376189428531200,2707685248164242642536907762345869965335443641624049821464182874705478712002985199153407145424412375801306749184860888034705407),
   (141216790207893867987120016477270516640115751290773970371049476312604461317071000679113999773446742684808979543604183040,3305279856265121464762138772440665629737621315881673956746289755114226497115237825733495702308543620290160819357362841190420,165263992197562147444620195064507361109439997017656518357527960971175897726026554481827453610775554680255664196032063848448),
   (864263672140938030318716757627764591307428457339336384239213954015963097100273920585237151276924846702443102211,3305481594536095473159916778686869738122983177331309269158785999586647586403720396228943527459810454967831448116686789869568,2707519994259574285434293801218655730564570417302835191150043745972327794533929139528665406116517419425201407596218262541565951),
   (3966335812741491600595207329233721367355571375754199370016005914225243391605477376412411239659362921678049631119137222885390,201750585604009733329420044830534835858343983802147511296761036096289213102278933493922673517881203121718235357146775552,2707519994259574285434293801210112825351479915650226055021645716281046021213136487277912845330475531867134285297955513061867519),
   (25858017518668750182898876772439641778783001663089338312738613288928908298054704749319565002335543258126377357262848,3305481582222968534495943260666282687579543757722599951121548903001762379032193138185331648205588864821418772045305747603457,165263992197562149737978818464766097483402469599067760554380293288080778261514229742686172312380867260230638867223555342335),
   (2974751887260654334232467706142171389644468375474845748209783152069593663070337621295368645727339976799080294031120652042252,201738272477073362854347135352122228492930894694184121395319915253961828615495696706614094778343857394694680792604672000,2707685248164242642536907762337326538704796687265678076798724796218368932066854415102276315449518192682603218624227916535316479),
   (141216790207905335480584438244092749111179072954678234585654885272884753398930160199242015011274218862565551401137602571,3305279856265121464762138601572131743689904688514738779913656841813004479726362358749475162099196699969231725652774496829440,2707685248164242642534614403713926279968422725030224389861685084685410062859041073579260186309691859704502766712396229338202111),
   (2478959882963432271298167181020978764038044250009306239210300247598106523002800840573563325196469672441567560653245025091598,201750585604009736129100962123165898279909180601366098664321646611456772906636843580408546975247118323391289339412807680,2707519994259574285432000442586712566615105953296201269147359901785968036194146619933655940338399508438390884866117423423569919),
   (2809820735506903686108825073397765187800829714950641040796441767370891449773420752650904187454891512070334839902672156721168,12313878515869734871160948031747651572868259285520028169063044407169046326924237427367809913099915075013187672735744,2707685248164858223732657275928345177754593154986456284453349706174796984877148797370999600715402778396815962903703453209460735),
   (5288447750322815515300436709416739022586196587666864681483524753134074563434893486883693868428148563095423780657166714994697,201750584852476109641474329197895572420466071441349908608610884540362728435615355325663371604040652278947075272113913856,2707685238078560331376877087096487773470118446825645635944129028920877976769766764083918521234406423156942109779732696416649215),
   (751554271054819564063737626948709648575369895413105050242818962117825663245441111785735448239539902406128041984,3305481594536095470866418333575760463611223897682069283340635793340194573244485674366151218508293954646838650614638356791316,2707519994259574285434293661243153814044874094840805607979480668202144816417388084563883562116844469967678389117665696502759424),
   (826330060215200342314805968658887311104280853516528937434321316603154899787615407036554483336537246902694454929248271663104,45869972490680393105889224497788215421042114195861570594188127539427042399987434124334540297118469123473411,2707685248164858223732657135961386166447987334058479212043273621903960568674726598578313224011367143789029083322123028059389951),
   (2479070839013181908668917828978651123045675790386108383536940065119309655252803824579906928746728655356288175973031389462528,12313126936373274753847629655499542260947777731393548760372668741651094424731836886874363317125602809738855144488980,2707685238078560331376877087087944346839469550035523863424227030047617977717565659450976429016484355217231886072578189582909440),
   (1322202719803074304236350635679511709805778411333585397104467899148994488877627696841882006395421411848044749297070221885440,12313126947840767833787558225922726395269495296439199901785386367359465183825089999304940553230064587773736866807815,2707685238078560331376877087096487252052563936670211389879281920282454290629654856088641902769843405221709665793764411505115135),
   (661055981103826455503602521564160395160930440635734792251882011686975969292475683298082529315314548215369220741758869176321,201738271725546614062716655527270173998072160580298441672636192121861114485634678461774263319697521508633620216398479360,2707519994259574285434293801218656251982126869771470075381946653968898205232796920690518449124254781318825568058863905249689599),
   (191657515191227791302949461831013186819253282490605732919432727588447332118757805572830573468442826489065628507282997248,3305279843951242994759576540163855835729364701593888158808990749750287896556507558141052117821686969068692255086235032223749,165263992197562149737978827007671310575846672529330680642433332839189026301012884940656301542840762915425097116170475012095),
   (80706390654765355791423629972536668909596819503714568863063098933542294812238281452853612620878403149898078209989361664,3305279843951243010814067022973318654100289617998888655153309016276811976370578528277431240989290027687039778158227704774656,165263992197562149737838851505754790877581660171385037866421986767951580526968275220825228034184243984976826769621100003327),
   (1157009336000315484540822388360481960881801363742325025787008428944715362119953368994911788230525775075695378767275951882240,751533626487797511887507477380233139775412443944998325789218843343525907531193838117477038722155851725620117505,2707685248164242642536907622370367527398188924024500366221592915880294466189965909843449245510946920272206532075571314289541119),
   (826390569383215301049197366390178295186870955939739898244462445471395826838121715888730551666326876571018480568786208423938,12313126952427765236646663486245374841695989330231528548126141294032505414423294729609643002156213956233717105360896,2707685238078560331376876947120985335532865671776424543173752008607794342977101874323927818685154392381013095600920557344800767),
   (1818035044050331321483126900386964803292300078071470498177477302861028284515105128406165629670895860096515706489226410459136,12313126938669573050754993798168897012240216018703868063116801520019679968457096548752607602914821496904668866936839,2707685238078560331374583728464544088103097530231827440022154152419035638289512449209992072192147906192172110274326587754151935)]

def init : ℕ := 1386484244771734445590107212008011085590208422581900076832083874423134566376420498773527027116977944803470381695711287197294715
def allMask : ℕ := 2707685248164858261307045101702230179137145581421695874189921465443966120903931272499975005961073806735733604454495675614232575
def part (m : ℕ) := descend (data.drop 9) (data.take 9) m init allMask

def slice0 : List ℕ := [0]
theorem slice0_ok : slice0.all part = true := by decide +kernel

def slice1 : List ℕ := [1]
theorem slice1_ok : slice1.all part = true := by decide +kernel

def slice2 : List ℕ := [2,3]
theorem slice2_ok : slice2.all part = true := by decide +kernel

def slice3 : List ℕ := [4,5]
theorem slice3_ok : slice3.all part = true := by decide +kernel

def slice4 : List ℕ := [6,7]
theorem slice4_ok : slice4.all part = true := by decide +kernel

def slice5 : List ℕ := [8,9,10]
theorem slice5_ok : slice5.all part = true := by decide +kernel

def slice6 : List ℕ := [11,12,13,14,15]
theorem slice6_ok : slice6.all part = true := by decide +kernel

def slice7 : List ℕ := [16,17,18]
theorem slice7_ok : slice7.all part = true := by decide +kernel

def slice8 : List ℕ := [19,20,21,22,23]
theorem slice8_ok : slice8.all part = true := by decide +kernel

def slice9 : List ℕ := [24,25,26,27,28,29,30,31]
theorem slice9_ok : slice9.all part = true := by decide +kernel

def slice10 : List ℕ := [32,33,34]
theorem slice10_ok : slice10.all part = true := by decide +kernel

def slice11 : List ℕ := [35,36,37,38,39,40]
theorem slice11_ok : slice11.all part = true := by decide +kernel

def slice12 : List ℕ := [41,42,43,44,45,46,47,48]
theorem slice12_ok : slice12.all part = true := by decide +kernel

def slice13 : List ℕ := [49,50,51,52,53,54,55,56,57,58]
theorem slice13_ok : slice13.all part = true := by decide +kernel

def slice14 : List ℕ := [59,60,61,62,63,64,65]
theorem slice14_ok : slice14.all part = true := by decide +kernel

def slice15 : List ℕ := [66,67,68,69]
theorem slice15_ok : slice15.all part = true := by decide +kernel

def slice16 : List ℕ := [70,71,72,73,74,75,76,77,78,79]
theorem slice16_ok : slice16.all part = true := by decide +kernel

def slice17 : List ℕ := [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95]
theorem slice17_ok : slice17.all part = true := by decide +kernel

def slice18 : List ℕ := [96,97,98,99,100,101,102,103]
theorem slice18_ok : slice18.all part = true := by decide +kernel

def slice19 : List ℕ := [104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
theorem slice19_ok : slice19.all part = true := by decide +kernel

def slice20 : List ℕ := [128,129]
theorem slice20_ok : slice20.all part = true := by decide +kernel

def slice21 : List ℕ := [130,131,132,133,134,135]
theorem slice21_ok : slice21.all part = true := by decide +kernel

def slice22 : List ℕ := [136,137,138,139,140,141,142,143]
theorem slice22_ok : slice22.all part = true := by decide +kernel

def slice23 : List ℕ := [144,145,146,147,148,149,150,151,152]
theorem slice23_ok : slice23.all part = true := by decide +kernel

def slice24 : List ℕ := [153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172]
theorem slice24_ok : slice24.all part = true := by decide +kernel

def slice25 : List ℕ := [173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193]
theorem slice25_ok : slice25.all part = true := by decide +kernel

def slice26 : List ℕ := [194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209]
theorem slice26_ok : slice26.all part = true := by decide +kernel

def slice27 : List ℕ := [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243]
theorem slice27_ok : slice27.all part = true := by decide +kernel

def slice28 : List ℕ := [244,245,246,247,248,249,250,251,252,253,254,255,256,257]
theorem slice28_ok : slice28.all part = true := by decide +kernel

def slice29 : List ℕ := [258,259,260,261,262,263]
theorem slice29_ok : slice29.all part = true := by decide +kernel

def slice30 : List ℕ := [264,265,266,267,268,269,270,271,272,273]
theorem slice30_ok : slice30.all part = true := by decide +kernel

def slice31 : List ℕ := [274,275,276,277,278,279,280,281,282,283,284,285,286,287]
theorem slice31_ok : slice31.all part = true := by decide +kernel

def slice32 : List ℕ := [288,289,290,291,292,293,294,295,296]
theorem slice32_ok : slice32.all part = true := by decide +kernel

def slice33 : List ℕ := [297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319]
theorem slice33_ok : slice33.all part = true := by decide +kernel

def slice34 : List ℕ := [320,321,322,323,324,325,326,327,328,329,330,331]
theorem slice34_ok : slice34.all part = true := by decide +kernel

def slice35 : List ℕ := [332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359]
theorem slice35_ok : slice35.all part = true := by decide +kernel

def slice36 : List ℕ := [360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387]
theorem slice36_ok : slice36.all part = true := by decide +kernel

def slice37 : List ℕ := [388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406]
theorem slice37_ok : slice37.all part = true := by decide +kernel

def slice38 : List ℕ := [407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448]
theorem slice38_ok : slice38.all part = true := by decide +kernel

def slice39 : List ℕ := [449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511]
theorem slice39_ok : slice39.all part = true := by decide +kernel

def groups := slice0 ++ slice1 ++ slice2 ++ slice3 ++ slice4 ++ slice5 ++ slice6 ++ slice7 ++ slice8 ++ slice9 ++ slice10 ++ slice11 ++ slice12 ++ slice13 ++ slice14 ++ slice15 ++ slice16 ++ slice17 ++ slice18 ++ slice19 ++ slice20 ++ slice21 ++ slice22 ++ slice23 ++ slice24 ++ slice25 ++ slice26 ++ slice27 ++ slice28 ++ slice29 ++ slice30 ++ slice31 ++ slice32 ++ slice33 ++ slice34 ++ slice35 ++ slice36 ++ slice37 ++ slice38 ++ slice39
theorem groups_ok : groups.all part = true := by
  simp only [groups,List.all_append,Bool.and_true,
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
    slice10_ok,
    slice11_ok,
    slice12_ok,
    slice13_ok,
    slice14_ok,
    slice15_ok,
    slice16_ok,
    slice17_ok,
    slice18_ok,
    slice19_ok,
    slice20_ok,
    slice21_ok,
    slice22_ok,
    slice23_ok,
    slice24_ok,
    slice25_ok,
    slice26_ok,
    slice27_ok,
    slice28_ok,
    slice29_ok,
    slice30_ok,
    slice31_ok,
    slice32_ok,
    slice33_ok,
    slice34_ok,
    slice35_ok,
    slice36_ok,
    slice37_ok,
    slice38_ok,
    slice39_ok]

theorem certificate : test data init allMask = true := by
  have hn : (data.take 9).length = 9 := by decide +kernel
  have he : groups = List.range 512 := by decide +kernel
  have hh : ∀ m < 2 ^ (data.take 9).length, part m = true := by
    intro m hm
    rw [hn] at hm
    apply List.all_eq_true.mp groups_ok
    rw [he]
    exact List.mem_range.mpr hm
  have hc := gather (data.take 9) (data.drop 9) init allMask hh
  rwa [List.take_append_drop] at hc


/- A lane stores the upper score plus 8192, in radix 16384.
   No lane borrows from its neighbour.  The high bits give a mask
   selecting exactly the nonnegative scores. -/
def base : ℕ := 16384
def modulus : ℕ := 16383

def put (f : J → ℕ) : List J → ℕ
  | [] => 0
  | j :: js => f j + base * put f js

def pack (f : J → ℕ) := put f (List.finRange 30)
def shade (D : Finset J) (j : J) : ℕ := if j ∈ D then modulus else 0
def mask (D : Finset J) := pack (shade D)
def clip (D : Finset J) (f : J → ℕ) (j : J) : ℕ := if j ∈ D then f j else 0

theorem low_bit (a b k : ℕ) (ha : a < base) (hk : k < 14) :
    (a + base*b).testBit k = a.testBit k := by
  have hm : (a + base*b) % 2^14 = a := by
    change (a + base*b) % base = a
    unfold base at *
    omega
  have h := Nat.testBit_mod_two_pow (a + base*b) 14 k
  rw [hm, decide_eq_true hk, Bool.true_and] at h
  exact h.symm

theorem high_bit (a b k : ℕ) (ha : a < base) (hk : 14 ≤ k) :
    (a + base*b).testBit k = b.testBit (k-14) := by
  have hm : (a + base*b) >>> 14 = b := by
    rw [Nat.shiftRight_eq_div_pow]
    change (a + base*b) / base = b
    unfold base at *
    omega
  have h := congrArg (fun x : ℕ => x.testBit (k-14)) hm
  simpa [Nat.testBit_shiftRight, show 14+(k-14)=k by omega,
    show k-14+14=k by omega] using h



theorem land_digit (a b c x y : ℕ) (ha : a < base) (hb : b < base) (hc : c < base)
    (he : a &&& b = c) :
    (a + base*x) &&& (b + base*y) = c + base*(x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 14
  · rw [low_bit _ _ _ ha hk,low_bit _ _ _ hb hk,low_bit _ _ _ hc hk,
      ← Nat.testBit_and,he]
  · have hl : 14 ≤ k := by omega
    rw [high_bit _ _ _ ha hl,high_bit _ _ _ hb hl,high_bit _ _ _ hc hl,
      Nat.testBit_and]

theorem pack_and (f g h : J → ℕ) (hf : ∀ j, f j < base) (hg : ∀ j, g j < base)
    (hh : ∀ j, h j < base) (he : ∀ j, f j &&& g j = h j) :
    pack f &&& pack g = pack h := by
  unfold pack
  induction List.finRange 30 with
  | nil => simp [put]
  | cons j js ih =>
    rw [put,put,put,land_digit _ _ _ _ _ (hf j) (hg j) (hh j) (he j),ih]

theorem pack_scale (n : ℕ) (f : J → ℕ) : pack (fun j => n*f j) = n*pack f := by
  unfold pack
  induction List.finRange 30 with
  | nil => simp [put]
  | cons j js ih =>
    rw [put,put,ih]
    ring

theorem pack_add (f g : J → ℕ) :
    pack (fun j => f j + g j) = pack f + pack g := by
  unfold pack
  induction (List.finRange 30) with
  | nil => rfl
  | cons j js ih =>
    rw [put, put, put, ih]
    ring

theorem put_mod (f : J → ℕ) (l : List J) (hl : l.Nodup) :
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



def tag (n : ℕ) := if 8192 ≤ n then 1 else 0

def lane (n : ℕ) :=
  n &&& 8192 = 8192*tag n ∧
  n &&& (8191*tag n) = n - 8192 ∧
  n &&& modulus = n
instance (n : ℕ) : Decidable (lane n) := by unfold lane; infer_instance

theorem lane_ok (n : ℕ) (hn : n < base) : lane n := by
  have ht : ∀ i j : Fin 128, lane (128*i.val+j.val) := by decide +kernel
  unfold base at hn
  have h := ht ⟨n/128,by omega⟩ ⟨n%128,by omega⟩
  change lane (128*(n/128)+n%128) at h
  rwa [show 128*(n/128)+n%128=n by omega] at h

theorem shade_lt (D : Col) (j : J) : shade D j < base := by
  unfold shade
  split <;> decide

theorem clip_lt (D : Col) (f : J → ℕ) (hf : ∀ j, f j < base) (j : J) :
    clip D f j < base := by
  unfold clip
  split
  · exact hf j
  · decide

theorem and_pack (f : J → ℕ) (D : Col) (hf : ∀ j, f j < base) :
    pack f &&& mask D = pack (clip D f) := by
  apply pack_and _ _ _ hf (shade_lt D) (clip_lt D f hf)
  intro j
  by_cases hj : j ∈ D
  · simp only [shade,clip,hj,ite_true]
    exact (lane_ok _ (hf j)).2.2
  · simp [shade,clip,hj]

theorem high_ok : high = pack (fun _ => 8192) := by decide +kernel

theorem high_mask (f : J → ℕ) (hf : ∀ j, f j < base) :
    pack f &&& high = 8192 * pack (fun j => tag (f j)) := by
  rw [high_ok,← pack_scale]
  apply pack_and _ _ _ hf (fun _ => by decide)
  · intro j
    unfold tag
    split <;> decide
  · exact fun j => (lane_ok _ (hf j)).1

theorem bit_filter (f : J → ℕ) (hf : ∀ j, f j < base) :
    positivePart (pack f) = pack (fun j => f j - 8192) % modulus := by
  have he (k : ℕ) : 8192*k - ((8192*k) >>> 13) = 8191*k := by
    rw [Nat.shiftRight_eq_div_pow]
    change 8192*k - 8192*k/8192 = 8191*k
    omega
  change (pack f &&& ((pack f &&& high) - ((pack f &&& high) >>> 13))) % modulus = _
  rw [high_mask f hf,he,← pack_scale]
  apply congrArg (fun x : ℕ => x % modulus)
  apply pack_and _ _ _ hf
  · intro j
    unfold tag
    split <;> decide
  · intro j
    exact lt_of_le_of_lt (Nat.sub_le _ _) (hf j)
  · exact fun j => (lane_ok _ (hf j)).2.1

theorem decode (f : J → ℕ) (hf : ∀ j, f j < base)
    (ht : (∑ j, (f j-8192)) < modulus) :
    positivePart (pack f) = ∑ j, (f j-8192) := by
  have hn : (List.finRange 30).Nodup := by decide +kernel
  have hu : (List.finRange 30).toFinset = univ := by decide +kernel
  rw [bit_filter f hf,pack,put_mod _ _ hn,hu,Nat.mod_eq_of_lt ht]


/- U contains every row still available, while A comprises those already
   included.  A positive term is removed when a row is ruled out.
   A negative term is added only when a row has to be present. -/
def bonus (U : Row) (j : J) := ∑ p ∈ U, pos p j
def debit (A : Row) (j : J) := ∑ p ∈ A, neg p j
def upper (U A : Row) (j : J) := 8192 + bonus U j - debit A j
def val (U A : Row) (D : Col) := pack (clip D (upper U A))
def freeLines (p : P) := univ.filter (free p)
def wordP (p : P) : WordP := (pack (pos p),pack (neg p),mask (freeLines p))
def weight (S : Finset X) := ∑ x ∈ S, cell x.1 x.2

theorem digits : ∀ p : P, ∀ j : J, pos p j < base ∧ neg p j < base :=
  by decide +kernel

theorem bonus_total : (∑ j, bonus univ j) < 8192 := by decide +kernel

theorem bonus_mono {U V : Row} (h : U ⊆ V) (j : J) : bonus U j ≤ bonus V j :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem debit_mono {A T : Row} (h : A ⊆ T) (j : J) : debit A j ≤ debit T j :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem debit_le (A : Row) (j : J) : debit A j ≤ 8192 := by
  have he : ∀ j : J, debit univ j ≤ 8192 := by decide +kernel
  exact le_trans (debit_mono (subset_univ A) j) (he j)

theorem upper_lt (U A : Row) (j : J) : upper U A j < base := by
  have h := le_trans (bonus_mono (subset_univ U) j)
    (single_le_sum (f:=bonus univ) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hh := bonus_total
  unfold base upper
  omega

theorem decode_val (U A : Row) (D : Col) :
    positivePart (val U A D) = ∑ j ∈ D, (upper U A j - 8192) := by
  have he : (∑ j, (clip D (upper U A) j - 8192)) < modulus := by
    refine lt_of_le_of_lt (b:=∑ j, bonus univ j) (sum_le_sum ?_) ?_
    · intro j _
      have h := bonus_mono (subset_univ U) j
      unfold clip upper
      split <;> omega
    · exact lt_of_lt_of_le bonus_total (by decide)
  rw [val,decode _ (clip_lt D _ (upper_lt U A)) he]
  have hD : univ.filter (fun j => j ∈ D) = D := by ext; simp
  have hw (j : J) : clip D (upper U A) j - 8192 =
      if j ∈ D then upper U A j - 8192 else 0 := by
    by_cases h : j ∈ D <;> simp [clip,h]
  simp only [hw,← sum_filter,hD]

theorem single_bound (U A T : Row) (ha : A ⊆ T) (hu : T ⊆ U) (j : J) :
    (∑ p ∈ T, cell p j) ≤ (upper U A j - 8192) + T.card * 20 := by
  have he : (∑ p ∈ T, cell p j) + debit T j = bonus T j + T.card * 20 := by
    have hh : T.card * 20 = ∑ _p ∈ T, (20 : ℕ) := by simp
    rw [hh,debit,bonus,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold neg pos
    omega
  have hb := bonus_mono hu j
  have hd := debit_mono ha j
  unfold upper
  omega

theorem enough (U A T : Row) (D C : Col) (ha : A ⊆ T) (hu : T ⊆ U)
    (hd : C ⊆ D) (hh : positivePart (val U A D) ≤ 381) :
    weight (T.product C) ≤ 381 + 20 * (T.product C).card := by
  rw [decode_val] at hh
  have he : (∑ j ∈ C, (upper U A j - 8192)) ≤ 381 :=
    le_trans (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => Nat.zero_le _)) hh
  change weight (T ×ˢ C) ≤ 381 + 20 * (T ×ˢ C).card
  rw [weight, sum_product, sum_comm, card_product]
  have hx := sum_le_sum (s:=C) (fun j _ => single_bound U A T ha hu j)
  rw [sum_add_distrib] at hx
  have hs : (∑ _j ∈ C, T.card * 20) = 20 * (T.card*C.card) := by
    simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  rw [hs] at hx
  exact le_trans hx (Nat.add_le_add he le_rfl)


theorem erase_val (U A : Row) (D : Col) (p : P) (hp : p ∈ U) :
    val U A D - ((wordP p).1 &&& mask D) = val (U.erase p) A D := by
  have he : clip D (upper U A) =
      fun j => clip D (upper (U.erase p) A) j + clip D (pos p) j := by
    funext j
    by_cases hj : j ∈ D
    · have h : bonus (U.erase p) j + pos p j = bonus U j :=
        sum_erase_add _ (fun q => pos q j) hp
      have hd := debit_le A j
      simp only [clip,hj,ite_true,upper]
      omega
    · simp [clip,hj]
  change pack (clip D (upper U A)) - (pack (pos p) &&& mask D) =
      pack (clip D (upper (U.erase p) A))
  rw [and_pack _ _ (fun j => (digits p j).1),he,pack_add,Nat.add_sub_cancel]

theorem insert_val (U A : Row) (D : Col) (p : P) (hp : p ∉ A) :
    val U A D - ((wordP p).2.1 &&& mask D) = val U (insert p A) D := by
  have he : clip D (upper U A) =
      fun j => clip D (upper U (insert p A)) j + clip D (neg p) j := by
    funext j
    by_cases hj : j ∈ D
    · have h : debit (insert p A) j = neg p j + debit A j :=
        sum_insert hp
      have hd := debit_le (insert p A) j
      simp only [clip,hj,ite_true,upper]
      omega
    · simp [clip,hj]
  change pack (clip D (upper U A)) - (pack (neg p) &&& mask D) =
      pack (clip D (upper U (insert p A)))
  rw [and_pack _ _ (fun j => (digits p j).2),he,pack_add,Nat.add_sub_cancel]

theorem narrow_val (U A : Row) (D : Col) (p : P) :
    val U A D &&& (wordP p).2.2 = val U A (D ∩ freeLines p) := by
  change pack (clip D (upper U A)) &&& mask (freeLines p) = pack (clip (D ∩ freeLines p) (upper U A))
  rw [and_pack _ _ (clip_lt D _ (upper_lt U A))]
  apply congrArg pack
  funext j
  by_cases hj : j ∈ freeLines p <;> simp [clip,hj]

theorem narrow_mask (D : Col) (p : P) :
    mask D &&& (wordP p).2.2 = mask (D ∩ freeLines p) := by
  change pack (shade D) &&& mask (freeLines p) = pack (shade (D ∩ freeLines p))
  rw [and_pack _ _ (shade_lt D)]
  apply congrArg pack
  funext j
  by_cases hj : j ∈ freeLines p <;> simp [clip,shade,hj]

theorem sound (T : Row) (C : Col) (hz : ∀ p ∈ T, ∀ j ∈ C, free p j)
    (l : List P) (U A : Row) (D : Col) (ha : A ⊆ T) (hu : T ⊆ U) (hd : C ⊆ D)
    (hn : l.Nodup) (hl : ∀ p ∈ l, p ∈ U ∧ p ∉ A)
    (hc : test (l.map wordP) (val U A D) (mask D) = true) :
    weight (T.product C) ≤ 381 + 20 * (T.product C).card := by
  induction l generalizing U A D with
  | nil =>
    simp only [List.map_nil,test,decide_eq_true_eq] at hc
    exact enough U A T D C ha hu hd hc
  | cons p l ih =>
    obtain ⟨hp,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hU,hA⟩ := hl p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ l, q ∈ U ∧ q ∉ A := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons,test] at hc
    split at hc
    next h => exact enough U A T D C ha hu hd h
    next _ =>
      rw [Bool.and_eq_true] at hc
      obtain ⟨left,right⟩ := hc
      by_cases hx : p ∈ T
      · rw [insert_val _ _ _ _ hA,narrow_val,narrow_mask] at right
        have hD : C ⊆ D ∩ freeLines p := fun j hj =>
          mem_inter.mpr ⟨hd hj,mem_filter.mpr ⟨mem_univ _,hz p hx j hj⟩⟩
        refine ih _ _ _ (insert_subset hx ha) hu hD hn ?_ right
        intro q hq
        have hh := hrest q hq
        refine ⟨hh.1,?_⟩
        intro he
        exact hh.2 ((mem_insert.mp he).resolve_left (fun h => hp (h ▸ hq)))
      · rw [erase_val _ _ _ _ hU] at left
        have hU' : T ⊆ U.erase p := fun q hq =>
          mem_erase.mpr ⟨fun h => hx (h ▸ hq),hu hq⟩
        refine ih _ _ _ ha hU' hd hn ?_ left
        intro q hq
        have hh := hrest q hq
        exact ⟨mem_erase.mpr ⟨fun h => hp (h ▸ hq),hh.1⟩,hh.2⟩

theorem cap (hc : test data init allMask = true)
    (T : Row) (C : Col) (hz : ∀ p ∈ T, ∀ j ∈ C, free p j) :
    weight (T.product C) ≤ 381 + 20 * (T.product C).card := by
  have he : order.map wordP = data ∧ val univ ∅ univ = init ∧ mask univ = allMask :=
    by decide +kernel
  refine sound T C hz order univ ∅ univ (empty_subset _) (subset_univ _) (subset_univ _)
    (by decide +kernel) (by simp) ?_
  rwa [he.1,he.2.1,he.2.2]


def cols (T : Row) : Col := univ.filter (fun j => ∀ p ∈ T, free p j)
def box (T : Row) := T.product (cols T)
def H : Finset X := (univ.filter (fun x : X => free x.1 x.2)) \
  (box {0,1,5,6,13,23} ∪ box {0,4,8,9,15,18} ∪ box {0,2,16,19,20,21})
def gap (V : Finset Row) := H \ V.biUnion box
def privatePart (V : Finset Row) (r : Row) := (H ∩ box r) \ (V.erase r).biUnion box
def footprint (S : Finset X) := (S.image Prod.fst).card * (S.image Prod.snd).card
def piece (V : Finset Row) (c : X → Bool) (k : Bool) :=
  (gap V).filter fun x => c x = k

theorem total : weight H = 14454 := by
  have hs : ∀ p : P, ∀ j : J, cell p j ≠ 0 →
      free p j ∧
      ¬ (p ∈ ({0,1,5,6,13,23} : Row) ∧ j ∈ cols {0,1,5,6,13,23}) ∧
      ¬ (p ∈ ({0,4,8,9,15,18} : Row) ∧ j ∈ cols {0,4,8,9,15,18}) ∧
      ¬ (p ∈ ({0,2,16,19,20,21} : Row) ∧ j ∈ cols {0,2,16,19,20,21}) :=
    by decide +kernel
  have he : weight H = weight univ := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    by_contra hn
    obtain ⟨hz,ha,hb,hc⟩ := hs x.1 x.2 hn
    apply hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,fun h => by
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · exact ha (mem_product.mp h)
        · exact hb (mem_product.mp h)
      · exact hc (mem_product.mp h)⟩
  rw [he]
  decide +kernel

theorem weight_mono {E F : Finset X} (h : E ⊆ F) : weight E ≤ weight F :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem weight_union (E F : Finset X) : weight (E ∪ F) ≤ weight E + weight F := by
  have h : weight (E ∪ F) + weight (E ∩ F) = weight E + weight F :=
    sum_union_inter (s₁:=E) (s₂:=F) (f:=fun x : X => cell x.1 x.2)
  omega

theorem corners (hc : test data init allMask = true)
    (S : Finset X) (h : ∀ x ∈ S, ∀ y ∈ S, free x.1 y.2) :
    weight S ≤ 381 + 20 * footprint S := by
  have hz : ∀ p ∈ S.image Prod.fst, ∀ j ∈ S.image Prod.snd, free p j := by
    intro p hp j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact h x hx y hy
  have he : S ⊆ (S.image Prod.fst).product (S.image Prod.snd) := fun x hx =>
    mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  have ht := cap hc _ _ hz
  change weight ((S.image Prod.fst) ×ˢ (S.image Prod.snd)) ≤
      381 + 20 * ((S.image Prod.fst) ×ˢ (S.image Prod.snd)).card at ht
  rw [card_product] at ht
  exact le_trans (weight_mono he) ht

theorem family (hc : test data init allMask = true) (V : Finset Row) :
    weight (V.biUnion box) ≤ 381 * V.card + 20 * (∑ T ∈ V, (box T).card) := by
  induction V using Finset.induction_on with
  | empty => simp [weight]
  | @insert T V hn ih =>
    have he : (insert T V).biUnion box = box T ∪ V.biUnion box := by
      ext x
      simp only [mem_biUnion,mem_insert,mem_union]
      constructor
      · rintro ⟨t,ht,hx⟩
        rcases ht with rfl|h
        · exact .inl hx
        · exact .inr ⟨t,h,hx⟩
      · rintro (h|⟨t,ht,hx⟩)
        · exact ⟨T,.inl rfl,h⟩
        · exact ⟨t,.inr ht,hx⟩
    rw [he,card_insert_of_notMem hn,sum_insert hn]
    have h : weight (box T) ≤ 381 + 20 * (box T).card :=
      cap hc T (cols T) (fun p hp j hj => (mem_filter.mp hj).2 p hp)
    have hu := weight_union (box T) (V.biUnion box)
    omega


theorem combine (hc : test data init allMask = true)
    (V : Finset Row) (hv : V.card = 9) (c : X → Bool)
    (h : ∀ x ∈ gap V, ∀ y ∈ gap V, c x = c y → free x.1 y.2)
    (r : Row) (hr : r ∈ V) :
    512 + (box r).card ≤ (∑ T ∈ V, (box T).card) + footprint (privatePart V r) +
      (∑ k : Bool, footprint (piece V c k)) := by
  have hall : H ⊆ ((V.erase r).biUnion box ∪ privatePart V r) ∪
      (piece V c false ∪ piece V c true) := by
    intro x hx
    by_cases he : x ∈ (V.erase r).biUnion box
    · exact mem_union_left _ (mem_union_left _ he)
    by_cases hb : x ∈ V.biUnion box
    · obtain ⟨t,ht,htx⟩ := mem_biUnion.mp hb
      have ht' : t = r := by
        by_contra hn
        exact he (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨hn,ht⟩,htx⟩)
      subst t
      exact mem_union_left _ (mem_union_right _
        (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,htx⟩,he⟩))
    · have hgap : x ∈ gap V := mem_sdiff.mpr ⟨hx,hb⟩
      cases hu : c x with
      | false => exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hgap,hu⟩))
      | true => exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hgap,hu⟩))
  have hpriv := corners hc (privatePart V r) (by
    intro x hx y hy
    have h₁ := (mem_product.mp (mem_inter.mp (mem_sdiff.mp hx).1).2).1
    have h₂ := (mem_product.mp (mem_inter.mp (mem_sdiff.mp hy).1).2).2
    exact (mem_filter.mp h₂).2 x.1 h₁)
  have hc' (k : Bool) := corners hc (piece V c k) (by
    intro x hx y hy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    exact h x hx y hy (h₁.trans h₂.symm))
  have hv' := family hc (V.erase r)
  rw [card_erase_of_mem hr,hv] at hv'
  have ha := le_trans (weight_union _ _) (Nat.add_le_add hv' hpriv)
  have hb := le_trans (weight_union _ _) (Nat.add_le_add (hc' false) (hc' true))
  have ht := le_trans (weight_mono hall)
    (le_trans (weight_union _ _) (Nat.add_le_add ha hb))
  rw [total] at ht
  have hs : (∑ t ∈ V.erase r, (box t).card) + (box r).card =
      ∑ t ∈ V, (box t).card := sum_erase_add _ (fun t => (box t).card) hr
  rw [show (univ : Finset Bool) = {false,true} by decide,
    sum_insert (by decide : false ∉ ({true} : Finset Bool)),sum_singleton]
  omega


theorem solution :
    let M:List ℕ:=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let z:=fun (i:Fin 25) (j:Fin 30)=>(M.getD i.val 0).testBit j.val=false
    let X:=Fin 25 × Fin 30
    let U:=Finset (Fin 25)
    let f:=fun S:U=>S.product (Finset.univ.filter fun j=>∀i∈S,z i j)
    let H:=(Finset.univ.filter fun x:X=>z x.1 x.2) \ (f {0,1,5,6,13,23}∪f {0,4,8,9,15,18}∪f {0,2,16,19,20,21})
    let ok:=fun (V:Finset U)(c:X→Bool)=>let G:=H \ V.biUnion f;∀x∈G,∀y∈G,c x=c y→z x.1 y.2
    let N:=fun (V:Finset U)(r:U)=>(H∩f r) \ (V.erase r).biUnion f
    let m:=fun S:Finset X=>(S.image Prod.fst).card*(S.image Prod.snd).card
    let paid:=fun V:Finset U=>∀c,ok V c→let G:=H \ V.biUnion f;
     ∀r∈V,512+(f r).card≤(∑t∈V,(f t).card)+m (N V r)+(∑k:Bool,m (G.filter fun x=>c x=k));
    ∀V:Finset U,V.card=9→paid V := by
  intro M z X₀ U f H₀ ok N m paid V hv c hm G r hr
  exact combine certificate V hv c hm r hr

end Area54

set_option maxHeartbeats 3200000 in
theorem OG.S21fa340dc78aad8954fae9d786487d6a : let M:List ℕ:=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z:=fun (i:Fin 25) (j:Fin 30)=>(M.getD i.val 0).testBit j.val=false
let X:=Fin 25 × Fin 30
let U:=Finset (Fin 25)
let f:=fun S:U=>S.product (Finset.univ.filter fun j=>∀i∈S,z i j)
let H:=(Finset.univ.filter fun x:X=>z x.1 x.2) \ (f {0,1,5,6,13,23}∪f {0,4,8,9,15,18}∪f {0,2,16,19,20,21})
let ok:=fun (V:Finset U)(c:X→Bool)=>let G:=H \ V.biUnion f;∀x∈G,∀y∈G,c x=c y→z x.1 y.2
let N:=fun (V:Finset U)(r:U)=>(H∩f r) \ (V.erase r).biUnion f
let m:=fun S:Finset X=>(S.image Prod.fst).card*(S.image Prod.snd).card
let paid:=fun V:Finset U=>∀c,ok V c→let G:=H \ V.biUnion f;
 ∀r∈V,512+(f r).card≤(∑t∈V,(f t).card)+m (N V r)+(∑k:Bool,m (G.filter fun x=>c x=k));
∀V:Finset U,V.card=9→paid V := by
  exact Area54.solution
