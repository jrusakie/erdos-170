module

public import Ruler170.FocusFlow

/-! Evaluación directa de una trayectoria. Son las mismas comprobaciones de
`Move.link`, escritas sobre naturales y con una sola lectura de cada fila.
FocusQuickSound demuestra que aceptar aquí implica aceptar allí. -/

@[expose] public section
namespace Ruler170.Focus.Lite.Quick

/-- Columnas y constantes de cada tono, en un árbol de búsqueda por índice. -/
inductive Bank where
  | leaf (x y tax up down den : Nat)
  | node (m : Nat) (l r : Bank)

/-- Una zona con sus coordenadas desplazadas en `R`. -/
inductive Cell where
  | mk (l h p q r s : Nat)

/-- Escalones `a` sobre los cuartos de nodo anteriores a `k`. -/
inductive Steps where
  | nil
  | cons (a k : Nat) (t : Steps)

abbrev Zones := Nat → Cell
abbrev Books := Nat → Int

local macro "h63" : term => `(nat_lit 9223372036854775808)
local macro "w64" : term => `(nat_lit 18446744073709551616)
local macro "r14" : term => `(nat_lit 100000000000000)
local macro "r28" : term => `(nat_lit 10000000000000000000000000000)
/-- `x` si se cumple `t`, `y` si no. -/
local macro "pickN " t:term:max ppSpace x:term:max ppSpace y:term:max : term =>
  `(@Bool.rec (fun _ ↦ Nat) $y $x $t)
local macro "pickB " t:term:max ppSpace x:term:max ppSpace y:term:max : term =>
  `(@Bool.rec (fun _ ↦ Bool) $y $x $t)
local macro "need " t:term:max ppSpace x:term:max : term =>
  `(@Bool.rec (fun _ ↦ Bool) false $x $t)

noncomputable section

def bank : Bank :=
  .node (nat_lit 40)
  (.node (nat_lit 20)
  (.node (nat_lit 10)
  (.node (nat_lit 5)
  (.node (nat_lit 2)
  (.node (nat_lit 1)
  (.node (nat_lit 0)
  (.leaf t80.x t80.y (nat_lit 68652120789722) (nat_lit 10462603440393938835049968398552268800) (nat_lit 10491806616065461785494389325771571200) (nat_lit 10477205028229702472000000000000000000))
  (.leaf t1.x t1.y (nat_lit 627167) (nat_lit 30913914217567357754775582628904960) (nat_lit 171451257385051558789582141694935040) (nat_lit 101182585801311620000000000000000000)))
  (.leaf t2.x t2.y (nat_lit 9584661) (nat_lit 290286212504269678868558444484362240) (nat_lit 114444130700972477675799279839477760) (nat_lit 202365171602623240000000000000000000)))
  (.node (nat_lit 4)
  (.node (nat_lit 3)
  (.leaf t3.x t3.y (nat_lit 48400470) (nat_lit 263808522775628761061913867431444480) (nat_lit 343286992032236635482443856892395520) (nat_lit 303547757403934860000000000000000000))
  (.leaf t4.x t4.y (nat_lit 152904570) (nat_lit 366531529782899608591037178723696640) (nat_lit 442929156627589027953320545600143360) (nat_lit 404730343205246480000000000000000000)))
  (.leaf t5.x t5.y (nat_lit 373258931) (nat_lit 593446996831585061780337403630714880) (nat_lit 418378861181526814764020320693125120) (nat_lit 505912929006558100000000000000000000))))
  (.node (nat_lit 8)
  (.node (nat_lit 7)
  (.node (nat_lit 6)
  (.leaf t6.x t6.y (nat_lit 773957510) (nat_lit 535770607572417820790739468644515840) (nat_lit 678420422043317295753618255679324160) (nat_lit 607095514807869720000000000000000000))
  (.leaf t7.x t7.y (nat_lit 1433826259) (nat_lit 709986648946046618370032031461539840) (nat_lit 706569552272311738174325692862300160) (nat_lit 708278100609181340000000000000000000)))
  (.leaf t8.x t8.y (nat_lit 2446023118) (nat_lit 878647836594006667106748254555996160) (nat_lit 740273536226974929437609469767843840) (nat_lit 809460686410492960000000000000000000)))
  (.node (nat_lit 9)
  (.leaf t9.x t9.y (nat_lit 3918038020) (nat_lit 822366896078389399091899035733196800) (nat_lit 998919648345215437452458688590643200) (nat_lit 910643272211804580000000000000000000))
  (.leaf t10.x t10.y (nat_lit 5971692886) (nat_lit 1053091213928644065918675773659545600) (nat_lit 970560502097584010625681950664294400) (nat_lit 1011825858013116200000000000000000000)))))
  (.node (nat_lit 15)
  (.node (nat_lit 13)
  (.node (nat_lit 12)
  (.node (nat_lit 11)
  (.leaf t11.x t11.y (nat_lit 8743141631) (nat_lit 1149653090423157788746387488154583040) (nat_lit 1076363797205693527797970236169256960) (nat_lit 1113008443814427820000000000000000000))
  (.leaf t12.x t12.y (nat_lit 12382870160) (nat_lit 1127075433462305465285585338451886080) (nat_lit 1301306625769169091258772385871953920) (nat_lit 1214191029615739440000000000000000000)))
  (.leaf t13.x t13.y (nat_lit 17055696367) (nat_lit 1387729092475796112905021986412953600) (nat_lit 1243018138358301683639335737910886400) (nat_lit 1315373615417051060000000000000000000)))
  (.node (nat_lit 14)
  (.leaf t14.x t14.y (nat_lit 22940770141) (nat_lit 1413139719355217517629438239010979840) (nat_lit 1419972683081503518914919485312860160) (nat_lit 1416556201218362680000000000000000000))
  (.leaf t15.x t15.y (nat_lit 30231573358) (nat_lit 1449658054806089044106543275688591360) (nat_lit 1585819519233255232437814448635248640) (nat_lit 1517738787019674300000000000000000000))))
  (.node (nat_lit 18)
  (.node (nat_lit 17)
  (.node (nat_lit 16)
  (.leaf t16.x t16.y (nat_lit 39135919886) (nat_lit 1707521318476112285306327339714478080) (nat_lit 1530321427165855231238030384609361920) (nat_lit 1618921372820985920000000000000000000))
  (.leaf t17.x t17.y (nat_lit 49875955585) (nat_lit 1677327330503614665563110308425236480) (nat_lit 1762880586740976090981247415898603520) (nat_lit 1720103958622297540000000000000000000)))
  (.leaf t18.x t18.y (nat_lit 62688158306) (nat_lit 1786209250978788720766691935445319680) (nat_lit 1856363837868425275777665788878520320) (nat_lit 1821286544423609160000000000000000000)))
  (.node (nat_lit 19)
  (.leaf t19.x t19.y (nat_lit 84234979327) (nat_lit 1999394668028602927293514107678883840) (nat_lit 1922401597715581821250843616644956160) (nat_lit 1960898132872094536000000000000000000))
  (.leaf t20.x t20.y (nat_lit 110910097671) (nat_lit 2058660531888194514437828078238433280) (nat_lit 2142358910752960986106529646085406720) (nat_lit 2100509721320579912000000000000000000))))))
  (.node (nat_lit 30)
  (.node (nat_lit 25)
  (.node (nat_lit 23)
  (.node (nat_lit 22)
  (.node (nat_lit 21)
  (.leaf t21.x t21.y (nat_lit 143469117674) (nat_lit 2285250766957230850555519494195773440) (nat_lit 2194991852580895401988838230128066560) (nat_lit 2240121309769065288000000000000000000))
  (.leaf t22.x t22.y (nat_lit 182719591730) (nat_lit 2331401233671028782015339512945704960) (nat_lit 2428064562764068222529018211378135040) (nat_lit 2379732898217550664000000000000000000)))
  (.leaf t23.x t23.y (nat_lit 229521020291) (nat_lit 2570794759317155659228481670264913920) (nat_lit 2467894214014912097315876054058926080) (nat_lit 2519344486666036040000000000000000000)))
  (.node (nat_lit 24)
  (.leaf t24.x t24.y (nat_lit 284784851861) (nat_lit 2604476187867279555281891934265671680) (nat_lit 2713435962361758953262465790058168320) (nat_lit 2658956075114521416000000000000000000))
  (.leaf t25.x t25.y (nat_lit 349474483005) (nat_lit 2855982931575167318389895983309783040) (nat_lit 2741152395550841942154461741014056960) (nat_lit 2798567663563006792000000000000000000))))
  (.node (nat_lit 28)
  (.node (nat_lit 27)
  (.node (nat_lit 26)
  (.leaf t26.x t26.y (nat_lit 424605258341) (nat_lit 2877927914392104229943720575311544320) (nat_lit 2998430589630875782600637149012295680) (nat_lit 2938179252011492168000000000000000000))
  (.leaf t27.x t27.y (nat_lit 511244470544) (nat_lit 3140774030980834870688928729829212160) (nat_lit 3014807649939115893855428994494627840) (nat_lit 3077790840459977544000000000000000000)))
  (.leaf t28.x t28.y (nat_lit 610511360347) (nat_lit 3151796327476347354273796175691776000) (nat_lit 3283008530340574162270561548632064000) (nat_lit 3217402428908462920000000000000000000)))
  (.node (nat_lit 29)
  (.leaf t29.x t29.y (nat_lit 723577116535) (nat_lit 3425129550862523850722547726968422400) (nat_lit 3288898483851368417821809997355417600) (nat_lit 3357014017356948296000000000000000000))
  (.leaf t30.x t30.y (nat_lit 851664875954) (nat_lit 3426118459627464949005620999482245120) (nat_lit 3567132751983398071538736724841594880) (nat_lit 3496625605805433672000000000000000000)))))
  (.node (nat_lit 35)
  (.node (nat_lit 33)
  (.node (nat_lit 32)
  (.node (nat_lit 31)
  (.leaf t31.x t31.y (nat_lit 996049723504) (nat_lit 3709013996932064598974123227532492800) (nat_lit 3563460391575769173570234496791347200) (nat_lit 3636237194253919048000000000000000000))
  (.leaf t32.x t32.y (nat_lit 1158058692142) (nat_lit 3700928205519888956673466738640158720) (nat_lit 3850769359884915567870890985683681280) (nat_lit 3775848782702404424000000000000000000)))
  (.leaf t33.x t33.y (nat_lit 1339070762879) (nat_lit 3992395132756362382683896775096401920) (nat_lit 3838525609545412893860460949227438080) (nat_lit 3915460371150889800000000000000000000)))
  (.node (nat_lit 34)
  (.leaf t34.x t34.y (nat_lit 1540516864786) (nat_lit 3976256087586036403427697986780528640) (nat_lit 4133887831612709625116659737543311360) (nat_lit 4055071959599375176000000000000000000))
  (.leaf t35.x t35.y (nat_lit 1763879874987) (nat_lit 4275244202698313028064358917598085120) (nat_lit 4114122893397403752479998806725754880) (nat_lit 4194683548047860552000000000000000000))))
  (.node (nat_lit 38)
  (.node (nat_lit 37)
  (.node (nat_lit 36)
  (.leaf t36.x t36.y (nat_lit 2010694618663) (nat_lit 4252129044929088972918439462809108480) (nat_lit 4416461228063598559625918261514731520) (nat_lit 4334295136496345928000000000000000000))
  (.leaf t37.x t37.y (nat_lit 2282547869054) (nat_lit 4557536130785208862650905539536486400) (nat_lit 4390277319104449421893452184787353600) (nat_lit 4473906724944831304000000000000000000)))
  (.leaf t38.x t38.y (nat_lit 2581078347452) (nat_lit 4528570247017383569096740056386764800) (nat_lit 4698466379769245467447617667937075200) (nat_lit 4613518313393316680000000000000000000)))
  (.node (nat_lit 39)
  (.leaf t39.x t39.y (nat_lit 2907976723207) (nat_lit 4839249694129300680863273960677048320) (nat_lit 4667010109554299107681083763646791680) (nat_lit 4753129901841802056000000000000000000))
  (.leaf t40.x t40.y (nat_lit 3264985613728) (nat_lit 4805598933448864695173974235241512960) (nat_lit 4979884047131705845370383489082327040) (nat_lit 4892741490290287432000000000000000000)))))))
  (.node (nat_lit 60)
  (.node (nat_lit 50)
  (.node (nat_lit 45)
  (.node (nat_lit 43)
  (.node (nat_lit 42)
  (.node (nat_lit 41)
  (.leaf t41.x t41.y (nat_lit 3653899584475) (nat_lit 5120367669701170852905927117719470080) (nat_lit 4944338487776370439638430606604369920) (nat_lit 5032353078738772808000000000000000000))
  (.leaf t42.x t42.y (nat_lit 4076565148968) (nat_lit 5083230280893758608145282646755246080) (nat_lit 5260699053480753436399075077568593920) (nat_lit 5171964667187258184000000000000000000)))
  (.leaf t43.x t43.y (nat_lit 4534880768782) (nat_lit 5400876953440862646147447392735068160) (nat_lit 5222275557830620150396910331588771840) (nat_lit 5311576255635743560000000000000000000)))
  (.node (nat_lit 44)
  (.leaf t44.x t44.y (nat_lit 5030796853550) (nat_lit 5361475298135667038005889448762408960) (nat_lit 5540900390032786510538468275561431040) (nat_lit 5451187844084228936000000000000000000))
  (.leaf t45.x t45.y (nat_lit 5566315760958) (nat_lit 5680768650883016293407572480051118080) (nat_lit 5500830214182408007136785244272721920) (nat_lit 5590799432532714312000000000000000000))))
  (.node (nat_lit 48)
  (.node (nat_lit 47)
  (.node (nat_lit 46)
  (.leaf t46.x t46.y (nat_lit 6143491796750) (nat_lit 5640340749936955980387103478351134720) (nat_lit 5820481292025439072157254245972705280) (nat_lit 5730411020981199688000000000000000000))
  (.leaf t47.x t47.y (nat_lit 6764431214728) (nat_lit 5960038138669265327700405606510755840) (nat_lit 5780007080190100476843952117813084160) (nat_lit 5870022609429685064000000000000000000)))
  (.leaf t48.x t48.y (nat_lit 7431292216747) (nat_lit 5919829110254971909477505535993446400) (nat_lit 6099439285501364647066852188330393600) (nat_lit 6009634197878170440000000000000000000)))
  (.node (nat_lit 49)
  (.leaf t49.x t49.y (nat_lit 8146284952719) (nat_lit 6238685096522485881005118133779824640) (nat_lit 6059806476130821427539239590544015360) (nat_lit 6149245786326655816000000000000000000))
  (.leaf t50.x t50.y (nat_lit 8911671520615) (nat_lit 6199938545132632714187913902455521280) (nat_lit 6377776204417645346356443821868318720) (nat_lit 6288857374775141192000000000000000000)))))
  (.node (nat_lit 55)
  (.node (nat_lit 53)
  (.node (nat_lit 52)
  (.node (nat_lit 51)
  (.leaf t51.x t51.y (nat_lit 9729765966460) (nat_lit 6516713509461771422274349981918822400) (nat_lit 6340224416985477390270007742405017600) (nat_lit 6428468963223626568000000000000000000))
  (.leaf t52.x t52.y (nat_lit 10602934284334) (nat_lit 6480662925381719338093952560288235520) (nat_lit 6655498177962500226450405164035604480) (nat_lit 6568080551672111944000000000000000000)))
  (.leaf t53.x t53.y (nat_lit 11533594416376) (nat_lit 6794131640242813507211450986486824960) (nat_lit 6621252639998376809332906737837015040) (nat_lit 6707692140120597320000000000000000000)))
  (.node (nat_lit 54)
  (.leaf t54.x t54.y (nat_lit 12524216252779) (nat_lit 6761991868971151446560652484222648320) (nat_lit 6932615588167009621983705240101191680) (nat_lit 6847303728569082696000000000000000000))
  (.leaf t55.x t55.y (nat_lit 13577321631794) (nat_lit 7070951972214287160009514642497863680) (nat_lit 6902878661820844660534843081825976320) (nat_lit 6986915317017568072000000000000000000))))
  (.node (nat_lit 58)
  (.node (nat_lit 57)
  (.node (nat_lit 56)
  (.leaf t56.x t56.y (nat_lit 14695484339727) (nat_lit 7043910812827100671478843994978385920) (nat_lit 7209142998105001901065513729345454080) (nat_lit 7126526905466053448000000000000000000))
  (.leaf t57.x t57.y (nat_lit 15881330110942) (nat_lit 7347191122985433617403059109856542720) (nat_lit 7185085864843639707141298614467297280) (nat_lit 7266138493914538824000000000000000000)))
  (.leaf t58.x t58.y (nat_lit 17137536627857) (nat_lit 7326401113548382610861369393854545920) (nat_lit 7485099051177661465682988330469294080) (nat_lit 7405750082363024200000000000000000000)))
  (.node (nat_lit 59)
  (.leaf t59.x t59.y (nat_lit 18466833520947) (nat_lit 7622869729501899517214337512159313920) (nat_lit 7467853612121115311330020212164526080) (nat_lit 7545361670811509576000000000000000000))
  (.leaf t60.x t60.y (nat_lit 19872002368744) (nat_lit 7609440176340602051628496778868817920) (nat_lit 7760506342179383528915860945455022080) (nat_lit 7684973259259994952000000000000000000))))))
  (.node (nat_lit 70)
  (.node (nat_lit 65)
  (.node (nat_lit 63)
  (.node (nat_lit 62)
  (.node (nat_lit 61)
  (.leaf t61.x t61.y (nat_lit 21355876697835) (nat_lit 7898012305324625080303919164764979200) (nat_lit 7751157390092331252240438559558860800) (nat_lit 7824584847708480328000000000000000000))
  (.leaf t62.x t62.y (nat_lit 22921341982865) (nat_lit 7893001611277366560069614801854136320) (nat_lit 8035391261036560524474742922469703680) (nat_lit 7964196436156965704000000000000000000)))
  (.leaf t63.x t63.y (nat_lit 24571335646534) (nat_lit 8172647071098813825058823256072519680) (nat_lit 8034968978112084011485534468251320320) (nat_lit 8103808024605451080000000000000000000)))
  (.node (nat_lit 64)
  (.leaf t64.x t64.y (nat_lit 26308847059598) (nat_lit 8177055415807896422838451993239879680) (nat_lit 8309783810299972165705905731083960320) (nat_lit 8243419613053936456000000000000000000))
  (.leaf t65.x t65.y (nat_lit 28136917540870) (nat_lit 8446805759385425995068783979994808320) (nat_lit 8319256643619413345475573744329031680) (nat_lit 8383031201502421832000000000000000000))))
  (.node (nat_lit 68)
  (.node (nat_lit 67)
  (.node (nat_lit 66)
  (.leaf t66.x t66.y (nat_lit 30058640357220) (nat_lit 8461568182248843988005701207122247680) (nat_lit 8583717397652966104538656517201592320) (nat_lit 8522642789950907208000000000000000000))
  (.leaf t67.x t67.y (nat_lit 32077160723572) (nat_lit 8720523395204944811891784845235322880) (nat_lit 8603985361593836032652572879088517120) (nat_lit 8662254378399392584000000000000000000)))
  (.leaf t68.x t68.y (nat_lit 34195675802907) (nat_lit 8746503328825349160196339932174745600) (nat_lit 8857228604870402436348017792149094400) (nat_lit 8801865966847877960000000000000000000)))
  (.node (nat_lit 69)
  (.leaf t69.x t69.y (nat_lit 36417434706264) (nat_lit 8993838053811131513239360532381696000) (nat_lit 8889117056781590835304997191942144000) (nat_lit 8941477555296363336000000000000000000))
  (.leaf t70.x t70.y (nat_lit 38745738492737) (nat_lit 9031821352663495547526924722954567680) (nat_lit 9130356934826197553017433001369272320) (nat_lit 9081089143744848712000000000000000000)))))
  (.node (nat_lit 75)
  (.node (nat_lit 73)
  (.node (nat_lit 72)
  (.node (nat_lit 71)
  (.leaf t71.x t71.y (nat_lit 41183940169476) (nat_lit 9266790597369958023370295621986549760) (nat_lit 9174610867016705829174062102337290240) (nat_lit 9220700732193334088000000000000000000))
  (.leaf t72.x t72.y (nat_lit 43735444691687) (nat_lit 9317480102984521307219303030105047040) (nat_lit 9403144538299113297325054694218792960) (nat_lit 9360312320641819464000000000000000000)))
  (.leaf t73.x t73.y (nat_lit 46403708962633) (nat_lit 9539424392364797039263791282021990400) (nat_lit 9460423425815808317280566442301849600) (nat_lit 9499923909090304840000000000000000000)))
  (.node (nat_lit 74)
  (.leaf t74.x t74.y (nat_lit 49192241833633) (nat_lit 9603435072611425871460352016787701760) (nat_lit 9675635922466150237084005707536138240) (nat_lit 9639535497538790216000000000000000000))
  (.leaf t75.x t75.y (nat_lit 52104604104063) (nat_lit 9811785009682237605178576518470696960) (nat_lit 9746509162292309255365781205853143040) (nat_lit 9779147085987275592000000000000000000))))
  (.node (nat_lit 78)
  (.node (nat_lit 77)
  (.node (nat_lit 76)
  (.leaf t76.x t76.y (nat_lit 55144408521353) (nat_lit 9889639705771969211696592798204559360) (nat_lit 9947877643099548400847764926119280640) (nat_lit 9918758674435760968000000000000000000))
  (.leaf t77.x t77.y (nat_lit 58315319780992) (nat_lit 10083919909452676589635253223691386880) (nat_lit 10032820616315811774909104500632453120) (nat_lit 10058370262884246344000000000000000000)))
  (.leaf t78.x t78.y (nat_lit 61621054526524) (nat_lit 10176045720069359317565377602650112000) (nat_lit 10219917982596099798978980121673728000) (nat_lit 10197981851332731720000000000000000000)))
  (.node (nat_lit 79)
  (.leaf t79.x t79.y (nat_lit 65065381349548) (nat_lit 10355878112825266097416678503455129600) (nat_lit 10319308766737163771127679220868710400) (nat_lit 10337593439781217096000000000000000000))
  (.leaf t80.x t80.y (nat_lit 68652120789722) (nat_lit 10462603440393938835049968398552268800) (nat_lit 10491806616065461785494389325771571200) (nat_lit 10477205028229702472000000000000000000)))))))

def J : Nat := spread 1003
def twice : Nat := Nat.mul (nat_lit 2000000000000000000) J
def tip : Nat := Nat.sub J (spread 1000)

def gap (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-! ### Zonas y cuadernos -/

def cell (u : Nat) : Cell :=
  .mk (Nat.mod u (nat_lit 281474976710656))
    (Nat.mod (Nat.shiftRight u (nat_lit 48)) (nat_lit 281474976710656))
    (Nat.mod (Nat.shiftRight u (nat_lit 96)) (nat_lit 281474976710656))
    (Nat.mod (Nat.shiftRight u (nat_lit 144)) (nat_lit 281474976710656))
    (Nat.mod (Nat.shiftRight u (nat_lit 192)) (nat_lit 281474976710656))
    (Nat.mod (Nat.shiftRight u (nat_lit 240)) (nat_lit 281474976710656))

def cells (u : Nat) : Zones := fun k ↦
  @Nat.rec (fun _ ↦ Cell) (.mk (nat_lit 0) (nat_lit 200000000000000) r14 r14 r14 r14)
    (fun i _ ↦ cell (Nat.shiftRight u (Nat.mul (nat_lit 288) i))) k

def zone (c : Cell) : Zone :=
  @Cell.rec (fun _ ↦ Zone) (fun l h p q r s ↦
    ⟨(l:Int),(h:Int),⟨(p:Int)-R,(q:Int)-R⟩,⟨(r:Int)-R,(s:Int)-R⟩⟩) c

def atlas (Z : Zones) : Atlas := fun k ↦ zone (Z k)

def put (Z : Zones) (k : Nat) (c : Cell) : Zones :=
  fun i ↦ @Bool.rec (fun _ ↦ Cell) (Z i) c (Nat.beq i k)

/-- El mismo código de ventana que usan las filas empaquetadas. -/
def key (w : Win) : Nat :=
  @Win.rec (fun _ ↦ Nat) (fun i ↦ i)
    (fun i j ↦ Nat.add (Nat.add (nat_lit 8192) (Nat.mul i (nat_lit 4096))) j)
    (fun i ↦ Nat.add (nat_lit 4096) i) w

def short (w : Win) : Bool :=
  @Win.rec (fun _ ↦ Bool) (fun i ↦ Nat.ble i (nat_lit 4000))
    (fun i j ↦ need (Nat.ble i j) (Nat.ble j (nat_lit 4000)))
    (fun i ↦ Nat.ble i (nat_lit 4000)) w

def note (F : Books) (k : Nat) (d : Int) : Books :=
  fun i ↦ @Bool.rec (fun _ ↦ Int) (F i) d (Nat.beq i k)

def books (L : List Fact) : Books :=
  @List.rec Fact (fun _ ↦ Books) (fun _ ↦ -2*R)
    (fun a _ F ↦ @Fact.rec (fun _ ↦ Books) (fun w v ↦ note F (key w) v) a) L

/-! ### Los modos de una fila -/

abbrev Pay := Nat → Nat → Bool

/-- `e²|p|² ≤ (p·v)²` cuando `0 ≤ p·v`, con los dos productos ya sumados. -/
def beyond (p q n t u ee : Nat) : Bool :=
  need (Nat.ble u t) (Nat.ble
    (Nat.mul ee (Nat.sub (Nat.add (Nat.add (Nat.mul p p) (Nat.mul q q)) (nat_lit 20000000000000000000000000000))
      (Nat.mul (nat_lit 200000000000000) n)))
    (Nat.mul (Nat.sub t u) (Nat.sub t u)))

/-- `p` va desplazado en `R` y `v` en `2^63`. -/
def far (p q a b m ee : Nat) : Bool :=
  beyond p q (Nat.add p q)
    (Nat.add (Nat.add (Nat.mul p a) (Nat.mul q b)) (nat_lit 1844674407370955161600000000000000))
    (Nat.add (Nat.mul h63 (Nat.add p q)) (Nat.mul r14 m)) ee

/-- `⌊(x-y)/R²⌋+⌊f·down/den⌋-f` como diferencia de dos naturales. -/
def lens (c : Pay) (f down den x y : Nat) : Bool :=
  c (Nat.add (Nat.div (Nat.sub x y) r28) (Nat.div (Nat.mul f down) den))
    (Nat.add f (Nat.div (Nat.add (Nat.sub y x) (nat_lit 9999999999999999999999999999)) r28))

def least (c : Pay) (f down den x y x' y' : Nat) : Bool :=
  pickB (Nat.ble (Nat.add x y') (Nat.add x' y)) (lens c f down den x y) (lens c f down den x' y')

def wide (c : Pay) (f down den l h n : Nat) : Bool :=
  least c f down den (Nat.mul l n) (Nat.mul (Nat.mul l l) f) (Nat.mul h n) (Nat.mul (Nat.mul h h) f)

/-- Testigo `e > 0` y `-f ≤ 0`. -/
def cone (c : Pay) (a b e f down den l h p q r s : Nat) : Bool :=
  need (Nat.ble (Nat.succ (Nat.add (Nat.mul q r) (Nat.mul r14 (Nat.add p s))))
      (Nat.add (Nat.mul p s) (Nat.mul r14 (Nat.add q r))))
    (need (far p q a b (Nat.add a b) (Nat.mul e e)) (need (far r s a b (Nat.add a b) (Nat.mul e e))
      (wide c f down den l h (Nat.mul e r14))))

/-- Sin testigo, con `e > 0`. -/
def flat (c : Pay) (e f v w up den : Nat) : Bool :=
  c (Nat.div (Nat.mul e up) den)
    (Nat.add e (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul v v) (Nat.mul w w)) f) (nat_lit 1)) f))

def slow (Z : Zones) (u : Nat) (c : Pay) : Bool :=
  need (Mode.ok (atlas Z) (Packet.mode u)) (c (Int.toNat (Mode.price (atlas Z) (Packet.mode u)))
    (Int.toNat (Int.neg (Mode.price (atlas Z) (Packet.mode u)))))

/-- Acepta el modo y pasa su precio como diferencia de dos naturales. -/
def mode (Z : Zones) (u k a b g d up down den : Nat) (c : Pay) : Bool :=
  pickB (Nat.beq d (nat_lit 0))
    (need (Nat.ble (Nat.succ h63) g)
      (flat c (Nat.sub g h63) (Nat.mul (nat_lit 4) (Nat.sub g h63)) (gap a h63) (gap b h63) up den))
    (pickB (Nat.ble d h63) (slow Z u c)
      (pickB (Nat.ble g h63)
        (@Cell.rec (fun _ ↦ Bool) (cone c a b (Nat.sub d h63) (Nat.sub h63 g) down den) (Z k))
        (slow Z u c)))

abbrev After := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

/-- `v·x` o `v·(2SJ-x)` según el signo de la entrada desplazada. -/
def turn (a v x : Nat) : Nat := Nat.mul v (pickN (Nat.ble a h63) x (Nat.sub twice x))

/-- Acumula un modo y su precio. -/
def post (c : After) (V U K W G L P N a b g v w e x y tax p q : Nat) : Bool :=
  c (Nat.add (Nat.add V (turn a v x)) (turn b w y)) (Nat.add U (Nat.add v w))
    (Nat.add K (Nat.mul (Nat.add v w) tax)) (Nat.add W (turn g e x)) (Nat.add G e)
    (Nat.add L (Nat.mul e tax)) (Nat.add P p) (Nat.add N q)

def read (Z : Zones) (c : After) (u k V U K W G L P N x y tax up down den a b g d : Nat) : Bool :=
  mode Z u k a b g d up down den
    (post c V U K W G L P N a b g (gap a h63) (gap b h63) (gap g h63) x y tax)

def word (u n : Nat) : Nat := Nat.mod (Nat.shiftRight u n) w64

def leaf (Z : Zones) (c : After) (u k V U K W G L P N x y tax up down den : Nat) : Bool :=
  read Z c u k V U K W G L P N x y tax up down den (word u (nat_lit 64)) (word u (nat_lit 128))
    (word u (nat_lit 192)) (word u (nat_lit 256))

/-- Busca el tono `k ≤ 80` en la tabla. -/
def seek (k : Nat) (c : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  need (Nat.ble k (nat_lit 80))
    (@Bank.rec (fun _ ↦ Bool) c (fun m _ _ l r ↦ pickB (Nat.ble k m) l r) bank)

/-- Una pasada por los modos. `V`, `U` y `K` acumulan la muestra, su cota y su
coste en la parte principal; `W`, `G` y `L`, en la otra; `P-N` es el precio. -/
def loop (Z : Zones) (c : After) (n : Nat) : Nat → After :=
  @Nat.rec (fun _ ↦ Nat → After) (fun _ ↦ c)
    (fun _ ih u V U K W G L P N ↦ seek (Nat.mod u w64)
      (leaf Z (ih (Nat.shiftRight u (nat_lit 320))) u (Nat.mod u w64) V U K W G L P N)) n

/-! ### Los sumandos -/

/-- `p` y `n` son los escalones positivos y negativos de la parte principal;
`s` y `t`, los de la otra; `P-N` es el crédito. -/
abbrev Ends := Steps → Steps → Steps → Steps → Nat → Nat → Bool

def gate (c : Ends) (k x y d : Nat) (p n s t : Steps) (P N : Nat) : Bool :=
  need (Nat.ble (nat_lit 1) k) (need (Nat.ble k (nat_lit 4000))
    (need (Nat.ble (Nat.mul (nat_lit 1000) (Nat.mul d d)) (Nat.mul (Nat.mul x y) k))
      (c (.cons y (Nat.sub (nat_lit 4000) k) p) (.cons x k (.cons y (nat_lit 4000) n)) s t
        (Nat.add P (Nat.mul r14 d)) N)))

/-- `-b ≤ x`. -/
def owes (x : Int) (b : Nat) : Bool :=
  @Int.rec (fun _ ↦ Bool) (fun _ ↦ true) (fun a ↦ Nat.ble (Nat.succ a) b) x

def wedge (F : Books) (c : Ends) (r : Bool) (k i j x y e b : Nat) (p n s t : Steps) (P N : Nat) : Bool :=
  need (Nat.ble (nat_lit 1) k) (need (Nat.ble (Nat.succ i) j)
    (need (Nat.ble (Nat.add e (Nat.add k j)) (nat_lit 4000))
    (need (owes (F (Nat.add (nat_lit 4096) e)) b) (need (Nat.ble (nat_lit 1) x)
    (need (Nat.ble (Nat.mul y (Nat.add (Nat.mul r14 (Nat.sub (Nat.add k j) i)) (Nat.mul (nat_lit 2000) b)))
        (Nat.mul (Nat.mul x r14) k))
      (pickB r
        (c (.cons x (Nat.sub (nat_lit 4000) k) (.cons y (Nat.sub (nat_lit 4000) i) p))
          (.cons x (nat_lit 4000) (.cons y (Nat.sub (nat_lit 4000) j) n)) s t P N)
        (c (.cons y j p) (.cons x k (.cons y i n)) s t P N)))))))

/-- Suma al crédito `x` veces el valor anotado `v`. -/
def bill (c : Nat → Nat → Bool) (v : Int) (x P N : Nat) : Bool :=
  @Int.rec (fun _ ↦ Bool) (fun a ↦ c (Nat.add P (Nat.mul a x)) N)
    (fun a ↦ c P (Nat.add N (Nat.mul (Nat.succ a) x))) v

def spend (F : Books) (c : Ends) (w x : Nat) (p n s t : Steps) (P N : Nat) : Bool :=
  pickB (Nat.ble w (nat_lit 4095))
    (need (Nat.ble w (nat_lit 4000)) (bill (c p (.cons x w n) s t) (F w) x P N))
    (pickB (Nat.ble w (nat_lit 8191))
      (need (Nat.ble (Nat.sub w (nat_lit 4096)) (nat_lit 4000))
        (bill (c p n (.cons x (nat_lit 4000) s) (.cons x (Nat.sub w (nat_lit 4096)) t)) (F w) x P N))
      (need (Nat.ble (Nat.shiftRight (Nat.sub w (nat_lit 8192)) (nat_lit 12)) (Nat.mod w (nat_lit 4096)))
        (need (Nat.ble (Nat.mod w (nat_lit 4096)) (nat_lit 4000))
          (bill (c (.cons x (Nat.mod w (nat_lit 4096)) p)
            (.cons x (Nat.shiftRight (Nat.sub w (nat_lit 8192)) (nat_lit 12)) n) s t) (F w) x P N))))

def items (F : Books) (c : Ends) (n : Nat) : Nat → Ends :=
  @Nat.rec (fun _ ↦ Nat → Ends) (fun _ ↦ c)
    (fun _ ih u p n s t P N ↦
      pickB (Nat.ble (Nat.mod u w64) (nat_lit 4095))
        (gate (ih (Nat.shiftRight u (nat_lit 256))) (Nat.mod u w64) (word u (nat_lit 64))
          (word u (nat_lit 128)) (word u (nat_lit 192)) p n s t P N)
        (pickB (Nat.ble (Nat.mod u w64) (nat_lit 8191))
          (wedge F (ih (Nat.shiftRight u (nat_lit 512))) (Nat.beq (Nat.mod u w64) (nat_lit 4097))
            (word u (nat_lit 64)) (word u (nat_lit 128)) (word u (nat_lit 192)) (word u (nat_lit 256))
            (word u (nat_lit 320)) (word u (nat_lit 384)) (word u (nat_lit 448)) p n s t P N)
          (spend F (ih (Nat.shiftRight u (nat_lit 128))) (Nat.sub (Nat.mod u w64) (nat_lit 8192))
            (word u (nat_lit 64)) p n s t P N))) n

/-! ### Las dos desigualdades de una fila -/

def total (s : Steps) : Nat := @Steps.rec (fun _ ↦ Nat) (nat_lit 0) (fun a _ _ t ↦ Nat.add a t) s

/-- Valor del escalonado en el cuarto `3-r`. -/
def stair (r : Nat) (s : Steps) : Nat :=
  Nat.div (Nat.sub (@Steps.rec (fun _ ↦ Nat) (nat_lit 0) (fun a k _ t ↦
      Nat.add (Nat.shiftLeft a (Nat.mul (nat_lit 160) (Nat.div (Nat.add k r) (nat_lit 4)))) t) s)
    (total s)) (Nat.sub radix (nat_lit 1))

def half159 : Nat := Nat.pow (nat_lit 2) (nat_lit 159)

/-- Corrección de las lecturas desplazadas: `w` y `z` restan, `x` e `y` suman. -/
def rise (a d : Nat) : Nat :=
  Nat.mul half159 (Nat.add (Nat.mul a J) (Nat.mul d (spread 1000)))

def fall (b c : Nat) : Nat :=
  Nat.mul half159 (Nat.add (Nat.mul b (spread 1002)) (Nat.mul c (spread 1001)))

def seen (p n : Nat) : Bool :=
  need (Nat.ble n p) (let v := Nat.sub p n; Nat.beq (Nat.land v viewMask) v)

def corner (w x y z M m s t a b c d e f : Nat) : Bool :=
  seen (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul b x) (Nat.mul c y)) (Nat.mul f s))
      (Nat.mul (Nat.add (Nat.mul e M) (Nat.mul f m)) tip)) (rise a d))
    (Nat.add (Nat.add (Nat.add (Nat.mul a w) (Nat.mul d z)) (Nat.mul f t)) (fall b c))

/-- Cota de la muestra con su coste. -/
def bulk (U K : Nat) : Nat := Nat.add (Nat.mul (nat_lit 2000000000000000000) U) K

/-- Cota del escalonado, con el valor constante en dos partes. -/
def heft (p n : Steps) (l l' : Nat) : Nat :=
  Nat.mul (nat_lit 384000000000000000000) (Nat.add (Nat.add (total p) (total n)) (Nat.add l l'))

/-- La muestra menos su coste, desplazada en `2^159` por nodo. -/
def raise (V U K : Nat) : Nat :=
  Nat.add V (Nat.mul J (Nat.sub half159 (Nat.add (Nat.mul (nat_lit 1000000000000000000) U) K)))

def lift (r : Nat) (s : Steps) (l : Nat) : Nat :=
  Nat.mul (nat_lit 384000000000000000000) (Nat.add (stair r s) (Nat.mul l J))

/-- Ninguna cifra de las dieciséis combinaciones desborda. -/
def calm (M m : Nat) : Bool :=
  Nat.ble (Nat.succ (Nat.mul (nat_lit 3)
    (Nat.add (Nat.mul (nat_lit 1728) M) (Nat.mul (nat_lit 3) m)))) half159

def four (a b c d : Bool) : Bool := need a (need b (need c d))

/-! Las cuatro esquinas de cada cuarto, con sus coeficientes. -/

def face0 (c : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  four (c (nat_lit 0) (nat_lit 384) (nat_lit 0) (nat_lit 0) (nat_lit 384) (nat_lit 1))
    (c (nat_lit 32) (nat_lit 1104) (nat_lit 96) (nat_lit 16) (nat_lit 1344) (nat_lit 3))
    (c (nat_lit 52) (nat_lit 1032) (nat_lit 204) (nat_lit 32) (nat_lit 1488) (nat_lit 3))
    (c (nat_lit 21) (nat_lit 315) (nat_lit 105) (nat_lit 15) (nat_lit 528) (nat_lit 1))

def face1 (c : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  four (c (nat_lit 21) (nat_lit 315) (nat_lit 105) (nat_lit 15) (nat_lit 528) (nat_lit 1))
    (c (nat_lit 74) (nat_lit 858) (nat_lit 426) (nat_lit 58) (nat_lit 1680) (nat_lit 3))
    (c (nat_lit 76) (nat_lit 756) (nat_lit 540) (nat_lit 68) (nat_lit 1728) (nat_lit 3))
    (c (nat_lit 24) (nat_lit 216) (nat_lit 216) (nat_lit 24) (nat_lit 576) (nat_lit 1))

def face2 (c : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  four (c (nat_lit 24) (nat_lit 216) (nat_lit 216) (nat_lit 24) (nat_lit 576) (nat_lit 1))
    (c (nat_lit 68) (nat_lit 540) (nat_lit 756) (nat_lit 76) (nat_lit 1728) (nat_lit 3))
    (c (nat_lit 58) (nat_lit 426) (nat_lit 858) (nat_lit 74) (nat_lit 1680) (nat_lit 3))
    (c (nat_lit 15) (nat_lit 105) (nat_lit 315) (nat_lit 21) (nat_lit 528) (nat_lit 1))

def face3 (c : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  four (c (nat_lit 15) (nat_lit 105) (nat_lit 315) (nat_lit 21) (nat_lit 528) (nat_lit 1))
    (c (nat_lit 32) (nat_lit 204) (nat_lit 1032) (nat_lit 52) (nat_lit 1488) (nat_lit 3))
    (c (nat_lit 16) (nat_lit 96) (nat_lit 1104) (nat_lit 32) (nat_lit 1344) (nat_lit 3))
    (c (nat_lit 0) (nat_lit 0) (nat_lit 384) (nat_lit 0) (nat_lit 384) (nat_lit 1))

def faces (w x y z M m : Nat) (p n : Steps) (l l' : Nat) : Bool :=
  four (face0 (corner w x y z M m (lift (nat_lit 3) p l') (lift (nat_lit 3) n l)))
    (face1 (corner w x y z M m (lift (nat_lit 2) p l') (lift (nat_lit 2) n l)))
    (face2 (corner w x y z M m (lift (nat_lit 1) p l') (lift (nat_lit 1) n l)))
    (face3 (corner w x y z M m (lift (nat_lit 0) p l') (lift (nat_lit 0) n l)))

def side (V U K : Nat) (p n : Steps) (l l' : Nat) : Bool :=
  need (calm (bulk U K) (heft p n l l'))
    (faces (raise V U K) (Nat.shiftRight (raise V U K) (nat_lit 160))
      (Nat.shiftRight (raise V U K) (nat_lit 320)) (Nat.shiftRight (raise V U K) (nat_lit 480))
      (bulk U K) (heft p n l l') p n l l')

/-! ### Una fila y un paso -/

/-- `⌊(p-n)/R⌋` como entero. -/
def share (p n : Nat) : Int :=
  Int.subNatNat (Nat.div (Nat.sub p n) r14)
    (Nat.div (Nat.add (Nat.sub n p) (nat_lit 99999999999999)) r14)

/-- Al final de una fila: las dos desigualdades y la condición sobre el precio. -/
def settle (c : Int → Bool) (lp ln rp rn V U K W G L P N : Nat) : Ends := fun p n q t A B ↦
  need (side V U K p n lp ln) (need (side W G L q t rp rn)
    (c (Int.add (Int.subNatNat P N) (share A B))))

/-- Tras los modos, los sumandos, con los dos valores constantes en el crédito. -/
def gather (F : Books) (c : Int → Bool) (y lp ln rp rn : Nat) (p n q t : Steps) : After :=
  fun V U K W G L P N ↦
    items F (settle c lp ln rp rn V U K W G L P N) (Nat.mod y w64) (Nat.shiftRight y (nat_lit 64)) p n q t
      (Nat.add (Nat.mul (nat_lit 156101782110329) lp) (Nat.mul (nat_lit 43677663780209) rp))
      (Nat.add (Nat.mul (nat_lit 156101782110330) ln) (Nat.mul (nat_lit 43677663780210) rn))

def row (Z : Zones) (F : Books) (c : Int → Bool) (s : Packet.Sheet)
    (V U K W G L : Nat) (p n q t : Steps) : Bool :=
  @Packet.Sheet.rec (fun _ ↦ Bool) (fun x y l r a b ↦
    need (Nat.beq a (nat_lit 0)) (need (Nat.beq b (nat_lit 0))
      (loop Z (gather F c y (Int.toNat l) (Int.toNat (Int.neg l)) (Int.toNat r) (Int.toNat (Int.neg r)) p n q t)
        (Nat.mod x w64) (Nat.shiftRight x (nat_lit 64)) V U K W G L (nat_lit 0) (nat_lit 0)))) s

def tone (k : Nat) (c : Nat → Nat → Nat → Bool) : Bool :=
  seek k (fun x y tax _ _ _ ↦ c x y tax)

def natural (x : Int) (c : Nat → Bool) : Bool :=
  @Int.rec (fun _ ↦ Bool) c (fun _ ↦ false) x

def moved (v : Vec) (c : Nat → Nat → Bool) : Bool :=
  natural (Int.add v.x R) (fun x ↦ natural (Int.add v.y R) (fun y ↦ c x y))

def cut (k : Nat) (s : Slice) (Z : Zones) (c : Zones → Bool) : Bool :=
  @Cell.rec (fun _ ↦ Bool) (fun l h p q r s' ↦
    @Slice.rec (fun _ ↦ Bool)
      (fun v ↦ moved v (fun x y ↦ c (put Z k (.mk l h x y r s'))))
      (fun v ↦ moved v (fun x y ↦ c (put Z k (.mk l h p q x y))))
      (fun v w ↦ moved v (fun x y ↦ moved w (fun a b ↦ c (put Z k (.mk l h x y a b)))))
      (c (put Z k (.mk (nat_lit 1) (nat_lit 0) p q r s'))) s) (Z k)

abbrev State := Zones → Books → Bool

/-- La condición del original sobre el precio de la fila. -/
def agrees (Z : Zones) (a : News) (m : Int) : Bool := a.accept (atlas Z) m

def inner (c : State) (Z : Zones) (F : Books) (s : Packet.Sheet) (k : Nat) (d : Int) : Bool :=
  tone k (fun x _ tax ↦ natural d (fun e ↦
    need (row Z F (agrees Z (.inner k d)) s (nat_lit 0) (nat_lit 0) (nat_lit 0)
        (Nat.mul r14 x) r14 (Nat.mul r14 tax) .nil .nil .nil .nil)
      (@Cell.rec (fun _ ↦ Bool) (fun _ h p q r s' ↦ c (put Z k (.mk e h p q r s')) F) (Z k))))

def outer (c : State) (Z : Zones) (F : Books) (s : Packet.Sheet) (k : Nat) (d : Int) : Bool :=
  tone k (fun x _ tax ↦ natural d (fun e ↦
    need (row Z F (agrees Z (.outer k d)) s (nat_lit 0) (nat_lit 0) (nat_lit 0)
        (Nat.mul r14 (Nat.sub twice x)) r14 (Nat.mul r14 tax) .nil .nil .nil .nil)
      (@Cell.rec (fun _ ↦ Bool) (fun l _ p q r s' ↦ c (put Z k (.mk l e p q r s')) F) (Z k))))

/-- `v·x`, con `v` en dos partes y `x` desplazado. -/
def lever (v : Int) (x : Nat) : Nat :=
  Nat.add (Nat.mul (Int.toNat v) x) (Nat.mul (Int.toNat (Int.neg v)) (Nat.sub twice x))

def ray (c : State) (Z : Zones) (F : Books) (s : Packet.Sheet) (k : Nat) (v : Vec) (s' : Slice) : Bool :=
  tone k (fun x y tax ↦
    need (row Z F (agrees Z (.ray k v s')) s (Nat.add (lever v.x x) (lever v.y y))
        (Nat.add (Int.natAbs v.x) (Int.natAbs v.y))
        (Nat.mul (Nat.add (Int.natAbs v.x) (Int.natAbs v.y)) tax)
        (nat_lit 0) (nat_lit 0) (nat_lit 0) .nil .nil .nil .nil)
      (cut k s' Z (fun Z ↦ c Z F)))

/-- Una fila cuyo objetivo solo tiene escalones. -/
def plain (Z : Zones) (F : Books) (s : Packet.Sheet) (a : News) (p n q t : Steps) : Bool :=
  row Z F (agrees Z a) s (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) p n q t

def entry (c : State) (Z : Zones) (F : Books) (s : Packet.Sheet) (w : Win) (d : Int) : Bool :=
  need (short w) (need (@Win.rec (fun _ ↦ Bool)
      (fun i ↦ plain Z F s (.entry w d) (.cons r14 i .nil) .nil .nil .nil)
      (fun i j ↦ plain Z F s (.entry w d) (.cons r14 i .nil) (.cons r14 j .nil) .nil .nil)
      (fun i ↦ plain Z F s (.entry w d) .nil .nil (.cons r14 i .nil) (.cons r14 (nat_lit 4000) .nil)) w)
    (c Z (note F (key w) d)))

def shut (c : State) (Z : Zones) (F : Books) (s : Packet.Sheet) : Bool :=
  need (plain Z F s .void .nil .nil .nil .nil)
    (@Cell.rec (fun _ ↦ Bool) (fun _ _ p q r s' ↦
      c (put Z (nat_lit 1) (.mk (nat_lit 1) (nat_lit 0) p q r s')) F) (Z (nat_lit 1)))

def step (m : Move) (c : State) (Z : Zones) (F : Books) : Bool :=
  @Move.rec (fun _ ↦ Bool) (fun a s ↦ @News.rec (fun _ ↦ Bool)
    (inner c Z F s) (outer c Z F s) (ray c Z F s) (entry c Z F s) (shut c Z F s) a) m

def equal (a b : Cell) : Bool :=
  @Cell.rec (fun _ ↦ Bool) (fun l h p q r s ↦ @Cell.rec (fun _ ↦ Bool) (fun l' h' p' q' r' s' ↦
    need (Nat.beq l l') (need (Nat.beq h h') (need (Nat.beq p p') (need (Nat.beq q q')
      (need (Nat.beq r r') (Nat.beq s s')))))) b) a

/-- Las anotaciones del final, ya probadas al llegar. -/
def noted (F : Books) (L : List Fact) : Bool :=
  @List.rec Fact (fun _ ↦ Bool) true (fun a _ t ↦ @Fact.rec (fun _ ↦ Bool) (fun w v ↦
    need (short w) (need (decide (v ≤ F (key w))) t)) a) L

/-- Las zonas `0,…,n-1` coinciden. -/
def alike (Z Y : Zones) (n : Nat) : Bool :=
  @Nat.rec (fun _ ↦ Bool) true (fun i t ↦ need (equal (Z i) (Y i)) t) n

def finish (p : Page) : State := fun Z F ↦
  @Page.rec (fun _ ↦ Bool) (fun u L ↦ need (alike Z (cells u) (nat_lit 81)) (noted F L)) p

def replay (p : Page) (L : List Move) : State :=
  @List.rec Move (fun _ ↦ State) (finish p) (fun m _ c ↦ step m c) L

def listed (L : List Fact) : Bool :=
  @List.rec Fact (fun _ ↦ Bool) true (fun a _ t ↦ need (short a.w) t) L

/-- La comprobación completa de un bloque. -/
def link (a b : Page) (L : List Move) : Bool :=
  @Page.rec (fun _ ↦ Bool) (fun u l ↦ need (listed l) (replay b L (cells u) (books l))) a

end
end Ruler170.Focus.Lite.Quick
