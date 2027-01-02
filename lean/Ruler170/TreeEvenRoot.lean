module

public import Ruler170.TreeEvenInputs

/-!
# The two unconditional rows at the root of the positive orientation

Every mesh segment is checked in the kernel. The groups share their
endpoints, including the first 1024 ticks checked with the input data.
Only the tone and endpoint membership conditions enter the derivation.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees.Even
open RootArc

private theorem directBlock0 : direct.Across false directL 1024 5308792 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [66552, 132080, 263136, 525248, 1049472, 2097920, 3146368, 3670592, 4194816, 4456928, 4719040, 4850096, 4981152, 5046680, 5112208, 5177736, 5243264]) (by decide +kernel)

private theorem directBlock1 : direct.Across false directL 5308792 9306112 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [5374320, 5505376, 5636432, 5767488, 6029600, 6291712, 6553824, 6815936, 7340160, 7602272, 7864384, 8126496, 8257552, 8323080, 8388608, 8912896, 9175040]) (by decide +kernel)

private theorem directBlock2 : direct.Across false directL 9306112 11599872 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [9371648, 9437184, 9699328, 9961472, 10223616, 10354688, 10420224, 10485760, 10747904, 10878976, 11010048, 11141120, 11272192, 11337728, 11403264, 11468800, 11534336]) (by decide +kernel)

private theorem directBlock3 : direct.Across false directL 11599872 13238272 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [11665408, 11730944, 11796480, 11862016, 11927552, 11993088, 12058624, 12124160, 12189696, 12255232, 12320768, 12451840, 12582912, 12713984, 12845056, 12976128, 13107200]) (by decide +kernel)

private theorem directBlock4 : direct.Across false directL 13238272 15532032 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [13369344, 13434880, 13500416, 13565952, 13631488, 13893632, 14155776, 14286848, 14417920, 14548992, 14614528, 14680064, 14942208, 15073280, 15204352, 15335424, 15466496]) (by decide +kernel)

private theorem directBlock5 : direct.Across false directL 15532032 16629760 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [15597568, 15663104, 15728640, 15810560, 15892480, 15974400, 16056320, 16138240, 16220160, 16302080, 16343040, 16384000, 16424960, 16465920, 16506880, 16547840, 16588800]) (by decide +kernel)

private theorem directBlock6 : direct.Across false directL 16629760 18350080 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [16670720, 16711680, 16752640, 16793600, 16875520, 16957440, 17039360, 17121280, 17203200, 17285120, 17367040, 17448960, 17530880, 17694720, 17858560, 18022400, 18186240]) (by decide +kernel)

private theorem directBlock7 : direct.Across false directL 18350080 20561920 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [18513920, 18677760, 18841600, 19005440, 19169280, 19333120, 19496960, 19660800, 19824640, 19906560, 19988480, 20070400, 20152320, 20234240, 20316160, 20398080, 20480000]) (by decide +kernel)

private theorem directBlock8 : direct.Across false directL 20561920 20971520 :=
  Book.tested (Book.checked direct_paid).1
    (mesh := [20643840, 20725760, 20766720, 20807680, 20848640, 20889600, 20930560]) (by decide +kernel)

theorem direct_safe : direct.Safe false directL := by
  apply Book.Across.safe
  exact ((((((((((Book.across (Book.checked direct_paid).1 origin).join directBlock0).join directBlock1).join directBlock2).join directBlock3).join directBlock4).join directBlock5).join directBlock6).join directBlock7).join directBlock8)

theorem direct_linear {p : Schedule} {Γ : Context} (s : Supply p) :
    Linear p Γ (target false) 0 (due false) := by
  obtain ⟨v,hl,hr,q⟩ := Book.checked direct_paid
  exact direct.linear s v hl hr q direct_safe

private theorem turnedBlock0 : turned.Across true turnedL 0 4194304 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [49152, 98304, 196608, 393216, 786432, 1572864, 2359296, 2752512, 2949120, 3047424, 3096576, 3145728, 3670016, 3932160, 4063232, 4128768, 4161536]) (by decide +kernel)

private theorem turnedBlock1 : turned.Across true turnedL 4194304 7340032 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [4718592, 4980736, 5111808, 5177344, 5210112, 5242880, 5767168, 6029312, 6160384, 6225920, 6258688, 6291456, 6815744, 7077888, 7208960, 7274496, 7307264]) (by decide +kernel)

private theorem turnedBlock2 : turned.Across true turnedL 7340032 9486336 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [7602176, 7864320, 8126464, 8257536, 8323072, 8355840, 8388608, 8650752, 8781824, 8912896, 9043968, 9175040, 9240576, 9306112, 9371648, 9404416, 9437184]) (by decide +kernel)

private theorem turnedBlock3 : turned.Across true turnedL 9486336 10518528 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [9535488, 9584640, 9633792, 9682944, 9732096, 9781248, 9830400, 9879552, 9928704, 9977856, 10027008, 10076160, 10125312, 10174464, 10223616, 10321920, 10420224]) (by decide +kernel)

private theorem turnedBlock4 : turned.Across true turnedL 10518528 12042240 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [10616832, 10715136, 10813440, 10911744, 11010048, 11108352, 11206656, 11304960, 11403264, 11501568, 11599872, 11698176, 11796480, 11845632, 11894784, 11943936, 11993088]) (by decide +kernel)

private theorem turnedBlock5 : turned.Across true turnedL 12042240 13631488 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [12091392, 12140544, 12189696, 12238848, 12288000, 12337152, 12386304, 12435456, 12484608, 12582912, 12615680, 12648448, 12713984, 12845056, 12976128, 13107200, 13369344]) (by decide +kernel)

private theorem turnedBlock6 : turned.Across true turnedL 13631488 17039360 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [13664256, 13697024, 13762560, 13893632, 14155776, 14680064, 14712832, 14745600, 14811136, 14942208, 15204352, 15728640, 15769600, 15810560, 15892480, 16056320, 16384000]) (by decide +kernel)

private theorem turnedBlock7 : turned.Across true turnedL 17039360 20971520 :=
  Book.tested (Book.checked turned_paid).1
    (mesh := [18350080]) (by decide +kernel)

theorem turned_safe : turned.Safe true turnedL := by
  apply Book.Across.safe
  exact (((((((turnedBlock0.join turnedBlock1).join turnedBlock2).join turnedBlock3).join turnedBlock4).join turnedBlock5).join turnedBlock6).join turnedBlock7)

theorem turned_linear {p : Schedule} {Γ : Context} (s : Supply p) :
    Linear p Γ (target true) 0 (due true) := by
  obtain ⟨v,hl,hr,q⟩ := Book.checked turned_paid
  exact turned.linear s v hl hr q turned_safe

theorem derive {p : Schedule} (s : Supply p) : Derives p [] [rows] := by
  refine .add (a := tiltedRow) (.linear (turned_linear s)) ?_
  refine .add (a := realRow) (.linear (direct_linear s)) ?_
  exact .finish (Δ := rows) List.mem_cons_self (fun _ h ↦ h)

theorem root_rows : Derives chart [] [rows] := derive supplied

theorem orient {p : Schedule} (s : Supply p) (h : Children p) :
    Derives p [Fact.arc tone (π/2) (π/2)] [[leftHalf]] :=
  RootArc.orient s.tone (derive s) h

end Ruler170.Branches.Trees.Even

namespace Erdos170
open Filter Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Branches Ruler170.Branches.Trees
open scoped Topology

theorem erdos170.even_value {p q : Schedule} (s : Even.Supply p) (h : RootArc.Children p)
    (loc : Derives q [leftHalf] requested) {B : Source} (g : Affine.PositiveProgram B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ n : ℕ, |(Short.value n : ℝ) - erdos170.answer| < (1/2:ℝ)^n :=
  erdos170.root_value s.tone (Even.derive s) h loc g

end Erdos170

open Ruler170.Branches.Trees.Even
#check @derive
#check @root_rows
#check @Erdos170.erdos170.even_value
#print axioms direct_safe
#print axioms turned_safe
#print axioms derive
#print axioms root_rows
#print axioms Erdos170.erdos170.even_value
