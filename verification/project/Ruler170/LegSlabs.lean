module

public import Ruler170.LegSigns
public import Ruler170.FilterLegSlab
public import Ruler170.LegBookA
public import Ruler170.LegBookB
public import Ruler170.LegBookC
public import Ruler170.LegBookG43
public import Ruler170.LegBookG80c

/-! Las cinco bandas de Legendre con sus tarifas y sus momentos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Ruler170.Affine.Spill.Filtration

theorem LegA.slab : Slab LegA.tab.single 1 13.27 0.055 11.4 := by
  apply Panel.band LegA.approved LegA.tally LegA.contact
  constructor
  · norm_num
  · norm_num [fee]
  · norm_num [fee]
  · constructor <;> norm_num [basicFee,nearFee,lateFee,fee]
  all_goals norm_num

theorem LegB.slab : Slab LegB.tab.single 1 16 0.055 11.4 := by
  apply Panel.band LegB.approved LegB.tally LegB.contact
  constructor
  · norm_num
  · norm_num [fee]
  · norm_num [fee]
  · constructor <;> norm_num [basicFee,nearFee,lateFee,fee]
  all_goals norm_num

theorem LegC.slab : Slab LegC.tab.single 1 21 0.055 11.4 := by
  apply Panel.band LegC.approved LegC.tally LegC.contact
  constructor
  · norm_num
  · norm_num [fee]
  · norm_num [fee]
  · constructor <;> norm_num [basicFee,nearFee,lateFee,fee]
  all_goals norm_num

theorem LegG43.slab : Slab LegG43.tab.single 1 43.5 0.055 11.4 := by
  apply Panel.band LegG43.approved LegG43.tally LegG43.contact
  constructor
  · norm_num
  · norm_num [fee]
  · norm_num [fee]
  · constructor <;> norm_num [basicFee,nearFee,lateFee,fee]
  all_goals norm_num

theorem LegG80c.slab : Slab LegG80c.tab.single 1 80 0.055 11.4 := by
  apply Panel.band LegG80c.approved LegG80c.tally LegG80c.contact
  constructor
  · norm_num
  · norm_num [fee]
  · norm_num [fee]
  · constructor <;> norm_num [basicFee,nearFee,lateFee,fee]
  all_goals norm_num

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.LegA.slab
#check @Ruler170.FinitePoly.LegB.slab
#check @Ruler170.FinitePoly.LegC.slab
#check @Ruler170.FinitePoly.LegG43.slab
#check @Ruler170.FinitePoly.LegG80c.slab
#print axioms Ruler170.FinitePoly.LegA.slab
#print axioms Ruler170.FinitePoly.LegB.slab
#print axioms Ruler170.FinitePoly.LegC.slab
#print axioms Ruler170.FinitePoly.LegG43.slab
#print axioms Ruler170.FinitePoly.LegG80c.slab
