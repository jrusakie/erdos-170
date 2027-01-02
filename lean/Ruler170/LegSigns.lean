module

public import Ruler170.FilterKernelSign
public import Ruler170.LegFloorA
public import Ruler170.LegRoofA
public import Ruler170.LegLowA
public import Ruler170.LegHighA
public import Ruler170.LegJointA
public import Ruler170.LegFloorB
public import Ruler170.LegRoofB
public import Ruler170.LegLowB
public import Ruler170.LegHighB
public import Ruler170.LegJointB
public import Ruler170.LegFloorC
public import Ruler170.LegRoofC
public import Ruler170.LegLowC
public import Ruler170.LegHighC
public import Ruler170.LegJointC
public import Ruler170.LegFloorG43
public import Ruler170.LegRoofG43
public import Ruler170.LegLowG43
public import Ruler170.LegHighG43
public import Ruler170.LegJointG43
public import Ruler170.LegFloorG80c
public import Ruler170.LegRoofG80c
public import Ruler170.LegLowG80c
public import Ruler170.LegHighG80c
public import Ruler170.LegJointG80c

/-! Signos inclinados de las cinco filas en el intervalo real completo. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Ruler170.Affine.Spill.Filtration

namespace LegA

theorem caps : tab.Bounds :=
  tab.bounds approved (f:=wFloor) (g:=wRoof) (a:=wLow) (b:=wHigh)
    testFloor testRoof testLow testHigh

theorem signs {a : ℝ} (h : a ∈ Icc (0:ℝ) 0.22) : Signs tab.single a 1 :=
  Panel.inclined approved caps h

end LegA

namespace LegB

theorem caps : tab.Bounds :=
  tab.bounds approved (f:=wFloor) (g:=wRoof) (a:=wLow) (b:=wHigh)
    testFloor testRoof testLow testHigh

theorem signs {a : ℝ} (h : a ∈ Icc (0:ℝ) 0.22) : Signs tab.single a 1 :=
  Panel.inclined approved caps h

end LegB

namespace LegC

theorem caps : tab.Bounds :=
  tab.bounds approved (f:=wFloor) (g:=wRoof) (a:=wLow) (b:=wHigh)
    testFloor testRoof testLow testHigh

theorem signs {a : ℝ} (h : a ∈ Icc (0:ℝ) 0.22) : Signs tab.single a 1 :=
  Panel.inclined approved caps h

end LegC

namespace LegG43

theorem caps : tab.Bounds :=
  tab.bounds approved (f:=wFloor) (g:=wRoof) (a:=wLow) (b:=wHigh)
    testFloor testRoof testLow testHigh

theorem signs {a : ℝ} (h : a ∈ Icc (0:ℝ) 0.22) : Signs tab.single a 1 :=
  Panel.inclined approved caps h

end LegG43

namespace LegG80c

theorem caps : tab.Bounds :=
  tab.bounds approved (f:=wFloor) (g:=wRoof) (a:=wLow) (b:=wHigh)
    testFloor testRoof testLow testHigh

theorem signs {a : ℝ} (h : a ∈ Icc (0:ℝ) 0.22) : Signs tab.single a 1 :=
  Panel.inclined approved caps h

end LegG80c

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.LegA.signs
#check @Ruler170.FinitePoly.LegB.signs
#check @Ruler170.FinitePoly.LegC.signs
#check @Ruler170.FinitePoly.LegG43.signs
#check @Ruler170.FinitePoly.LegG80c.signs
#print axioms Ruler170.FinitePoly.LegA.signs
#print axioms Ruler170.FinitePoly.LegB.signs
#print axioms Ruler170.FinitePoly.LegC.signs
#print axioms Ruler170.FinitePoly.LegG43.signs
#print axioms Ruler170.FinitePoly.LegG80c.signs
