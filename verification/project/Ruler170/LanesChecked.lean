module

public import Ruler170.LanesRowsA
public import Ruler170.LanesRowsB
public import Ruler170.LanesRowsC
public import Ruler170.LanesRowsD
public import Ruler170.LanesRowsE
public import Ruler170.LanesRowsF
public import Ruler170.LanesRowsG
public import Ruler170.LanesRowsH

/-!
# Every row, the full size and the column accumulator
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

def witness : Vec :=
  groupA ++ groupB ++ groupC ++ groupD ++ groupE ++ groupF ++ groupG ++ groupH

theorem size : witness.length = 400 := by
  simp only [witness,List.length_append,lengthA,lengthB,lengthC,lengthD,lengthE,lengthF,lengthG,lengthH]

theorem complete : model.batch 0 witness = true := by
  simp only [witness,merge,List.length_append,lengthA,lengthB,lengthC,lengthD,lengthE,lengthF,lengthG]
  norm_num only
  simp only [checkA,checkB,checkC,checkD,checkE,checkF,checkG,checkH,Bool.and_self]

theorem columns : cols witness = true := by decide +kernel

theorem certificate : Certified model witness := ⟨valid,size,complete,columns⟩

end Ruler170.Lanes
#print axioms Ruler170.Lanes.certificate
