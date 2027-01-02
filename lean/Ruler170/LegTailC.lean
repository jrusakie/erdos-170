module

public import Ruler170.StripFringe
public import Ruler170.LegCompactC
public import Ruler170.LegRim0C
public import Ruler170.LegRim1C
public import Ruler170.LegRim2C

/-! Verificación espectral de la fila C del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegC
open Strip
noncomputable section

open Ruler170.Affine.Spill.Filtration Ruler170.Assembly

theorem beyond {r v : ℝ} (h : 0 ≤ r) (s : r ≤ 0.055) (l : Assembly.cut 43.5 ≤ v) :
    Tail tab.single r 21 v := by
  have B : secondAbs tab.clip ≤ 0.01853 := by
    rw [(tab.abs_prices approved).2.2]
    exact tally.second.trans (by norm_num [fee])
  apply tail_of_tests (Z:=48) (L:=price 269566335) (by norm_num) B
    (by norm_num [Assembly.cut,price,ticks]) h s l interior
  intro x _ a
  exact remote (rim0Bound a) (rim1Bound a) (rim2Bound a)

end
end Ruler170.FinitePoly.LegC
#check @Ruler170.FinitePoly.LegC.beyond
#print axioms Ruler170.FinitePoly.LegC.beyond
