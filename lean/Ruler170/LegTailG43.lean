module

public import Ruler170.StripFringe
public import Ruler170.LegCompactG43
public import Ruler170.LegRim0G43
public import Ruler170.LegRim1G43
public import Ruler170.LegRim2G43

/-! Verificación espectral de la fila G43 del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegG43
open Strip
noncomputable section

open Ruler170.Affine.Spill.Filtration Ruler170.Assembly

theorem beyond {r v : ℝ} (h : 0 ≤ r) (s : r ≤ 0.055) (l : Assembly.cut 80 ≤ v) :
    Tail tab.single r 43.5 v := by
  have B : secondAbs tab.clip ≤ 0.00552 := by
    rw [(tab.abs_prices approved).2.2]
    exact tally.second.trans (by norm_num [fee])
  apply tail_of_tests (Z:=64) (L:=price 79841399) (by norm_num) B
    (by norm_num [Assembly.cut,price,ticks]) h s l interior
  intro x _ a
  exact remote (rim0Bound a) (rim1Bound a) (rim2Bound a)

end
end Ruler170.FinitePoly.LegG43
#check @Ruler170.FinitePoly.LegG43.beyond
#print axioms Ruler170.FinitePoly.LegG43.beyond
