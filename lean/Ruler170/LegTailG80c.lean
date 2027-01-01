module

public import Ruler170.StripFringe
public import Ruler170.LegCompactG80c
public import Ruler170.LegRim0G80c
public import Ruler170.LegRim1G80c
public import Ruler170.LegRim2G80c

/-! Verificación espectral de la fila G80c del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegG80c
open Strip
noncomputable section

open Ruler170.Affine.Spill.Filtration Ruler170.Assembly

theorem beyond {r v : ℝ} (h : 0 ≤ r) (s : r ≤ 0.055) (l : Assembly.cut 358 ≤ v) :
    Tail tab.single r 80 v := by
  have B : secondAbs tab.clip ≤ 0.002 := by
    rw [(tab.abs_prices approved).2.2]
    exact tally.second.trans (by norm_num [fee])
  apply tail_of_tests (Z:=108) (L:=price 3982039) (by norm_num) B
    (by norm_num [Assembly.cut,price,ticks]) h s l interior
  intro x _ a
  exact remote (rim0Bound a) (rim1Bound a) (rim2Bound a)

end
end Ruler170.FinitePoly.LegG80c
#check @Ruler170.FinitePoly.LegG80c.beyond
#print axioms Ruler170.FinitePoly.LegG80c.beyond
