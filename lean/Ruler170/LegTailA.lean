module

public import Ruler170.StripFringe
public import Ruler170.LegCompactA
public import Ruler170.LegRim0A
public import Ruler170.LegRim1A
public import Ruler170.LegRim2A

/-! Verificación espectral de la fila A del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegA
open Strip
noncomputable section

open Ruler170.Affine.Spill.Filtration Ruler170.Assembly

theorem beyond {r v : ℝ} (h : 0 ≤ r) (s : r ≤ 0.055) (l : Assembly.cut 16 ≤ v) :
    Tail tab.single r 13.27 v := by
  have B : secondAbs tab.clip ≤ 0.03558 := by
    rw [(tab.abs_prices approved).2.2]
    exact tally.second.trans (by norm_num [fee])
  apply tail_of_tests (Z:=28) (L:=price 1995040850) (by norm_num) B
    (by norm_num [Assembly.cut,price,ticks]) h s l interior
  intro x _ a
  exact remote (rim0Bound a) (rim1Bound a) (rim2Bound a)

end
end Ruler170.FinitePoly.LegA
#check @Ruler170.FinitePoly.LegA.beyond
#print axioms Ruler170.FinitePoly.LegA.beyond
