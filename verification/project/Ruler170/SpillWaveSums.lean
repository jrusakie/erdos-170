module

public import Ruler170.SpillWaveBoxes

/-! Acumulación y recuento de los intervalos a ambos lados de t. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem totals1602 : Totals (wave u) 0.1602 0.36898 0.194406 :=
  (totals800 d).step br800 br1602 (wave1602 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals2000 : Totals (wave u) 0.2 0.460991 0.21619 :=
  (totals1602 d).step br1602 br2000 (wave2000 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals2500 : Totals (wave u) 0.25 0.558569 0.232321 :=
  (totals2000 d).step br2000 br2500 (wave2500 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals3000 : Totals (wave u) 0.3 0.622141 0.239367 :=
  (totals2500 d).step br2500 br3000 (wave3000 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals4000 : Totals (wave u) 0.4 0.794622 0.249857 :=
  (totals3000 d).step br3000 br4000 (wave4000 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals4600 : Totals (wave u) 0.46 1.091406 0.259375 :=
  (totals4000 d).step br4000 br4600 (wave4600 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals5000 : Totals (wave u) 0.5 1.332747 0.264564 :=
  (totals4600 d).step br4600 br5000 (wave5000 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals5500 : Totals (wave u) 0.55 1.883087 0.272818 :=
  (totals5000 d).step br5000 br5500 (wave5500 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals6000 : Totals (wave u) 0.6 2.727316 0.281306 :=
  (totals5500 d).step br5500 br6000 (wave6000 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals8500 : Totals (wave u) 0.85 12.275442 0.310215 :=
  (totals6000 d).step br6000 br8500 (wave8500 d) (by norm_num) (by norm_num) (by norm_num)

theorem totals10000 : Totals (wave u) 1 20.562341 0.315282 :=
  (totals8500 d).step br8500 br10000 (wave10000 d) (by norm_num) (by norm_num) (by norm_num)

theorem right_wave : 4*flux (wave u) (-4) 1 ≤ 0.32 :=
  (totals10000 d).down.trans (by norm_num)

theorem crest_middle : Crest (wave u) 0.3 0.46 0.3 :=
  (Crest.join
    (Totals.crest (totals3000 d) br3000 br4000 (wave4000 d) (by norm_num) (by norm_num))
    (Totals.crest (totals4000 d) br4000 br4600 (wave4600 d) (by norm_num) (by norm_num)))

theorem crest_end : Crest (wave u) 0.46 1 0.445 :=
  (Crest.join
    (Crest.join
    (Crest.join
    (Crest.join
    (Totals.crest (totals4600 d) br4600 br5000 (wave5000 d) (by norm_num) (by norm_num))
    (Totals.crest (totals5000 d) br5000 br5500 (wave5500 d) (by norm_num) (by norm_num)))
    (Totals.crest (totals5500 d) br5500 br6000 (wave6000 d) (by norm_num) (by norm_num)))
    (Totals.crest (totals6000 d) br6000 br8500 (wave8500 d) (by norm_num) (by norm_num)))
    (Totals.crest (totals8500 d) br8500 br10000 (wave10000 d) (by norm_num) (by norm_num)))

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.right_wave
#check @Wide.crest_middle
#check @Wide.crest_end
#print axioms Wide.right_wave
#print axioms Wide.crest_middle
#print axioms Wide.crest_end
