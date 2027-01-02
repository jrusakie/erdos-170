module

public import Ruler170.PriceFits
public import Ruler170.PriceAutoRows

/-! Cota integral de la autocorrelación en los cuatro tramos y anulación posterior. -/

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

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

open Ruler170.Jets.Ranges

include d

theorem auto_price : 4 * weighted u.eta 4 ≤ 190 := by
  have autoFit := auto_fits d
  have auto0 : Boxed u.eta 0.05 0.16 6.7 := by
    apply autoFit.box (n := 105) (i := 116) (k := 670) Auto.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have auto1 : Boxed u.eta 0.16 0.25 4.1 := by
    apply autoFit.box (n := 116) (i := 125) (k := 410) Auto.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have auto2 : Boxed u.eta 0.25 0.35 2.2 := by
    apply autoFit.box (n := 125) (i := 135) (k := 220) Auto.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have auto3 : Boxed u.eta 0.35 0.85 2.1 := by
    apply autoFit.box (n := 135) (i := 185) (k := 210) Auto.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have e : flux u.eta 4 1.11 = flux u.eta 4 0.85 := by
    refine stopped _ _ (by norm_num) (fun x hx ↦ ?_)
    rw [eta_eq,Gap.far_zero u.slope u.slope (show 1-u.b < x by
      linarith only [hx.1,(begin_bound d).1])]
  rw [weighted,← flux_sub,e]
  linarith only [growth br500 br1600 (by norm_num) auto0,
    growth br1600 br2500 (by norm_num) auto1,growth br2500 br3500 (by norm_num) auto2,
    growth br3500 br8500 (by norm_num) auto3]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.auto_price
#print axioms Wide.auto_price
