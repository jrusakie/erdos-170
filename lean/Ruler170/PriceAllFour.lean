module

public import Ruler170.PriceAuto
public import Ruler170.PriceCrossRows
public import Ruler170.PriceTailRows

/-! Conclusión del precio de fuerza con las cuatro integrales demostradas. -/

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

theorem both_price : 4 * weighted (Borel.both u.P u.Y) (-4) ≤ 28.9 := by
  obtain ⟨crossFit,tailFit⟩ := both_fits d
  have cross0 : Boxed (Borel.both u.P u.Y) 0.05 0.08 8.5 := by
    apply crossFit.box (n := 105) (i := 108) (k := 850) Cross.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have cross1 : Boxed (Borel.both u.P u.Y) 0.08 0.16 7.7 := by
    apply crossFit.box (n := 108) (i := 116) (k := 770) Cross.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have cross2 : Boxed (Borel.both u.P u.Y) 0.16 0.25 5.45 := by
    apply crossFit.box (n := 116) (i := 125) (k := 545) Cross.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have cross3 : Boxed (Borel.both u.P u.Y) 0.25 0.35 2.75 := by
    apply crossFit.box (n := 125) (i := 135) (k := 275) Cross.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have cross4 : Boxed (Borel.both u.P u.Y) 0.35 0.55 1.45 := by
    apply crossFit.box (n := 135) (i := 155) (k := 145) Cross.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have cross5 : Boxed (Borel.both u.P u.Y) 0.55 0.7 4.1 := by
    apply crossFit.box (n := 155) (i := 170) (k := 410) Cross.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have cross6 : Boxed (Borel.both u.P u.Y) 0.7 0.85 6.2 := by
    apply crossFit.box (n := 170) (i := 185) (k := 620) Cross.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have tail0 : Boxed (Borel.both u.P u.Y) 0.85 1.11 6.4 := by
    apply tailFit.box (n := 85) (i := 111) (k := 640) Tail.certified
    · decide +kernel
    all_goals norm_num [tick,edge,B]
  have e := flux_inc (k := -4) (by norm_num) (by norm_num) tail0
  rw [weighted,← flux_sub]
  linarith only [e,exp_pos (-4*1.11),br8500.down.2,
    decay br500 br800 (by norm_num) cross0,decay br800 br1600 (by norm_num) cross1,
    decay br1600 br2500 (by norm_num) cross2,decay br2500 br3500 (by norm_num) cross3,
    decay br3500 br5500 (by norm_num) cross4,decay br5500 br7000 (by norm_num) cross5,
    decay br7000 br8500 (by norm_num) cross6]

theorem four : Four u := ⟨response_price d,both_price d,slope_price d,auto_price d⟩

theorem force (v : u.V ≤ 0.00001622) {k : Tilt} (p : Profiles k)
    (ev : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loF u.hiF) ≤ 30^2 :=
  force_of_four d v (four d) p ev L

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.both_price
#check @Wide.four
#check @Wide.force
#print axioms Wide.both_price
#print axioms Wide.four
#print axioms Wide.force
