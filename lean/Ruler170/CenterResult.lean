module

public import Ruler170.CenterPrice

/-! Precio de la carga central para toda ley factible en el dominio. -/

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
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary Ruler170.Jets.Ranges

open Kink

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem center_price (v : u.V ≤ 0.00001622) {k : Tilt} (p : Profiles k)
    (ev : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loA u.hiA) ≤ 0.095^2 := by
  obtain ⟨l,r⟩ := begin_bound d
  apply (pair_bound (α := 5/4) (γ := 5) p (by linarith only [l]) ev
    (by norm_num) (by norm_num) (by norm_num) L u.loA u.hiA).trans
  obtain ⟨z,x⟩ := linked d
  have E : weighted u.loA (-4) ≤ Kink.limit 60 * 0.818732 := by
    refine weighted_bound d v ?_ z (fun t ht ↦ ?_)
    · exact (Polygon.properties Polygon.Low.valid).1.trans (by norm_num)
    exact (exp_le_exp.mpr (by linarith only [ht.1] : -4*t ≤ -4*0.05)).trans br500.down.2
  have F : weighted u.hiA 4 ≤ Kink.limit 41 * 103.56 := by
    refine weighted_bound d v ?_ x (fun t ht ↦ ?_)
    · exact (Polygon.properties Polygon.High.valid).1.trans (by norm_num)
    exact (exp_le_exp.mpr (by linarith only [ht.2] : 4*t ≤ 4*1.16)).trans br11600.up.2
  unfold Kink.limit at E F
  linarith only [E,F,left_price r u.loA,right_price l u.hiA]

theorem charges (v : u.V ≤ 0.00001622) {k : Tilt} (p : Profiles k)
    (ev : p.Even) (L : Light k) {s : ℝ}
    (l : Shares.power (contours p u.b u.loL u.hiL) ≤ s^2) :
    u.Charges p s 0.095 30 :=
  ⟨l,center_price d v p ev L,force d v p ev L⟩

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.center_price
#check @Wide.charges
#print axioms Wide.center_price
#print axioms Wide.charges
