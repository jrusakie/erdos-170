module

public import Ruler170.ReserveCubic

/-! El único coeficiente pendiente del saldo es el lineal. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

variable {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V)

include r h

theorem cubic_cap : |third u k| ≤ 22.22 := by
  rw [third_eq]
  exact (abs_add_le ..).trans ((add_le_add (third_linear d r h) (third_other d r h)).trans
    (by norm_num))

theorem higher_floor : 2.0719 ≤ second u k + u.β*third u k := by
  have E := mul_le_mul (beta_cap d) (cubic_cap d r h) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at E
  linarith only [(abs_le.mp E).1,second_floor d r h]

theorem tariff_of_first
    (lo : -(linearRate u.V)*u.V ≤ first u k)
    (hi : first u k ≤ (linearRate u.V - 34.8)*u.V) :
    tariff u.V u.β ≤ u.available k :=
  tariff_of_bounds d r h lo hi ((by norm_num : (2.05:ℝ) ≤ 2.0719).trans (higher_floor d r h))

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.cubic_cap
#check @Reserve.higher_floor
#check @Reserve.tariff_of_first
#print axioms Reserve.cubic_cap
#print axioms Reserve.higher_floor
#print axioms Reserve.tariff_of_first
