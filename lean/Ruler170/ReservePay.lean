module

public import Ruler170.ReserveFree

/-! La tarifa resulta de dos cotas dirigidas para el término lineal y una sola cota cuadrática. -/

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



open Gap
variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem tariff_of_bounds {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V)
    (lo : -(linearRate u.V)*u.V ≤ first u k)
    (hi : first u k ≤ (linearRate u.V - 34.8)*u.V)
    (q : 2.05 ≤ second u k + u.β*third u k) :
    tariff u.V u.β ≤ u.available k := by
  have E := mul_le_mul_of_nonneg_left q (sq_nonneg u.β)
  have f := free_bound d r h
  have p := law_pos d
  rw [value,tariff]
  rcases le_total 0 u.β with a|a
  · rw [no_loss d k a,zero_div,abs_of_nonneg a]
    linarith only [f,p,E,mul_le_mul_of_nonneg_left lo a]
  have M : moment k ≤ 12.74*u.V := by linarith only [h.top p,p]
  rw [abs_of_nonpos a]
  linarith only [f,p,E,mul_le_mul_of_nonpos_left hi a,loss_bound d r M a]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.tariff_of_bounds
#print axioms Reserve.tariff_of_bounds
