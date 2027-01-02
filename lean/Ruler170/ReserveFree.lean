module

public import Ruler170.ReserveCrossing

/-! Término independiente de la deuda completa para las dos bandas de varianza. -/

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

theorem slack_upper (k : Tilt) :
    slackPrice u k ≤ 0.65*(0.00121*(moment k+2*u.V) + 2.2*sumFour u k) := by
  have E := integral_mono_measure k.dom (ae_of_all _ (slack_mean d))
    ((Borel.good (crossingMean u)).integrable k.K).smul_measure_nnreal
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at E
  change (∫ x, (crossingMean u).val x ∂k.H) ≤ 1.3*(∫ x, (crossingMean u).val x ∂k.K) at E
  have J := quart_outer d k 0.00121 2.2
  have I := upper_symmetric k.symm (Borel.good (crossingMean u))
    (J.const_mul (1/2:ℝ)) (by
      filter_upwards [k.band] with s h
      change _ ≤ 2*(1/2 * ∫ z, quart 0.00121 2.2 (z+s) ∂u.law)
      linarith only [cross_bound d h])
  rw [integral_const_mul,quart_sum d] at I
  rw [crossing_cost]
  linarith only [I,E]

theorem slack_paid {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    slackPrice u k ≤ 0.034*u.V := by
  linarith only [slack_upper d k,sumFour_le d r h,law_pos d,h.top (law_pos d)]

theorem free_bound {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    (basic u.V + 0.002)*u.V ≤ free u k := by
  rw [free_cost]
  linarith only [margin d r h,kk_price d r h,slack_paid d r h]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.slack_upper
#check @Reserve.slack_paid
#check @Reserve.free_bound
#print axioms Reserve.slack_upper
#print axioms Reserve.slack_paid
#print axioms Reserve.free_bound
