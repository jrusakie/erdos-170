module

public import Ruler170.GapTrackBound
import Ruler170.GapDataLeftD
import Ruler170.GapDataLeftN
import Ruler170.GapDataLeftR
import Ruler170.GapDataCenterD
import Ruler170.GapDataCenterN
import Ruler170.GapDataCenterR
import Ruler170.GapDataRightD
import Ruler170.GapDataRightN
import Ruler170.GapDataRightR

/-! Las nueve comparaciones de valor y sus consecuencias en el intervalo entero del parámetro. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

open Curve in
theorem samples : Samples where
  left := of_bounds LeftD.certified LeftR.certified LeftN.certified
  center := of_bounds CenterD.certified CenterR.certified CenterN.certified
  right := of_bounds RightD.certified RightR.certified RightN.certified

theorem three : Three := samples.three

variable {u : Front} {A : Axes} {Z : Test}

theorem short (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) (v : p.Even) (m : Scaled k u.V) (h : u.V ≤ 0.00001622) :
    ShortRates u k :=
  short_rates d p v m h (three.all d).1 (three.all d).2

theorem long (d : Domain (exactSource A Z) u) : Long (R u).val 0.000005 :=
  samples.long d

theorem long_step (j : Long (R u).val 0.000005) (k : Tilt)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) b₀) :
    3.42*t^2 - 0.0007*t - 0.0000025 - (32*t+0.86)/2*moment k ≤ changeStep u k t := by
  have g : Good (fun s ↦ (R u).val s - (R u).val (s+t)) :=
    (Borel.good (R u)).sub ((Borel.good (R u)).comp (measurable_id.add measurable_const))
  have b := (square_int k).const_mul (32*t+0.86)
  have h : (∫ s, 2*(3.42*t^2-0.0007*t) - 0.000005 - (32*t+0.86)*s^2 ∂k.K) ≤
      2*changeStep u k t := by
    apply symmetric k.symm g ((integrable_const _).sub b)
    exact k.band.mono (j t ht)
  rw [integral_sub (integrable_const _) b,integral_const,probReal_univ,one_smul,
    integral_const_mul] at h
  unfold moment
  linarith only [h]

theorem from_program (h : Program) : DirectProgram := three.direct h

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.samples
#check @Gap.three
#check @Gap.short
#check @Gap.long
#check @Gap.long_step
#check @Gap.from_program
#print axioms Gap.samples
#print axioms Gap.three
#print axioms Gap.short
#print axioms Gap.long
#print axioms Gap.long_step
#print axioms Gap.from_program
