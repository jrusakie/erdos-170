module

public import Ruler170.LawResult

/-! Precio de una traslación simétrica y su mayorante por tres momentos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

def radius (s : ℝ) :=
  0.0115*√|s| + 5.91*|s| * √|s| + 23.5*s^2 + 2e-7

def bill (s : ℝ) :=
  0.0115*(0.045 + 100*|s|/18) + 5.91*(0.0575*|s| + 100*s^2/23) + 23.5*s^2 + 2e-7

theorem radius_pos (s : ℝ) : 0 ≤ radius s := by unfold radius; positivity

theorem tangent (s : ℝ) : radius s ≤ bill s := by
  have E := Real.sq_sqrt (abs_nonneg s)
  have A : √|s| ≤ 0.045 + 100*|s|/18 := by
    linarith only [sq_nonneg (√|s| - 0.09),E]
  have B : √|s| ≤ 0.0575 + 100*|s|/23 := by
    linarith only [sq_nonneg (√|s| - 0.115),E]
  have C := mul_le_mul_of_nonneg_left B (abs_nonneg s)
  unfold radius bill
  linarith only [A,C,sq_abs s]

def duty (m : Factor) := (∫ s, bill s ∂m.pos) + ∫ s, bill s ∂m.neg

def LightProfile {k : Tilt} (p : Profiles k) : Prop :=
  ∑ i, duty (p.N i)^2 ≤ (0.0461/5:ℝ)^2

theorem duty_nonneg (m : Factor) : 0 ≤ duty m :=
  add_nonneg (integral_nonneg (fun s ↦ (radius_pos s).trans (tangent s)))
    (integral_nonneg (fun s ↦ (radius_pos s).trans (tangent s)))

theorem bill_int {w : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (a : Shares.confined w μ) : Integrable bill μ := by
  have H : Continuous bill := by unfold bill; fun_prop
  have E : IntegrableOn bill (Icc (-w) w) μ := H.integrableOn_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem a] at E

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.tangent
#check @Smooth.bill_int
#check @Smooth.duty_nonneg
#print axioms Smooth.tangent
#print axioms Smooth.bill_int
#print axioms Smooth.duty_nonneg
