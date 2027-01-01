module

public import Ruler170.SmoothDual

/-! De la segunda diferencia a la potencia del error de filtrado. -/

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

def Budget (b w : ℝ) (f g : Test) : Prop :=
  ∀ s : ℝ, |s| ≤ 0.055 → Spectral.weight (probe b w f g s) ≤ (2*radius s)^2

variable {b w : ℝ} {f g : Test} (hw : w ≤ 0.055) (z : Budget b w f g)
include hw z

theorem single_part {h : ℝ → ℝ} (a : Signal h) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (e : Shares.confined w μ) :
    |∫ s, dot h (probe b w f g s) ∂μ| ≤ 2*√(Spectral.weight h) * ∫ s, bill s ∂μ := by
  rw [← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((bill_int e).const_mul _) ?_
  filter_upwards [e] with s hs
  have E := z s ((abs_le.mpr ⟨hs.1,hs.2⟩).trans hw)
  have V := Forms.nonnegative h
  have W := radius_pos s
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tangent s) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,show (2*√(Spectral.weight h)*radius s)^2 =
       Spectral.weight h*(2*radius s)^2 by
         rw [show 2*√(Spectral.weight h)*radius s = √(Spectral.weight h)*(2*radius s) by ring,
           mul_pow,sq_sqrt V]]
  exact (Forms.schwarz a (screen_ok _ _ _ _)).trans (mul_le_mul_of_nonneg_left E V)

theorem one_factor (m : Factor) (a : enclosed w m)
    (e : m.pos.map Neg.neg = m.pos ∧ m.neg.map Neg.neg = m.neg) :
    Spectral.weight (screen b w (mix m f) (mix m g)) ≤ duty m ^ 2 := by
  let h := screen b w (mix m f) (mix m g)
  have H : Signal h := screen_ok _ _ _ _
  have E : 2*Spectral.weight h ≤ 2*√(Spectral.weight h)*duty m := by
    rw [← square,show dot h h = dot h (screen b w (mix m f) (mix m g)) from rfl,
      test_mix H b w m e f g,duty,mul_add]
    change _ ≤ 2*√(dot h h)*(∫ s, bill s ∂m.pos) + 2*√(dot h h)*(∫ s, bill s ∂m.neg)
    rw [square]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    exact add_le_add (single_part hw z H a.1) (single_part hw z H a.2)
  change Spectral.weight h ≤ _
  linarith only [sq_nonneg (√(Spectral.weight h) - duty m),E,
    sq_sqrt (Forms.nonnegative h)]

omit hw z in
theorem averaged {k : Tilt} (p : Profiles k) (v : p.Even) (h : LightProfile p)
    (r : Budget b p.width f g) :
    Shares.power (contours p b f g - plain p b f g) ≤ (0.0461/5:ℝ)^2 := by
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  rw [error_eq]
  exact one_factor p.cap r (p.N i) (p.fits i) (v i)

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.one_factor
#check @Smooth.averaged
#print axioms Smooth.one_factor
#print axioms Smooth.averaged
