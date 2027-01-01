module

public import Ruler170.ReserveKKMean

/-! Pago uniforme de la ley doble con su cuarto momento. -/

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

theorem fourth_nonneg (μ : Measure ℝ) : 0 ≤ mFour μ :=
  integral_nonneg (fun _ ↦ by positivity)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem kk_fourth (f : Test) {c : ℝ} (h : ∀ t, |t| ≤ 0.1 → f.val t ≤ c*t^4) :
    read f u.KK ≤ c*(2*mFour u.law + 24*u.V^2) := by
  have E : read f u.KK ≤ ∫ s, c*(s^4 + 12*u.V*s^2 + mFour u.law) ∂u.law := by
    refine integral_mono_ae ((Borel.good (Borel.slice u.J f)).integrable u.law)
      (law_int d (by fun_prop)) ?_
    filter_upwards [d.support] with s hs
    change (∫ z, f.val (z-s) ∂u.law) ≤ _
    rw [← fourth_difference d,← integral_const_mul]
    refine integral_mono_ae
      (((Borel.good f).comp (measurable_id.sub measurable_const)).integrable _)
      (law_int d (by fun_prop)) ?_
    filter_upwards [d.support] with z hz
    exact h _ (abs_le.mpr ⟨by linarith only [hz.1,hs.2],by linarith only [hz.2,hs.1]⟩)
  have I := law_int d (by fun_prop : Continuous (fun x : ℝ ↦ x^4 + 12*u.V*x^2))
  have J := law_int d (by fun_prop : Continuous (fun x : ℝ ↦ x^4))
  have K := law_int d (by fun_prop : Continuous (fun x : ℝ ↦ x^2))
  rw [integral_const_mul,integral_add I (integrable_const _),
    integral_add J (K.const_mul _),integral_const_mul,integral_const,d.mass,one_smul,d.moment] at E
  unfold mFour at *
  linarith only [E]

theorem kk_price {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    u.A^2*read (doublePrice u k) u.KK ≤ 0.05*u.V := by
  have p := law_pos d
  have T : 2*mFour u.law + 24*u.V^2 ≤ 0.010390*u.V :=
    by linarith only [law_four d,mul_le_mul_of_nonneg_right r p,p]
  have J := kk_fourth d (doublePrice u k) (fun _ e ↦ double_mean d k e)
  have C : 9e7*mFour k.K ≤ 720000*u.V := by linarith only [h.four]
  have P : 0 ≤ 2*mFour u.law + 24*u.V^2 :=
    add_nonneg (mul_nonneg (by norm_num) (fourth_nonneg _)) (by positivity)
  have E := J.trans (mul_le_mul C T P (by positivity))
  have U := pow_le_pow_left₀ (show 0 ≤ u.A by linarith only [d.A.1]) d.A.2 2
  refine (mul_le_mul_of_nonneg_left E (sq_nonneg u.A)).trans ?_
  refine (mul_le_mul_of_nonneg_right U (by positivity : 0 ≤ 720000*u.V * (0.010390*u.V))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right r p,p]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.kk_fourth
#check @Reserve.kk_price
#print axioms Reserve.kk_fourth
#print axioms Reserve.kk_price
