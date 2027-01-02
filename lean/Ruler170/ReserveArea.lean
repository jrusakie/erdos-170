module

public import Ruler170.ReserveEnvelope

/-! La integral de una rampa y su segundo momento condicionado. -/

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

def frontArea (b : ℝ) : X := Borel.lift (volume.restrict (Ioc b 1))

theorem hinge_area (b z : ℝ) :
    (Borel.slice (frontArea b) (hinge b)).val z ≤ negSquare (-(z-0.086))/2 := by
  change (∫ x in Ioc b 1, (hinge b).val (x-z)) ≤ _
  rw [← wedge_area b]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc b 1) (wedge_int b (z-0.086))
    (ae_of_all _ (wedge_nonneg _ _)))
  refine integral_mono_ae ((Borel.good (shift z (hinge b))).integrable _)
    ((wedge_int b (z-0.086)).integrableOn) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change max (min (b-(x-z)-0.086) 1) 0 ≤ _
  exact max_le ((min_le_left _ _).trans (by linarith only [wedge_above hx.1 (z-0.086)]))
    (wedge_nonneg _ _ _)

theorem conditional_scalar {s : ℝ} (l : 0.036 ≤ s) (h : s ≤ 0.11) :
    (max (s-0.086) 0)^2 + 2*0.00001622 ≤ 0.0503*negSquare (-s) := by
  rw [negSquare,min_eq_left (by linarith only [l]),neg_sq]
  rcases le_total s 0.086 with a|a
  · rw [max_eq_right (sub_nonpos.mpr a)]
    linarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.036) l]
  rw [max_eq_left (sub_nonneg.mpr a)]
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h),h]

theorem cut_square (s z : ℝ) :
    negSquare (-(z+s-0.086)) ≤ (max (s-0.086) 0)^2 + 2*max (s-0.086) 0*z + z^2 := by
  rw [← add_sq,negSquare]
  rcases le_total 0 (z+s-0.086) with a|a
  · rw [min_eq_left (neg_nonpos.mpr a),neg_sq]
    exact pow_le_pow_left₀ a (by linarith only [le_max_left (s-0.086) (0:ℝ)]) _
  rw [min_eq_right (neg_nonneg.mpr a),zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem conditional_area (v : u.V ≤ 0.00001622) {s : ℝ} (h : s ≤ 0.11) :
    (Borel.slice (frontArea u.b) (mean u.law (hinge u.b))).val s ≤
      0.02515*negSquare (-s) := by
  rw [slice_mean]
  have i : Integrable (fun z ↦ (Borel.slice (frontArea u.b) (hinge u.b)).val (z+s)) u.law :=
    ((Borel.good _).comp (measurable_id.add measurable_const)).integrable _
  rcases le_or_gt s 0.036 with l|l
  · refine le_trans (integral_nonpos_of_ae ?_) (mul_nonneg (by norm_num) (negSquare_nonneg _))
    filter_upwards [d.support] with z hz
    refine (hinge_area u.b (z+s)).trans ?_
    rw [negSquare,min_eq_right (by linarith only [l,hz.2])]
    norm_num
  let a := max (s-0.086) 0
  have I : Integrable (fun z : ℝ ↦ z) u.law := law_int d continuous_id
  have J : Integrable (fun z : ℝ ↦ z^2) u.law := law_int d (by fun_prop)
  have L : (∫ z, (Borel.slice (frontArea u.b) (hinge u.b)).val (z+s) ∂u.law) ≤
      ∫ z, (a^2+2*a*z+z^2)/2 ∂u.law := by
    refine integral_mono i ((((integrable_const _).add (I.const_mul _)).add J).div_const _) ?_
    intro z
    exact (hinge_area u.b (z+s)).trans (div_le_div_of_nonneg_right (cut_square s z) (by norm_num))
  have IJ : Integrable (fun z ↦ a^2+2*a*z) u.law := (integrable_const _).add (I.const_mul _)
  rw [integral_div,integral_add IJ J,
    integral_add (integrable_const _) (I.const_mul _),integral_const,smul_eq_mul,d.mass,one_mul,
    integral_const_mul,Wide.law_zero d,d.moment,mul_zero] at L
  dsimp only [a] at L
  linarith only [L,v,conditional_scalar l.le h]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.hinge_area
#check @Reserve.conditional_scalar
#check @Reserve.cut_square
#check @Reserve.conditional_area
#print axioms Reserve.hinge_area
#print axioms Reserve.conditional_scalar
#print axioms Reserve.cut_square
#print axioms Reserve.conditional_area
