module

public import Ruler170.PriceJensen

/-! Control de los dos pesos sin hipótesis de densidad sobre la ley. -/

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

def weighted (f : Test) (w : ℝ) :=
  ∫ x in (0.05:ℝ)..1.11, f.val x ^ 2 * exp (w*x)

theorem weighted_add (f g : Test) (w : ℝ) {a b : ℝ}
    (p : 1 < a) (q : 1 ≤ (a-1)*(b-1)) :
    weighted (f+g) w ≤ a*weighted f w + b*weighted g w := by
  unfold weighted
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((flux_int f w _ _).const_mul a) ((flux_int g w _ _).const_mul b)]
  apply intervalIntegral.integral_mono_on (by norm_num) (flux_int _ _ _ _)
    (((flux_int f w _ _).const_mul a).add ((flux_int g w _ _).const_mul b))
  intro x _
  change (f.val x + g.val x)^2 * exp (w*x) ≤ a*(f.val x ^ 2 * exp (w*x)) + b*(g.val x ^ 2 * exp (w*x))
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (young p q _ _) (exp_pos _).le

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem law_zero : (∫ z, z ∂u.law) = 0 := by
  have E := integral_map (μ := u.law) measurable_neg.aemeasurable
    (f := fun z ↦ z) measurable_id.aestronglyMeasurable
  rw [d.even] at E
  change (∫ z, z ∂u.law) = ∫ z, -z ∂u.law at E
  rw [integral_neg] at E
  linarith only [E]

theorem law_exp (v : u.V ≤ 0.00001622) {w : ℝ} (h : |w| = 4) :
    (∫ z, exp (w*z) ∂u.law) ≤ 1.001 := by
  have I := Gap.law_int d (by fun_prop : Continuous (fun z : ℝ ↦ z))
  have J := Gap.law_int d (by fun_prop : Continuous (fun z : ℝ ↦ z^2))
  have L : (∫ z, exp (w*z) ∂u.law) ≤ ∫ z, 1 + w*z + 16*z^2 ∂u.law := by
    refine integral_mono_ae (Gap.law_int d (by fun_prop))
      (((integrable_const 1).add (I.const_mul w)).add (J.const_mul 16)) ?_
    filter_upwards [d.support] with z hz
    have r : |w*z| ≤ 1 := by
      rw [abs_mul,h]
      linarith only [(abs_lt.mpr hz : |z| < 1/20)]
    have e := (abs_le.mp (abs_exp_sub_one_sub_id_le r)).2
    rw [mul_pow,← sq_abs w,h] at e
    change exp (w*z) ≤ 1 + w*z + 16*z^2
    linarith only [e]
  have ij : Integrable (fun z ↦ 1+w*z) u.law := (integrable_const 1).add (I.const_mul w)
  rw [integral_add ij (J.const_mul 16),
    integral_add (integrable_const 1) (I.const_mul w),integral_const,
    smul_eq_mul,d.mass,integral_const_mul,integral_const_mul,law_zero d,d.moment,mul_zero] at L
  linarith only [L,v]

theorem law_flux (v : u.V ≤ 0.00001622) (f : Test) {w : ℝ} (h : |w| = 4) :
    weighted (mean u.law f) w ≤ 1.001 * flux f w 1.16 := by
  have E := joint_flux u.law f w
  have a : (0.05:ℝ) ≤ 1.11 := by norm_num
  have n : 0 ≤ flux f w 1.16 := by
    rw [← flux_zero f w]
    exact flux_mono f w (by norm_num)
  have m : weighted (mean u.law f) w ≤
      ∫ x in Ioc (0.05:ℝ) 1.11, ∫ z, f.val (x-z)^2 * exp (w*x) ∂u.law := by
    rw [weighted,intervalIntegral.integral_of_le a]
    apply integral_mono ((flux_int _ _ _ _).1) E.integral_prod_left
    intro x
    dsimp only [Function.uncurry]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (jensen d.mass _ x) (exp_pos _).le
  rw [integral_integral_swap E] at m
  apply m.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (law_exp d v h) n)
  rw [← integral_mul_const]
  exact integral_mono_ae E.integral_prod_right
    ((Gap.law_int d (by fun_prop : Continuous (fun z ↦ exp (w*z)))).mul_const _)
    (d.support.mono fun z hz ↦ shift_flux f w hz)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.weighted_add
#check @Wide.law_zero
#check @Wide.law_exp
#check @Wide.law_flux
#print axioms Wide.weighted_add
#print axioms Wide.law_zero
#print axioms Wide.law_exp
#print axioms Wide.law_flux
