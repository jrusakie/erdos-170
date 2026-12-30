module

public import Ruler170.CenterDrift

/-! Paso de la aproximación uniforme a la norma cuadrática sin suponer regularidad de la ley. -/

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

namespace Kink

theorem shift_square {x e h : ℝ} (p : |x-e| ≤ 0.0052) (l : |e| ≤ h) :
    x^2 ≤ 0.0052^2 + (0.0104+h)*|e| := by
  have E := abs_sub_le x e 0
  rw [sub_zero,sub_zero] at E
  have r : |x| ≤ 0.0052+|e| := E.trans (add_le_add_left p _)
  rw [← sq_abs x]
  apply (pow_le_pow_left₀ (abs_nonneg _) r 2).trans
  linarith only [mul_le_mul_of_nonneg_right l (abs_nonneg e)]

def limit (T : ℝ) :=
  1.06*0.0052^2 + (0.0104+T*0.00285)*(T*0.00001622)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem link_diff {f : Test} {q : Polygon.Nodes}
    (h : Link u f q) {x : ℝ} (hx : x ≤ 1.11) :
    |(mean u.law f-f).val x - drift u q x| ≤ 0.0052 := by
  have e : Integrable (fun z ↦ Polygon.line q (x-z)) u.law :=
    Gap.law_int d ((line_cont q).comp (continuous_const.sub continuous_id'))
  let g := fun z ↦ f.val (x-z) - Polygon.line q (x-z) - (f.val x - Polygon.line q x)
  have i : Integrable g u.law := ((mean_int _ f x).sub e).sub (integrable_const _)
  have k : (∫ z, |g z| ∂u.law) ≤ ∫ _z, (0.0052:ℝ) ∂u.law := by
    refine integral_mono_ae i.abs (integrable_const _) ?_
    filter_upwards [d.support] with z hz
    have a := h (x-z) (by linarith only [hx,hz.1])
    have b := h x (by linarith only [hx])
    dsimp only [g]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp b]
  have s : Integrable (fun z ↦ f.val (x-z)-Polygon.line q (x-z)) u.law := (mean_int _ f x).sub e
  have r : |∫ z, g z ∂u.law| ≤ ∫ _z, (0.0052:ℝ) ∂u.law :=
    abs_integral_le_integral_abs.trans k
  unfold g at r
  rw [integral_sub s (integrable_const _),integral_sub (mean_int _ f x) e,
    integral_const,integral_const,smul_eq_mul,smul_eq_mul,d.mass,one_mul,one_mul] at r
  rw [sub_val,mean_apply,drift,diffMean,sub_sub_sub_comm]
  exact r

theorem limits (v : u.V ≤ 0.00001622) {q : Polygon.Nodes} {T : ℝ}
    (h : size q ≤ T) :
    (∀ x, |drift u q x| ≤ T*0.00285) ∧
    (∫ x in Ioc (0.05:ℝ) 1.11, |drift u q x|) ≤ T*0.00001622 := by
  have r : √(2*u.V) ≤ 0.0057 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [v]⟩
  have a := (size_nonneg q).trans h
  exact ⟨fun x ↦ (drift_height d q x).trans
    (mul_le_mul h (by linarith only [r]) (by positivity) a),
    (drift_mass d _ _ q).trans (mul_le_mul h v (Gap.law_pos d) a)⟩

theorem weighted_bound (v : u.V ≤ 0.00001622) {q : Polygon.Nodes} {f : Test} {T : ℝ}
    (a : size q ≤ T) (h : Link u f q) {w C : ℝ}
    (e : ∀ x ∈ Ioc (0.05:ℝ) 1.11, exp (w*x) ≤ C) :
    weighted (mean u.law f-f) w ≤ limit T * C := by
  have n : 0 ≤ T := (size_nonneg _).trans a
  obtain ⟨r,m⟩ := limits d v a
  have c := (exp_pos _).le.trans (e 1 ⟨by norm_num,by norm_num⟩)
  have i := ((drift_int d 0.05 1.11 q).abs).const_mul (0.0104+T*0.00285)
  have j := (integrable_const (0.0052^2:ℝ)).add i
  rw [weighted,intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1.11)]
  refine le_trans (b := ∫ x in Ioc (0.05:ℝ) 1.11,
    (0.0052^2 + (0.0104+T*0.00285)*|drift u q x|)*C) ?_ ?_
  · refine integral_mono_ae (flux_int _ _ _ _).1 (j.mul_const C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (mul_le_mul_of_nonneg_left (e x hx) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (shift_square (link_diff d h hx.2) (r x)) c)
  rw [integral_mul_const,integral_add (integrable_const _) i,setIntegral_const,
    Real.volume_real_Ioc_of_le (by norm_num),smul_eq_mul,integral_const_mul,
    show (1.11:ℝ)-0.05 = 1.06 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left m (by positivity))) c

end Kink

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Kink.link_diff
#check @Wide.Kink.limits
#check @Wide.Kink.weighted_bound
#print axioms Wide.Kink.link_diff
#print axioms Wide.Kink.limits
#print axioms Wide.Kink.weighted_bound
