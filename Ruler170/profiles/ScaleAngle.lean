module

public import Profiles.Angle
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A short interval for every relevant minimizer of sinc -/
@[expose] public section
open Real Set Filter
open scoped Topology
namespace Ruler170.Example

noncomputable def critical (x : ℝ) := x*cos x - sin x

theorem derivative_zero {θ : ℝ} (hθ : BestAngle θ) : critical θ = 0 := by
  have hp := Real.pi_pos.trans_le hθ.1.1
  have hm : IsLocalMin (fun x ↦ sin x - sinc θ * x) θ := by
    refine eventually_of_mem (Ioi_mem_nhds hp) (fun x hx ↦ ?_)
    change sin θ - sinc θ * θ ≤ sin x - sinc θ * x
    have hxp : 0 < x := hx
    have hh := hθ.2 x
    rw [sinc_of_ne_zero hxp.ne',le_div_iff₀ hxp] at hh
    have he : sinc θ * θ = sin θ := by rw [sinc_of_ne_zero hp.ne',div_mul_cancel₀ _ hp.ne']
    linarith
  have he := hm.hasDerivAt_eq_zero ((hasDerivAt_sin θ).sub
    ((hasDerivAt_id' θ).const_mul (sinc θ)))
  rw [sinc_of_ne_zero hp.ne',mul_one,sub_eq_zero,eq_div_iff hp.ne'] at he
  unfold critical
  rw [mul_comm,he,sub_self]

theorem critical_increases : MonotoneOn critical (Icc π (3*π/2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (by unfold critical; fun_prop)
    (by unfold critical; fun_prop)
  intro x hx
  obtain ⟨hl,hu⟩ := interior_subset hx
  have hs : sin x ≤ 0 := by
    have hh := sin_nonneg_of_mem_Icc (show x-π ∈ Icc 0 π by
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩)
    rwa [sin_sub_pi,neg_nonneg] at hh
  have h : HasDerivAt critical (1*cos x+x*(-sin x)-cos x) x :=
    ((hasDerivAt_id' x).mul (hasDerivAt_cos x)).sub (hasDerivAt_sin x)
  rw [h.deriv]
  linarith only [mul_nonneg (Real.pi_pos.le.trans hl) (neg_nonneg.mpr hs)]

theorem critical_form (x : ℝ) :
    critical x = cos (3*π/2-x)-x*sin (3*π/2-x) := by
  have hs : sin x = -cos (3*π/2-x) := by
    rw [←sin_pi_div_two_sub,show π/2-(3*π/2-x)=x-π by ring,sin_sub_pi,neg_neg]
  have hc : cos x = -sin (3*π/2-x) := by
    rw [show 3*π/2-x = (π/2-x)+π by ring,sin_add_pi,sin_pi_div_two_sub,neg_neg]
  unfold critical
  rw [hs,hc]
  ring

theorem left_sign : critical (4492/1000) < 0 := by
  let d := 3*π/2-4492/1000
  have lo : 22038/100000 < d := by unfold d; linarith [pi_gt_d6]
  have hi : d < 2204/10000 := by unfold d; linarith [pi_lt_d6]
  have hp : 0 ≤ d := by linarith
  have h3 : d^3 ≤ (2204/10000:ℝ)^3 := by gcongr
  have hs : 218/1000 < sin d := by linarith only [lo,h3,sin_ge_sub_cube hp]
  have hc : cos d < 977/1000 := by
    nlinarith only [sin_sq_add_cos_sq d,hs]
  rw [critical_form]
  change cos d - 4492/1000 * sin d < 0
  linarith

theorem right_sign : 0 < critical (4496/1000) := by
  let d := 3*π/2-4496/1000
  have lo : 0 ≤ d := by unfold d; linarith [pi_gt_d2]
  have hi : d < 2164/10000 := by unfold d; linarith [pi_lt_d4]
  have h2 : d^2 ≤ (2164/10000:ℝ)^2 := by gcongr
  rw [critical_form]
  change 0 < cos d - 4496/1000 * sin d
  linarith only [one_sub_sq_div_two_le_cos (x:=d),sin_le lo,hi,h2]

theorem angle_window {θ : ℝ} (hθ : BestAngle θ) :
    4492/1000 < θ ∧ θ < 4496/1000 := by
  have hl : (4492:ℝ)/1000 ∈ Icc π (3*π/2) := by
    constructor <;> linarith [pi_gt_d2,pi_lt_d2]
  have hr : (4496:ℝ)/1000 ∈ Icc π (3*π/2) := by
    constructor <;> linarith [pi_gt_d2,pi_lt_d2]
  constructor
  · by_contra! h
    linarith only [critical_increases hθ.1 hl h,derivative_zero hθ,left_sign]
  · by_contra! h
    linarith only [critical_increases hr hθ.1 h,derivative_zero hθ,right_sign]
end Ruler170.Example
#print axioms Ruler170.Example.angle_window
