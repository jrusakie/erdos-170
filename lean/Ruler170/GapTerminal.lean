module

public import Ruler170.GapFlat

/-! Precio del extremo derecho para traslaciones de a lo sumo 0,05. -/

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

theorem right_integral (g : Test) (t : ℝ) :
    dot g.val (backTest t).val = ∫ x in Ioc (1-t) 1, g.val x := by
  rw [dot,← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  change g.val x * (Ioc (1-t) 1).indicator (fun _ ↦ (1:ℝ)) x = _
  by_cases a : x ∈ Ioc (1-t) 1 <;> simp [a]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem upper_at {x z : ℝ} (hx : x ∈ Ioc (0.95:ℝ) 1) (hz : z ∈ Icc (-0.11:ℝ) 0.11) :
    ((1/u.A) • u.panel - acting u.b u.shape).val (x-z) ≤ 0.017952 * exp (-4*z) := by
  change (1/u.A) * mask u.b (x-z) - mask u.b (x-z)*u.shape.val (x-z) ≤ _
  by_cases h : x-z ∈ Icc u.b 1
  · have e := flat d (x := x-z) ⟨by linarith only [hx.1,hz.2,(begin_bound d).1],h.2⟩
    rw [← flat d (x := 1) ⟨by linarith only [(begin_bound d).1],le_rfl⟩] at e
    rw [e,mask,indicator_of_mem h,mul_comm (1/u.A),← mul_sub]
    refine le_trans (mul_le_mul_of_nonneg_left (missing_one d) (weight_pos _ _).le) ?_
    have f : Borel.weight u.b (x-z) = Borel.weight u.b x * exp (-4*z) := by
      rw [Borel.weight,Borel.weight,mul_assoc (0.055:ℝ),← exp_add]
      congr 2
      ring
    rw [f]
    linarith only [mul_le_mul_of_nonneg_right (weight_one d hx.2) (exp_pos (-4*z)).le,
      exp_pos (-4*z)]
  rw [mask,indicator_of_notMem h,mul_zero,zero_mul,sub_zero]
  positivity

theorem upper_mean {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k)
    {x : ℝ} (hx : x ∈ Ioc (0.95:ℝ) 1) : (u.upper k).val x ≤ 0.018 := by
  rw [Front.upper,mean_apply]
  have i := h_integrable (g := fun z ↦ exp (-4*z)) k (by fun_prop)
  have e := integral_mono_ae (mean_int k.H ((1/u.A) • u.panel - acting u.b u.shape) x)
    (i.const_mul 0.017952) (k.support.mono fun _ hz ↦ upper_at d hx hz)
  refine e.trans ?_
  change (∫ z, 0.017952*exp (-4*z) ∂k.H) ≤ _
  rw [integral_const_mul,mass_reverse p]
  linarith only [mass_bound p ev L]

theorem terminal {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.05) :
    u.shape.val 1 * dot (u.upper k).val (backTest t).val ≤ 0.029*t := by
  rw [right_integral]
  have e : (∫ x in Ioc (1-t) 1, (u.upper k).val x) ≤ ∫ _ in Ioc (1-t) 1, (0.018:ℝ) := by
    refine integral_mono_ae ((Borel.good _).integrable _) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact upper_mean d p ev L ⟨by linarith only [hx.1,ht.2],hx.2⟩
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith only [ht.1]),smul_eq_mul,
    sub_sub_cancel] at e
  have a := one_shape d
  exact (mul_le_mul_of_nonneg_left e a.1).trans (by
    linarith only [mul_le_mul_of_nonneg_right a.2 ht.1,ht.1])

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.right_integral
#check @Gap.upper_mean
#check @Gap.terminal
#print axioms Gap.right_integral
#print axioms Gap.upper_mean
#print axioms Gap.terminal
