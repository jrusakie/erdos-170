module

public import Ruler170.GapEndSlope

/-! Una rampa de área cuadrática para las traslaciones que cruzan el borde de la meseta. -/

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

def wedge (a z : ℝ) : ℝ → ℝ :=
  (Ioc a (a+max z 0)).indicator (fun x ↦ a+max z 0-x)

theorem wedge_nonneg (a z x : ℝ) : 0 ≤ wedge a z x :=
  indicator_nonneg (fun _ (hx : _ ∈ Ioc a (a+max z 0)) ↦ sub_nonneg.mpr hx.2) _

theorem wedge_above {a x : ℝ} (h : a < x) (z : ℝ) : a+z-x ≤ wedge a z x := by
  by_cases e : x ≤ a+max z 0
  · rw [wedge,indicator_of_mem (show x ∈ Ioc a (a+max z 0) from ⟨h,e⟩)]
    linarith only [le_max_left z (0:ℝ)]
  exact (sub_nonpos.mpr ((add_le_add_right (le_max_left z 0) a).trans
    (le_of_not_ge e))).trans (wedge_nonneg _ _ _)

theorem wedge_int (a z : ℝ) : Integrable (wedge a z) := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    ((continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem wedge_area (a z : ℝ) : (∫ x, wedge a z x) = negSquare (-z)/2 := by
  have e : a ≤ a+max z 0 := le_add_of_nonneg_right (le_max_right _ _)
  rw [wedge,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le e,
    intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,integral_id]
  rw [negSquare,show min (-z) 0 = -max z 0 by
    rcases le_total z 0 with l|l
    · rw [max_eq_right l,min_eq_right (neg_nonneg.mpr l),neg_zero]
    · rw [max_eq_left l,min_eq_left (neg_nonpos.mpr l)]]
  ring

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem weight_flat {x : ℝ} (h : x ≤ 1-u.b) : Borel.weight u.b x ≤ 0.835 := by
  have b := (begin_bound d).1
  have e := (exp_le_exp.mpr (show 4*(x-1) ≤ -4*0.16019 by
    linarith only [h,b])).trans Wide.br16019.down.2
  have E : Borel.weight u.b x = Borel.weight u.b 1 * exp (4*(x-1)) := by
    rw [Borel.weight,Borel.weight,mul_assoc (0.055:ℝ),← exp_add]
    congr 2
    ring
  rw [E]
  exact (mul_le_mul (weight_one d le_rfl) e (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem wedge_upper {x z t : ℝ} (ht : t ≤ u.b) (hx : x ∈ Ioc (1-t) 1) :
    ((1/u.A) • u.panel - acting u.b u.shape).val (x-z) ≤
      0.017952 * exp (-4*z) + 3.6 * wedge (1-t) z x := by
  change (1/u.A)*mask u.b (x-z)-mask u.b (x-z)*u.shape.val (x-z) ≤ _
  have f : 0 ≤ wedge (1-t) z x := wedge_nonneg _ _ _
  by_cases h : x-z ∈ Icc u.b 1
  · rw [mask,indicator_of_mem h,mul_comm (1/u.A),← mul_sub]
    have m : Borel.weight u.b (x-z) * (1/u.A-u.shape.val 1) ≤ 0.017952 * exp (-4*z) := by
      refine le_trans (mul_le_mul_of_nonneg_left (missing_one d) (weight_pos _ _).le) ?_
      have e : Borel.weight u.b (x-z) = Borel.weight u.b x * exp (-4*z) := by
        rw [Borel.weight,Borel.weight,mul_assoc (0.055:ℝ),← exp_add]
        congr 2
        ring
      rw [e]
      linarith only [mul_le_mul_of_nonneg_right (weight_one d hx.2) (exp_pos (-4*z)).le,
        exp_pos (-4*z)]
    rcases le_or_gt (x-z) (1-u.b) with j|j
    · have R := end_slope d ⟨h.1,j⟩
      have l : u.shape.val 1 - u.shape.val (x-z) ≤ 4.31 * wedge (1-t) z x := by
        linarith only [R,wedge_above hx.1 z,ht]
      have T := (mul_le_mul_of_nonneg_left l (weight_pos u.b (x-z)).le).trans
        (mul_le_mul_of_nonneg_right (weight_flat d j) (by positivity))
      linarith only [T,m,f]
    · have a := flat d ⟨j,h.2⟩
      rw [← flat d (x := 1) ⟨by linarith only [(begin_bound d).1],le_rfl⟩] at a
      rw [a]
      exact m.trans (le_add_of_nonneg_right (by positivity))
  rw [mask,indicator_of_notMem h,mul_zero,zero_mul,sub_zero]
  positivity

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.wedge_area
#check @Gap.wedge_upper
#print axioms Gap.wedge_area
#print axioms Gap.wedge_upper
