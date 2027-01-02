module

public import Ruler170.CenterLink

/-! La segunda diferencia de una rampa y su integral, con el valor en el vértice. -/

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

def tent (a z x : ℝ) := max (|z|-|x-a|) 0

theorem nonneg (a z x : ℝ) : 0 ≤ tent a z x := le_max_right _ _

theorem height (a z x : ℝ) : tent a z x ≤ |z| :=
  max_le (sub_le_self _ (abs_nonneg _)) (abs_nonneg _)

theorem second (a z x : ℝ) :
    Polygon.hinge a (x-z) + Polygon.hinge a (x- -z) - 2*Polygon.hinge a x = tent a z x := by
  unfold Polygon.hinge tent
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

theorem outside (a z x : ℝ) (e : x ∉ Ioc (a-|z|) (a+|z|)) : tent a z x = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  by_contra! h
  exact e ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩

theorem continuous (a z : ℝ) : Continuous (tent a z) := by unfold tent; fun_prop

theorem integrable (a z : ℝ) : Integrable (tent a z) := by
  have E : Function.support (tent a z) ⊆ Ioc (a-|z|) (a+|z|) := by
    intro x h
    exact by_contra fun k ↦ h (outside _ _ _ k)
  exact (integrableOn_iff_integrable_of_support_subset E).mp
    ((continuous _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem area (a z : ℝ) : (∫ x, tent a z x) = z^2 := by
  have h := abs_nonneg z
  have l : EqOn (tent a z) (fun x ↦ x-(a-|z|)) (uIcc (a-|z|) a) := by
    rw [uIcc_of_le (sub_le_self _ h)]
    intro x hx
    dsimp only [tent]
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),max_eq_left (by linarith only [hx.1])]
    ring
  have r : EqOn (tent a z) (fun x ↦ (a+|z|)-x) (uIcc a (a+|z|)) := by
    rw [uIcc_of_le (le_add_of_nonneg_right h)]
    intro x hx
    dsimp only [tent]
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),max_eq_left (by linarith only [hx.2])]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (outside a z),
    ← intervalIntegral.integral_of_le (by linarith only [h] : a-|z| ≤ a+|z|),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous a z).intervalIntegrable _ a) ((continuous a z).intervalIntegrable a _),
    intervalIntegral.integral_congr l,intervalIntegral.integral_congr r,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    integral_id,integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul,← sq_abs z]
  ring

end Kink

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Kink.second
#check @Wide.Kink.integrable
#check @Wide.Kink.area
#print axioms Wide.Kink.second
#print axioms Wide.Kink.integrable
#print axioms Wide.Kink.area
