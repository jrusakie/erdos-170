module

public import Ruler170.SmoothStep

/-! Integral exacta del cuadrado de la segunda diferencia de una rampa. -/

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

theorem tent_narrow {z : ℝ} (h : |z| ≤ 0.055) : Narrow (tent 0 z) := by
  refine ⟨⟨⟨(Wide.Kink.continuous _ _).measurable,|z|,fun x ↦ ?_⟩,
    Wide.Kink.integrable _ _⟩,?_,ae_of_all _ fun x ↦ ?_⟩
  · rw [abs_of_nonneg (Wide.Kink.nonneg ..)]
    exact height ..
  · intro x hx
    rw [tent,sub_zero,max_eq_right (sub_nonpos.mpr (h.trans hx.le))]
  simp only [tent,sub_zero,abs_neg]

theorem tent_weight (z : ℝ) : Spectral.weight (tent 0 z) = 2/3*|z|^3 := by
  have p := abs_nonneg z
  have S (x : ℝ) (hx : x ∉ Ioc (-|z|) |z|) : tent 0 z x ^ 2 = 0 := by
    rw [Wide.Kink.outside _ _ _ (by simpa only [zero_sub,zero_add] using hx)]
    norm_num
  have C : Continuous (fun x ↦ tent 0 z x ^ 2) := (Wide.Kink.continuous _ _).pow _
  have l : EqOn (fun x ↦ tent 0 z x ^ 2) (fun x ↦ (x+|z|)^2) (uIcc (-|z|) 0) := by
    rw [uIcc_of_le (neg_nonpos.mpr p)]
    intro x hx
    dsimp only [tent]
    rw [sub_zero,abs_of_nonpos hx.2,max_eq_left (by linarith only [hx.1])]
    ring
  have r : EqOn (fun x ↦ tent 0 z x ^ 2) (fun x ↦ (|z|-x)^2) (uIcc 0 |z|) := by
    rw [uIcc_of_le p]
    intro x hx
    dsimp only [tent]
    rw [sub_zero,abs_of_nonneg hx.1,max_eq_left (sub_nonneg.mpr hx.2)]
  rw [Spectral.weight,← setIntegral_eq_integral_of_forall_compl_eq_zero S,
    ← intervalIntegral.integral_of_le (neg_le_self p),
    ← intervalIntegral.integral_add_adjacent_intervals
      (C.intervalIntegrable _ 0) (C.intervalIntegrable 0 _),
    intervalIntegral.integral_congr l,intervalIntegral.integral_congr r,
    intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x^2) |z|,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x^2) |z|]
  norm_num [integral_pow]
  ring

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.tent_narrow
#check @Smooth.tent_weight
#print axioms Smooth.tent_narrow
#print axioms Smooth.tent_weight
