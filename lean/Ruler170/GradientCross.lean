module

public import Ruler170.GradientLine

/-!
# Exact contribution of the lines crossed between two abscissae

The half-open interval counts an endpoint once. Translation and
reflection both preserve Lebesgue measure.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Jump
variable (J : Jump) {f : ℝ → ℝ} {a b : ℝ}

def stepOn (a b : ℝ) := (J.line ⁻¹' (Ioc a b)).indicator J.value

theorem measure : Measurable J.line := by
  unfold line
  cases h : J.reflect <;> simp <;> fun_prop

theorem mult (a b : ℝ) (f : ℝ → ℝ) :
    (fun y ↦ f y * J.stepOn a b y) =
      (J.line ⁻¹' Ioc a b).indicator (fun y ↦ f y * J.value y) := by
  funext y
  by_cases e : y ∈ J.line ⁻¹' Ioc a b <;> simp [stepOn,e]

theorem integrable (u : Signal f) (a b : ℝ) :
    Integrable fun y ↦ f y * J.stepOn a b y := by
  rw [J.mult]
  exact (times u J.good).first.indicator (J.measure measurableSet_Ioc)

theorem exchange (f : ℝ → ℝ) (a b : ℝ) :
    (∫ y, f y * J.stepOn a b y) = ∫ x in Ioc a b, J.out f x := by
  rw [J.mult,← integral_indicator measurableSet_Ioc,← J.integral_inv]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Ioc a b <;> simp [mem_preimage,J.line_inv,h,out]

end Jump
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Jump.exchange
