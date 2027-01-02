module

public import Ruler170.SmoothControl

/-! Integración de los techos en intervalos semiabiertos mediante una primitiva. -/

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

open Wide (flux flux_sub flux_inc weighted)

def outTest : Test := ⟨fun x ↦ if x ≤ 0.10 then 0 else outer x, by
  refine ⟨?_,24,fun x ↦ ?_⟩
  · unfold outer
    repeat' first | exact measurable_const | apply Measurable.ite measurableSet_Iic measurable_const
  unfold outer
  split_ifs <;> norm_num⟩

def inTest : Test := ⟨fun x ↦ if x ≤ 0.10 then 0 else inner x, by
  refine ⟨?_,16,fun x ↦ ?_⟩
  · unfold inner
    repeat' first | exact measurable_const | apply Measurable.ite measurableSet_Iic measurable_const
  unfold inner
  split_ifs <;> norm_num⟩

theorem on_segment {f : Test} {a b k c : ℝ} (p : k ≠ 0) (e : a ≤ b) (h : 0 ≤ c)
    (q : ∀ x ∈ Ioc a b, f.val x = c) : flux f k b - flux f k a ≤
      c^2*exp (k*b)/k - c^2*exp (k*a)/k := by
  have K := flux_inc (f := fixed c) (c := c) p e
    (fun x _ ↦ le_of_eq (abs_of_nonneg h))
  refine le_trans (le_of_eq ?_) K
  rw [flux_sub,flux_sub,intervalIntegral.integral_of_le e,intervalIntegral.integral_of_le e]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [q x hx,fixed_val]

theorem br10 : Wide.Bracket 0.10 1.4918 1.4919 0.6702 0.6704 := by
  apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]

theorem br21 : Wide.Bracket 0.21 2.31636 2.31638 0.43170 0.43172 := by
  apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]

theorem br90 : Wide.Bracket 0.9 36.59 36.60 0.027 0.028 := by
  apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]

theorem exp_end : exp (4*1.11) ≤ 85 := by
  have H := Shift.Grid.expo_ok true (i := 111) (by decide)
  rw [Shift.Grid.rate,ite_eq_left rfl,Spline.start_eq] at H
  norm_num [Shift.Grid.expo,Shift.Grid.ceil6,Shift.Grid.top,Shift.Grid.num,Shift.Grid.den] at H
  norm_num
  linarith only [H]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.on_segment
#check @Smooth.br10
#check @Smooth.br21
#check @Smooth.br90
#check @Smooth.exp_end
#print axioms Smooth.on_segment
#print axioms Smooth.br10
#print axioms Smooth.br21
#print axioms Smooth.br90
#print axioms Smooth.exp_end
