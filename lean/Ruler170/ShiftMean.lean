module

public import Ruler170.ShiftRead

/-! Promedio de las diferencias simétricas sin suponer regularidad de la ley. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide.Kink

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem avg (f : Test) {a x k c : ℝ}
    (h : ∀ z, |z| ≤ 0.05 → |second f.val x z| ≤ k*z^2 + c*tent a z x) :
    |(mean u.law f-f).val x| ≤ k*u.V + c*bump u a x := by
  have E := twice d (Borel.good f).meas x (mean_int _ f x)
  have i : Integrable (fun z : ℝ ↦ z^2) u.law := Gap.law_int d (by fun_prop)
  have j : Integrable (fun z ↦ tent a z x) u.law := Gap.law_int d (by unfold tent; fun_prop)
  have t : |2 * diffMean u f.val x| ≤ ∫ z, k*z^2 + c*tent a z x ∂u.law := by
    rw [E,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((i.const_mul k).add (j.const_mul c)) ?_
    filter_upwards [d.support] with z hz
    rw [Real.norm_eq_abs,sub_neg_eq_add,add_comm (f.val (x-z))]
    exact h z (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),integral_add (i.const_mul _) (j.const_mul _),
    integral_const_mul,integral_const_mul,d.moment,diffMean] at t
  rw [sub_val,mean_apply,bump]
  linarith only [t]

theorem low {x : ℝ} (hx : x ∈ Icc (0.05:ℝ) 1.11) :
    |u.loL.val x| ≤ 30*u.V + 0.26*bump u (1-u.b) x := by
  exact avg d (right u.H u.W) (fun _ hz ↦ left_second d hx hz)

theorem high {x : ℝ} (hx : x ∈ Icc (0.05:ℝ) 1.11) :
    |u.hiL.val x| ≤ 27*u.V := by
  have H := avg d u.phi (a := 0) (x := x) (k := 27) (c := 0)
    (fun z hz ↦ by rw [zero_mul,add_zero]; exact right_second d hx hz)
  rw [zero_mul,add_zero,sub_val,abs_sub_comm] at H
  exact H

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.avg
#check @Shift.low
#check @Shift.high
#print axioms Shift.avg
#print axioms Shift.low
#print axioms Shift.high
