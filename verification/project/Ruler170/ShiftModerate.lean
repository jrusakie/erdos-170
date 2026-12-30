module

public import Ruler170.ShiftScan

/-! Promedio de la interpolante con error fijo y ley de varianza moderada. -/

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

open Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

theorem shift_error {q : Spline.Data} {j : ℤ} {f : ℝ → ℝ} (e : Spline.Accurate f q j)
    {c x z m : ℝ} (hj : |Spline.coef j| ≤ c)
    (hx : x ∈ Icc (0.05:ℝ) 1.11) (hz : |z| ≤ 0.05)
    (h : |second (Spline.value q) x z| ≤ m*z^2) :
    |second f x z| ≤ m*z^2 + c*tent (edge Spline.pivot) z x + 4e-11 := by
  have E := abs_le.mp (e x ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
  obtain ⟨l,r⟩ := abs_le.mp hz
  have A := abs_le.mp (e (x+z) ⟨by linarith only [hx.1,l],by linarith only [hx.2,r]⟩)
  have D := abs_le.mp (e (x-z) ⟨by linarith only [hx.1,r],by linarith only [hx.2,l]⟩)
  have J := abs_le.mp (show |Spline.coef j * tent (edge Spline.pivot) z x| ≤
      c * tent (edge Spline.pivot) z x by
    rw [abs_mul,abs_of_nonneg (Wide.Kink.nonneg ..)]
    exact mul_le_mul_of_nonneg_right hj (Wide.Kink.nonneg ..))
  have p := Wide.Kink.second (edge Spline.pivot) z x
  rw [sub_neg_eq_add] at p
  have k := congrArg (fun t ↦ Spline.coef j * t) p
  unfold Spline.model at E A D
  unfold second at h ⊢
  rw [abs_le]
  constructor <;> linarith only [E,A,D,J,k,abs_le.mp h]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem avg_fixed (f : Test) {a x k c : ℝ} (hv : (1e-7:ℝ) ≤ u.V)
    (h : ∀ z, |z| ≤ 0.05 →
      |second f.val x z| ≤ (k-0.001)*z^2 + c*tent a z x + 4e-11) :
    |(mean u.law f-f).val x| ≤ k*u.V + c*bump u a x := by
  have E := twice d (Borel.good f).meas x (mean_int _ f x)
  have i : Integrable (fun z : ℝ ↦ z^2) u.law := Gap.law_int d (by fun_prop)
  have j : Integrable (fun z ↦ tent a z x) u.law := Gap.law_int d (by unfold tent; fun_prop)
  have b : Integrable (fun z ↦ (k-0.001)*z^2 + c*tent a z x) u.law :=
    (i.const_mul (k-0.001)).add (j.const_mul c)
  have t : |2 * diffMean u f.val x| ≤ ∫ z, (k-0.001)*z^2 + c*tent a z x + 4e-11 ∂u.law := by
    rw [E,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (b.add (integrable_const _)) ?_
    filter_upwards [d.support] with z hz
    rw [Real.norm_eq_abs,sub_neg_eq_add,add_comm (f.val (x-z))]
    exact h z (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),integral_add b (integrable_const _),
    integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,
    d.moment,integral_const,smul_eq_mul,d.mass,diffMean] at t
  rw [sub_val,mean_apply,bump]
  linarith only [t,hv]

theorem local_estimate {f : Test} {q : Spline.Data} {j : ℤ}
    (e : Spline.Accurate f.val q j) {c : ℝ} (hj : |Spline.coef j| ≤ c)
    (hv : (1e-7:ℝ) ≤ u.V)
    {g : List Spline.Zone} (b : Spline.Bounded q g)
    {w : Spline.Zone} (hw : w ∈ g) {x M : ℝ}
    (hx : x ∈ Icc (0.05:ℝ) 1.11)
    (part : x ∈ Icc (Spline.start w.lo) (Spline.start w.hi))
    (hl : Spline.line w.lower x ≤ M-0.001) (hr : Spline.line w.upper x ≤ M-0.001) :
    |(mean u.law f-f).val x| ≤ M*u.V + c*bump u (edge Spline.pivot) x := by
  refine avg_fixed d f hv (fun z hz ↦ shift_error e hj hx hz ?_)
  exact Spline.affine_bound q part hz (fun t ht _ ↦ b _ hw t ht) hl hr

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.shift_error
#check @Shift.avg_fixed
#check @Shift.local_estimate
#print axioms Shift.shift_error
#print axioms Shift.avg_fixed
#print axioms Shift.local_estimate
