module

public import Ruler170.LawTrio

/-! Error regular para toda ley par, aun cuando la varianza tienda a cero. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

def ceiling (m : ℤ) : Spline.Zone :=
  ⟨5,111,⟨m*10^4,0⟩,⟨m*10^4,0⟩⟩

def model (q : Spline.Data) (j : Trio) (x : ℝ) :=
  Spline.value q x + trio j x

structure Fit (f : Test) (q : Spline.Data) (j : Trio) (m : ℤ) : Prop where
  close : ∀ x ∈ Icc (0:ℝ) 1.16, |f.val x - model q j x| ≤ 1e-8
  bend : Spline.Bounded q [ceiling m]

theorem Fit.second {f : Test} {q : Spline.Data} {j : Trio} {m : ℤ}
    (h : Fit f q j m) {x z : ℝ} (hx : x ∈ Wide.pad) (hz : |z| ≤ 0.05) :
    |Shift.second (fun y ↦ f.val y - trio j y) x z| ≤ (m:ℝ)*z^2 + 4e-8 := by
  have P : x ∈ Icc (Spline.start (ceiling m).lo) (Spline.start (ceiling m).hi) := by
    norm_num [Spline.start_eq,ceiling,Wide.pad] at hx ⊢
    exact hx
  have M : |Shift.second (Spline.value q) x z| ≤ (m:ℝ)*z^2 := by
    refine Spline.affine_bound q P hz (fun t ht _ ↦ h.bend _ List.mem_cons_self t ht) ?_ ?_ <;>
      norm_num [ceiling,Spline.line]
  change x ∈ Icc (0.05:ℝ) 1.11 at hx
  obtain ⟨l,r⟩ := abs_le.mp hz
  have E := abs_le.mp (h.close x ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
  have A := abs_le.mp (h.close (x+z) ⟨by linarith only [hx.1,l],by linarith only [hx.2,r]⟩)
  have D := abs_le.mp (h.close (x-z) ⟨by linarith only [hx.1,r],by linarith only [hx.2,l]⟩)
  unfold model at E A D
  unfold Shift.second at M ⊢
  rw [abs_le]
  constructor <;> linarith only [E,A,D,abs_le.mp M]

theorem trio_cont (j : Trio) : Continuous (trio j) := by
  unfold trio Polygon.hinge
  fun_prop

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem trio_eq (j : Trio) (x : ℝ) : diffMean u (trio j) x = (corner d j).val x := by
  have H (a : ℝ) : Integrable (fun z ↦ Polygon.hinge a (x-z)) u.law :=
    Gap.law_int d (by unfold Polygon.hinge; fun_prop)
  have K : Integrable (fun z ↦ Spline.coef j.first * Polygon.hinge (edge knot) (x-z) +
      Spline.coef j.middle * Polygon.hinge (edge (knot+knot)) (x-z)) u.law :=
    ((H _).const_mul _).add ((H _).const_mul _)
  unfold diffMean trio
  rw [integral_add K ((H _).const_mul _),
    integral_add ((H _).const_mul _) ((H _).const_mul _)]
  simp only [integral_const_mul,corner,add_val,scale_val,pulse_shift,← ramp d,diffMean]
  ring

theorem regular {f : Test} {q : Spline.Data} {j : Trio} {m : ℤ}
    (h : Fit f q j m) (x : ℝ) (hx : x ∈ Wide.pad) :
    |(mean u.law f-f-corner d j).val x| ≤ (m:ℝ)*u.V + 2e-8 := by
  have F := mean_int u.law f x
  have J : Integrable (fun z ↦ trio j (x-z)) u.law :=
    Gap.law_int d ((trio_cont j).comp (continuous_const.sub continuous_id'))
  have E := twice d (f := fun y ↦ f.val y - trio j y) ((Borel.good f).meas.sub (trio_cont j).measurable) x (F.sub J)
  have I : Integrable (fun z : ℝ ↦ z^2) u.law := Gap.law_int d (by fun_prop)
  have T : |2 * diffMean u (fun y ↦ f.val y - trio j y) x| ≤
      ∫ z, (m:ℝ)*z^2 + 4e-8 ∂u.law := by
    rw [E,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((I.const_mul _).add (integrable_const _)) ?_
    filter_upwards [d.support] with z hz
    rw [Real.norm_eq_abs,sub_neg_eq_add,add_comm]
    exact h.second hx (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  have R : diffMean u (fun y ↦ f.val y - trio j y) x =
      (mean u.law f-f-corner d j).val x := by
    rw [sub_val,sub_val,mean_apply,← trio_eq,diffMean,diffMean,integral_sub F J]
    ring
  rw [R,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),integral_add (I.const_mul _)
    (integrable_const _),integral_const_mul,d.moment,integral_const,smul_eq_mul,d.mass] at T
  linarith only [T]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.Fit.second
#check @Law.trio_eq
#check @Law.regular
#print axioms Law.Fit.second
#print axioms Law.trio_eq
#print axioms Law.regular
