module

public import Ruler170.ShiftResult

/-! Diferencia de un escalón con la ley par, incluidos los átomos en los extremos. -/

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

def step : Test := Branches.window (Ici 0) measurableSet_Ici

def impulse (u : Front) : Test := mean u.law step - step

def strip (z x : ℝ) := (Ico (-|z|) |z|).indicator (fun _ ↦ (1:ℝ)) x

theorem strip_nn (z x : ℝ) : 0 ≤ strip z x :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem strip_area (z : ℝ) : (∫ x, strip z x) = 2*|z| := by
  unfold strip
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Ico_of_le (by linarith only [abs_nonneg z])]
  ring

theorem strip_sign (x z : ℝ) :
    step.val (x-z) + step.val (x- -z) - 2*step.val x =
      (if x < 0 then 1 else -1) * strip z x := by
  simp only [step,Branches.window,strip,indicator,mem_Ici,mem_Ico]
  rcases le_or_gt 0 z with h|h
  · rw [abs_of_nonneg h]
    split_ifs <;> first | norm_num1; done | linarith | (exfalso; apply ‹¬(_ ∧ _)›; constructor <;> linarith)
  rw [abs_of_neg h]
  split_ifs <;> first | norm_num1; done | linarith | (exfalso; apply ‹¬(_ ∧ _)›; constructor <;> linarith)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem read_impulse (x : ℝ) : 2*(impulse u).val x =
    (if x < 0 then 1 else -1) * ∫ z, strip z x ∂u.law := by
  have B := twice d (Borel.good step).meas x (mean_int _ step x)
  simp_rw [strip_sign] at B
  rw [integral_const_mul] at B
  rw [impulse,sub_val,mean_apply]
  exact B

theorem abs_impulse (x : ℝ) : 2*|(impulse u).val x| = ∫ z, strip z x ∂u.law := by
  have e := congrArg (fun t : ℝ ↦ |t|) (read_impulse d x)
  have p : 0 ≤ ∫ z, strip z x ∂u.law := integral_nonneg (fun z ↦ strip_nn z x)
  rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
  split_ifs at e <;> simpa using e

theorem face (x : ℝ) : x * (impulse u).val x ≤ 0 := by
  have p : 0 ≤ ∫ z, strip z x ∂u.law := integral_nonneg (fun z ↦ strip_nn z x)
  have e := read_impulse d x
  split_ifs at e with h
  · exact mul_nonpos_of_nonpos_of_nonneg h.le (by linarith only [e,p])
  exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp h) (by linarith only [e,p])

theorem off {x : ℝ} (h : 0.05 ≤ |x|) : (impulse u).val x = 0 := by
  have t : (∫ z, strip z x ∂u.law) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [d.support] with z hz
    refine indicator_of_notMem (fun a ↦ ?_) _
    have n : |z| < 0.05 := abs_lt.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    exact h.not_gt (abs_lt.mpr ⟨by linarith only [n,a.1],by linarith only [n,a.2]⟩)
  have w := abs_impulse d x
  exact abs_eq_zero.mp (by linarith only [w,t])

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.strip_area
#check @Law.strip_sign
#check @Law.read_impulse
#check @Law.abs_impulse
#check @Law.face
#check @Law.off
#print axioms Law.strip_area
#print axioms Law.strip_sign
#print axioms Law.read_impulse
#print axioms Law.abs_impulse
#print axioms Law.face
#print axioms Law.off
