module

public import Ruler170.SpillRamp

/-! Recorte de la primera banda lejana en una ventana fija. -/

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

open Enclose Exact.Short Stationary Stationary.Solution

theorem blade_box : dual.check knot (30*10^43) ⟨0,509000⟩ 3 = true := by decide +kernel

def blade (u : Front) (t : ℝ) : Test :=
  ⟨(Ico (0.05:ℝ) 0.27).indicator (u.third t).val,
    (Borel.good _).meas.indicator measurableSet_Ico,by
      obtain ⟨M,C⟩ := (Borel.good (u.third t)).bdd
      refine ⟨M,fun x ↦ ?_⟩
      by_cases h : x ∈ Ico (0.05:ℝ) 0.27
      · rw [indicator_of_mem h]; exact C x
      rw [indicator_of_notMem h,abs_zero]
      exact (abs_nonneg _).trans (C x)⟩

theorem blade_on {u : Front} (t : ℝ) {x : ℝ} (h : x ∈ Ico (0.05:ℝ) 0.27) :
    (blade u t).val x = (u.third t).val x := indicator_of_mem h _

theorem blade_off {u : Front} (t : ℝ) {x : ℝ} (h : x ∉ Ico (0.05:ℝ) 0.27) :
    (blade u t).val x = 0 := indicator_of_notMem h _

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem W_thirty {x : ℝ} (h : x ∈ Icc (0:ℝ) 0.30) :
    0 ≤ u.W.val x ∧ u.W.val x ≤ 0.51 := by
  obtain ⟨w,S⟩ := d.stationary
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change 0 ≤ S.extension.val x ∧ S.extension.val x ≤ 0.51
  rw [S.extension_on h.1 (h.2.trans (by norm_num))]
  refine ⟨(S.w_box x).1,?_⟩
  rcases le_or_gt u.b x with l|l
  · have E : x ∈ Icc u.b 1 := ⟨l,h.2.trans (by norm_num)⟩
    have H := (S.freeze_info E).1
    have J : max b₀ x ∈ Icc (edge knot) (edge (30*10^43)) := by
      rw [knot_eq,show edge (30*10^43) = 0.30 by norm_num [edge,B]]
      exact ⟨H.1,max_le (by norm_num [b₀]) h.2⟩
    have C := (from_box (Data.cert dual_ok blade_box _ H J)).2
    norm_num at C
    linarith only [C,(abs_le.mp (S.w_close x E)).2]
  rw [S.2.1.off _ (fun j ↦ l.not_ge j.1)]
  norm_num

theorem blade_range {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 0.35) (x : ℝ) :
    0 ≤ (blade u t).val x ∧ (blade u t).val x ≤ 0.70 := by
  by_cases e : x ∈ Ico (0.05:ℝ) 0.27
  · have R : t-x ∈ Icc (0:ℝ) 0.30 := ⟨by linarith only [e.2,ht.1],
      by linarith only [e.1,ht.2,(begin_bound d).1]⟩
    have w := W_thirty d R
    have Y := y_bounds d
    have z := Y.left (x-t) (by linarith only [R.1,(begin_bound d).1])
    have m := mul_le_mul (beta_cap d) (Y.unit (t := t-x) (R.2.trans (by norm_num)))
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at m
    obtain ⟨w₀,S⟩ := d.stationary
    have B : |1/u.m - 1/centre| ≤ 3.07e-43 := S.mass_reciprocal
    unfold centre at B
    rw [blade_on t e,Front.third,add_val,sub_val,scale_val,add_val,mirrorAt_apply,mirrorAt_apply]
    change 0 ≤ 1/u.m-u.W.val (t-x)+u.β*(u.Y.val (x-t)+u.Y.val (t-x)) ∧
      1/u.m-u.W.val (t-x)+u.β*(u.Y.val (x-t)+u.Y.val (t-x)) ≤ 0.70
    rw [z,zero_add]
    constructor <;> linarith only [abs_le.mp B,w.1,w.2,abs_le.mp m]
  rw [blade_off t e]
  norm_num

theorem blade_allowed {k : Tilt} {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 0.35) :
    Allowed u.b k (blade u t) := allowed fun x ↦ (blade_range d ht x).1

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.W_thirty
#check @Wide.blade_range
#check @Wide.blade_allowed
#print axioms Wide.W_thirty
#print axioms Wide.blade_range
#print axioms Wide.blade_allowed
