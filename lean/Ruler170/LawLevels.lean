module

public import Ruler170.LawInputs

/-! El nivel en el nudo móvil se resta antes de comparar con la tabla. -/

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

open Stationary Stationary.Solution

theorem jump_value (c x : ℝ) :
    (shift c step).val x = if c ≤ x then 1 else 0 := by
  change step.val (x-c) = _
  simp [step,Branches.window,indicator,sub_nonneg]

theorem scaled_error {a x y : ℝ} (ha : |a| ≤ 1) (e : |x-y| ≤ 1e-12) :
    |a*x-a*y| ≤ 1e-12 := by
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul ha e (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem slope0_close : |slope.val b₀ - slope0| ≤ 1e-12 := by
  rw [Jets.level_value slope_ok Jets.pLevel_eq]
  norm_num [Jets.S,Jets.pLevel,slope0]

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

include S P

theorem adjusted_knot {β : ℝ} (v : |β| ≤ 1) :
    |(basisOf S P β).adjusted.val b - Gap.beginX β| ≤ 2e-12 := by
  have E := Gap.begin_error S P v
  rw [Gap.Y_eq S P (axis_one S.1.start)] at E
  change |S.extension.val b - β*(S.answerY P).val b - Gap.beginX β| ≤ _
  rwa [S.extension_on S.1.start_pos.le (axis_one S.1.start)]

theorem shape_knot {β : ℝ} (v : |β| ≤ 1) :
    |(basisOf S P β).shape.val b - β*slope0| ≤ 2e-12 := by
  have c := S.p_close P b ⟨le_rfl,axis_one S.1.start⟩
  rw [max_eq_left (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le] at c
  change |h b + β*g b - β*slope0| ≤ _
  rw [S.1.boundary,zero_add,abs_le]
  constructor <;> linarith only [abs_le.mp (scaled_error v (c.trans (by norm_num))),
    abs_le.mp (scaled_error v slope0_close)]

theorem left_front {β x : ℝ} (v : |β| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |(flatLeft (basisOf S P β)).val x - leftRef β x| ≤ 1e-11 := by
  have b0 := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  have H := adjusted_knot S P v
  rw [flatLeft,sub_val,scale_val,jump_value,leftRef,← Jets.vEnd_eq,← Jets.yEnd_eq]
  change |(basisOf S P β).adjusted.val x - (basisOf S P β).adjusted.val b *
    (if b ≤ x then 1 else 0) - _| ≤ _
  by_cases r : b ≤ x
  · rw [ite_eq_left r,mul_one]
    have X : (basisOf S P β).adjusted.val x = w x - β*(S.answerY P).val x := by
      change S.extension.val x - β*(S.answerY P).val x = _
      rw [S.extension_on hx.1 hx.2]
    have W := S.w_close x ⟨r,hx.2⟩
    have Y : |(S.answerY P).val x - yData.val (max b₀ x)| ≤ 1e-13 :=
      chosen_close S P x ⟨r,hx.2⟩
    rw [X,abs_le]
    rcases le_or_gt b₀ x with t|t
    · rw [max_eq_right t] at W Y
      rw [ite_eq_left t]
      have J := Jets.aligned Jets.y_good hx.2
      constructor <;> linarith only [abs_le.mp H,abs_le.mp W,abs_le.mp (Jets.aligned Jets.v_good hx.2),
        abs_le.mp (scaled_error v (J.trans (by norm_num))),abs_le.mp (scaled_error v (Y.trans (by norm_num)))]
    rw [max_eq_left t.le] at W Y
    rw [ite_eq_right t.not_ge,Jets.evalT,Jets.evalT,Jets.direct_before dual_ok t,
      Jets.direct_before y_ok t,zero_div,mul_zero,sub_zero,sub_zero,sub_zero]
    have Z := scaled_error v (Y.trans (by norm_num))
    rw [Gap.wLevel] at W
    rw [Gap.yLevel] at Z
    unfold Gap.beginX at H
    constructor <;> linarith only [abs_le.mp H,abs_le.mp W,abs_le.mp Z,abs_le.mp v]
  have t := (not_le.mp r).trans_le b0
  rw [(Gap.solution_ends S P β).left x (by rw [abs_of_nonneg hx.1]; exact not_le.mp r),
    ite_eq_right r,ite_eq_right t.not_ge,Jets.evalT,Jets.evalT,Jets.direct_before dual_ok t,
    Jets.direct_before y_ok t]
  norm_num

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.slope0_close
#check @Law.adjusted_knot
#check @Law.shape_knot
#check @Law.left_front
#print axioms Law.slope0_close
#print axioms Law.adjusted_knot
#print axioms Law.shape_knot
#print axioms Law.left_front
