module

public import Ruler170.LawLevels

/-! Perfil de forma plano en la cola y convenio exacto en el extremo uno. -/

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

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

include S P

theorem right_front {β x : ℝ} (v : |β| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |(flatRight (basisOf S P β)).val x - rightRef β x| ≤ 1e-11 := by
  have H := shape_knot S P v
  have D := S.primal_close x
  rw [← seed_eq] at D
  have F := Jets.aligned Jets.h_good hx.2
  rw [flatRight,add_val,sub_val,scale_val,scale_val,afterOne_eq,ite_eq_right hx.2.not_gt,
    mul_zero,add_zero,jump_value,rightRef,← Jets.hEnd_eq,← Jets.pEnd_eq]
  change |h x + β*g x - (basisOf S P β).shape.val b * (if b ≤ x then 1 else 0) - _| ≤ _
  by_cases r : b ≤ x
  · rw [ite_eq_left r,mul_one]
    have V := S.p_close P x ⟨r,hx.2⟩
    rcases le_or_gt b₀ x with t|t
    · rw [max_eq_right t] at V
      rw [ite_eq_left t,abs_le]
      have J := Jets.aligned Jets.p_good hx.2
      constructor <;> linarith only [abs_le.mp H,abs_le.mp D,abs_le.mp F,
        abs_le.mp (scaled_error v (J.trans (by norm_num))),abs_le.mp (scaled_error v (V.trans (by norm_num)))]
    rw [max_eq_left t.le] at V
    have zero : Jets.evalT (Jets.source slope false true) Jets.S x = 0 := by
      rw [Jets.evalT,Jets.direct_before slope_ok t,zero_div]
    rw [ite_eq_right t.not_ge,zero,mul_zero,add_zero,sub_zero,abs_le]
    constructor <;> linarith only [abs_le.mp H,abs_le.mp D,abs_le.mp F,
      abs_le.mp (scaled_error v slope0_close),abs_le.mp (scaled_error v (V.trans (by norm_num)))]
  have t := (not_le.mp r).trans_le (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  rw [S.1.piece.off _ (fun h ↦ r h.1),P.piece.off _ (fun h ↦ r h.1),ite_eq_right r,
    ite_eq_right t.not_ge,Jets.evalT,Jets.evalT,Jets.direct_before forward_ok t,Jets.direct_before slope_ok t]
  norm_num

theorem right_back {β x : ℝ} (v : |β| ≤ 1) (hx : 1 ≤ x) :
    |(flatRight (basisOf S P β)).val x - (Gap.tip β - β*slope0)| ≤ 1e-11 := by
  have H := shape_knot S P v
  have E := Gap.tip_error S v
  have J := Gap.shape_last S P β (x := 1) ⟨by linarith only [S.1.start_pos],le_rfl⟩
  have b1 := axis_one S.1.start
  rw [flatRight,add_val,sub_val,scale_val,scale_val,afterOne_eq,jump_value]
  change |(basisOf S P β).shape.val x - (basisOf S P β).shape.val b * (if b ≤ x then 1 else 0) +
    (basisOf S P β).shape.val 1 * _ - _| ≤ _
  rw [ite_eq_left (b1.trans hx),mul_one,J,abs_le]
  rcases hx.eq_or_lt with e|e
  · subst x
    rw [ite_eq_right (lt_irrefl _),mul_zero,add_zero,J]
    constructor <;> linarith only [abs_le.mp H,abs_le.mp E]
  have z : (basisOf S P β).shape.val x = 0 := by
    change h x + β*g x = 0
    rw [S.1.piece.off _ (fun t ↦ e.not_ge t.2),P.piece.off _ (fun t ↦ e.not_ge t.2),
      mul_zero,add_zero]
  rw [ite_eq_left e,mul_one,z]
  constructor <;> linarith only [abs_le.mp H,abs_le.mp E]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.right_front
#check @Law.right_back
#print axioms Law.right_front
#print axioms Law.right_back
