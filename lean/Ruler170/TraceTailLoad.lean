module

public import Ruler170.TraceResponseFrozen

/-! Acotación de la carga en la cola por centrado de la extensión. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

theorem extension_range {x y : ℝ} (hx : x ∈ Icc 1 1.2) (hy : y ∈ Icc b 1) :
    S.extension.val (x-y) ∈ Icc 0 1.35 := by
  have E := (axis_bounds S.1.start).1
  rcases le_total (x-y) 1 with l|l
  · rw [S.extension_on (sub_nonneg.mpr (hy.2.trans hx.1)) l]
    exact S.w_box _
  exact ⟨le_trans (by norm_num : (0:ℝ) ≤ 0.089)
      (S.extension_tail ⟨l,by linarith only [hx.2,hy.1,E]⟩),
    (S.tail_top ⟨l,by linarith only [hx.2,hy.1,E]⟩).trans (S.w_box 1).2⟩

theorem extension_cap {x : ℝ} (hx : x ∈ Icc 1 1.2) : S.extension.val x ≤ 1.6 := by
  have F := S.extension_recurrence x ⟨(axis_one S.1.start).trans hx.1,hx.2⟩
  have G : 0 ≤ ∫ y, h y * S.extension.val (x-y) := by
    refine integral_nonneg fun y ↦ ?_
    by_cases e : y ∈ Icc b 1
    · exact mul_nonneg (S.1.nonneg y) (S.extension_range hx e).1
    rw [S.1.off _ e,zero_mul,Pi.zero_apply]
  apply le_of_mul_le_mul_left _ S.1.atom_pos
  linarith only [F,G,(verified_residuals.narrow.toTables.narrow S).1]

variable (P : Variation a b h p)
include S P

theorem centered_variation {x : ℝ} (hx : x ∈ Icc 1 1.2) :
    |(∫ y, p y * S.extension.val (x-y)) + 0.675| ≤ 1.7685 := by
  have H : Integrable (fun y ↦ p y * S.extension.val (x-y)) := by
    have A := Borel.product P.piece.integrable (shift x (rev S.extension))
    change Integrable (fun y ↦ p y * S.extension.val (-(y-x))) at A
    simpa only [neg_sub] using A
  have G : |∫ y, p y * S.extension.val (x-y) - p y * 0.675| ≤ 1.7685 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (P.piece.integrable.abs.mul_const 0.675) ?_).trans ?_
    · filter_upwards with y
      rw [Real.norm_eq_abs,← mul_sub,abs_mul]
      by_cases e : y ∈ Icc b 1
      · have E := S.extension_range hx e
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
        constructor <;> linarith only [E.1,E.2]
      rw [P.piece.off _ e,abs_zero,zero_mul,zero_mul]
    rw [integral_mul_const]
    have K := verified_residuals.narrow.toTables.variation_size S.1 P
    unfold size at K
    linarith only [K]
  rw [integral_sub H (P.piece.integrable.mul_const _),integral_mul_const,
    Variation.total S P,neg_one_mul,sub_neg_eq_add] at G
  exact G

theorem answer_load_bounds {x : ℝ} (hx : x ∈ Icc 1 1.2) :
    (S.responseLoad P).val x ∈ Icc (-2.3545) 2.6935 := by
  rw [S.responseLoad_eval P]
  constructor <;> linarith only [S.extension_tail hx,S.extension_cap hx,
    abs_le.mp (S.centered_variation P hx)]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @answer_load_bounds
#print axioms extension_cap
#print axioms centered_variation
#print axioms answer_load_bounds
