module

public import Ruler170.GapTailArea

/-! El límite móvil de la primitiva se transporta por la longitud de una sola franja. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

theorem jump_near : Jets.Near jump 1 (Jets.read jump) 1 0 := by
  constructor
  · simp_rw [show Jets.read jump = fun x ↦ if 0 ≤ x then 1 else 0 from funext jump_read]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · intro x hx
    rw [jump_read,ite_eq_right hx.not_ge]
  · intro x _
    rw [jump_read]
    split <;> norm_num
  · exact le_rfl
  filter_upwards with x
  intro _
  simp [Jets.evalT]

def partialRow (F : Data) (s : ℝ) :=
  Jets.evalT (primitive (Jets.source F false false)) Jets.S s

theorem primitive_close {F : Data} (G : Jets.Good F) {s : ℝ} (l : s ≤ 2) :
    |(∫ x in Iic s, F.val x) - partialRow F s| ≤ 1e-68 := by
  have E := (Jets.near G false).error jump_near l
  have h : Jets.conv F.val (Jets.read jump) s = ∫ x in Iic s, F.val x := by
    rw [Jets.conv,← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with x
    simp only [jump_read,sub_nonneg]
    by_cases u : x ≤ s <;> simp [u]
  rw [mul_one] at E
  rw [← h,abs_sub_comm]
  exact E.trans (by norm_num)

variable {a b : ℝ} {h w : ℝ → ℝ} {F : Data} {f : ℝ → ℝ}

theorem Entry.prefix_error (e : Entry b f F) (s : ℝ) :
    |(∫ x in Iic s, f x) - ∫ x in Iic s, F.val x| ≤ 1e-13 := by
  have i := e.actual.integrable.sub e.table.integrable
  rw [← integral_sub e.actual.integrable.integrableOn e.table.integrable.integrableOn,
    ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral i.norm (ae_of_all _ fun _ ↦ norm_nonneg _)).trans (by
      simp only [Real.norm_eq_abs]
      exact e.delta))

theorem Entry.moving (e : Entry b f F) (S : Solution a b h w) {t : ℝ} (l : t ≤ 1) :
    |(∫ x in Iio (b+t), f x) - partialRow F (b₀+t)| ≤ 2e-13 := by
  have E := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have z : b+t ≤ b₀+t := add_le_add_left (sub_pos.mp E.1).le _
  have B : |(∫ x in Iic (b₀+t), F.val x) - ∫ x in Iic (b+t), F.val x| ≤ 2e-38 := by
    rw [← icc_strip z e.table.integrable.integrableOn,← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C := 6)
      (fun x _ ↦ (Real.norm_eq_abs _).trans_le (e.code.bounded x))).trans ?_
    rw [Real.volume_real_Ioc_of_le z]
    linarith only [E.2.1]
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic,abs_le]
  have C := primitive_close e.code (show b₀+t ≤ 2 by linarith only [axis_one centre_mem,l])
  constructor <;> linarith only [abs_le.mp (e.prefix_error (b+t)),abs_le.mp B,abs_le.mp C]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.jump_near
#check @Gap.primitive_close
#check @Gap.Entry.prefix_error
#check @Gap.Entry.moving
#print axioms Gap.jump_near
#print axioms Gap.primitive_close
#print axioms Gap.Entry.prefix_error
#print axioms Gap.Entry.moving
