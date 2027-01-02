module

public import Ruler170.SpillBlade

/-! Pago de la ventana fija mediante una primitiva cuadrática. -/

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

def wedge (z : ℝ) : ℝ → ℝ :=
  (Icc 0.16 (0.27+z)).indicator (fun y ↦ (4.1*(y-0.16)+0.033)*0.70)

theorem wedge_int (z : ℝ) : Integrable (wedge z) :=
  ((show Continuous (fun y : ℝ ↦ (4.1*(y-0.16)+0.033)*0.70) by
    fun_prop).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem wedge_pos (z y : ℝ) : 0 ≤ wedge z y := by
  apply indicator_nonneg
  intro x h
  linarith only [h.1]

theorem wedge_pay {z : ℝ} (l : -0.11 ≤ z) :
    (∫ y, wedge z y) = 0.70*(2.05*(0.11+z)^2+0.033*(0.11+z)) := by
  have E (t : ℝ) : HasDerivAt (fun x ↦ (2.05*(x-0.16)^2+0.033*(x-0.16))*0.70)
      ((4.1*(t-0.16)+0.033)*0.70) t := by
    have d := (hasDerivAt_id' t).sub_const 0.16
    convert ((((d.pow 2).const_mul 2.05).add (d.const_mul 0.033)).mul_const 0.70) using 1
    ring
  rw [wedge,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [l]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (2.05*(x-0.16)^2+0.033*(x-0.16))*0.70)
      (fun t _ ↦ E t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d in
theorem blade_pay {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 0.35) {z : ℝ} (l : -0.11 ≤ z) :
    (Borel.slice u.ref (blade u t)).val z ≤ 0.70*(2.05*(0.11+z)^2+0.033*(0.11+z)) := by
  rw [← left_read,← ref_signed,signed_read,← wedge_pay l]
  refine integral_mono (Borel.product (ref_piece u).integrable (shift z (blade u t))) (wedge_int z) ?_
  intro y
  change u.shape.val y * (blade u t).val (y-z) ≤ _
  by_cases i : y ∈ Icc u.b 1
  · by_cases j : y-z ∈ Ico (0.05:ℝ) 0.27
    · have R : y ∈ Icc (0.16:ℝ) (0.27+z) :=
        ⟨le_trans (by norm_num) ((begin_bound d).1.trans i.1),by linarith only [j.2]⟩
      have W := blade_range d ht (y-z)
      rw [wedge,indicator_of_mem R]
      exact mul_le_mul ((le_abs_self _).trans (ramp d i)) W.2 W.1
        ((abs_nonneg _).trans (ramp d i))
    rw [blade_off t j,mul_zero]
    exact wedge_pos _ _
  rw [(ref_piece u).off _ i,zero_mul]
  exact wedge_pos _ _

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.wedge_pay
#check @Wide.blade_pay
#print axioms Wide.wedge_pay
#print axioms Wide.blade_pay
