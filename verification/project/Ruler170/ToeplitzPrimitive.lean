module

public import Ruler170.ToeplitzEnergy

/-!
# Differentiating a single cell by translated primitives

The increment is a difference of two ordinary integrals. This
avoids any interchange of pointwise differentiation and integration.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Spectral Ruler170.Shares
open FourierTransform
open scoped ComplexInnerProductSpace

namespace Band

def column (i : Cell) (x : ℝ) :=
  (∫ t in x-edge (i.val+1)..x-edge i, wave t) / √dx

theorem unit_eq (i : Cell) (x : ℝ) : kernelB.eval (unit i) x = column i x := by
  change dot (unit i) (fun y ↦ wave (x-y)) = _
  rw [symm,coefficient,coeff_eq,localInt,intervalIntegral.integral_comp_sub_left]
  rfl

theorem step_eq (v : Cell → ℝ) (x : ℝ) :
    kernelB.eval (Forms.step v) x = ∑ i, v i * column i x := by
  simp only [Kernel.eval,Forms.step,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  have E (i : Cell) : Integrable fun y ↦ v i * unit i y * kernelB.val x y :=
    Jet.integrable kernelB (scaled (v i) (unit_frame i).signal) x
  rw [integral_finsetSum _ (fun i _ ↦ E i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc,integral_const_mul,← unit_eq,Kernel.eval]

theorem column_diff (i : Cell) (a b : ℝ) :
    column i b - column i a = ∫ t in a..b, delta i t := by
  rw [column,column,← sub_div,intervalIntegral.integral_interval_sub_interval_comm'
    (continuous.intervalIntegrable _ _) (continuous.intervalIntegrable _ _)
    (continuous.intervalIntegrable _ _)]
  unfold delta
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((pulse_cont _).intervalIntegrable _ _) ((pulse_cont _).intervalIntegrable _ _)]
  unfold pulse
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_right]

theorem step_diff (v : Cell → ℝ) (a b : ℝ) :
    kernelB.eval (Forms.step v) b - kernelB.eval (Forms.step v) a = prim a (gradient v) b := by
  rw [step_eq,step_eq,← Finset.sum_sub_distrib,prim]
  unfold gradient
  rw [intervalIntegral.integral_finsetSum (f := fun i t ↦ v i * delta i t)
    (fun i _ ↦ ((delta_cont i).intervalIntegrable _ _).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,column_diff,intervalIntegral.integral_const_mul]

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.step_diff
