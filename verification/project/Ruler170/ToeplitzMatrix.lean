module

public import Ruler170.ToeplitzPrimitive

/-!
# A Toeplitz bound for every step input

Bound the derivative on the mesh by its whole-line energy.
The omitted operator estimate has no hypothesis on the input.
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

theorem derivative (v : Cell → ℝ) :
    Derivative (kernelB.apply (Forms.step v)) (gradient v) := by
  refine ⟨(gradient_cont v).integrableOn_Icc,(gradient_sq v).integrableOn,fun x l y r ↦ ?_⟩
  unfold Kernel.apply
  rw [indicator_of_mem l,indicator_of_mem r,step_diff]

theorem omitted : Toeplitz kernelB.operator entry := by
  intro v
  have E := (derivative v).bound (Jet.frame kernelB (step_frame v).signal)
  have L := setIntegral_le_integral (s := mesh) (gradient_sq v)
    (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact E.trans ((mul_le_mul_of_nonneg_left L (sq_nonneg _)).trans_eq (energy v))

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.omitted
