module

public import Ruler170.ToeplitzShift

/-!
# Correlation of the translated kernels

The square of the frequency multiplier occurs here, including its
normalisation. Only square integrability is used on the space side.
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

def pulse (a x : ℝ) := wave (x-a)

theorem pulse_cont (a : ℝ) : Continuous (pulse a) :=
  continuous.comp (continuous_id.sub continuous_const)

theorem lp (a : ℝ) : MemLp (pulse a) 2 := by
  apply (memLp_two_iff_integrable_sq (pulse_cont a).aestronglyMeasurable).mpr
  have E := square_hat (integrable a) (square_int a)
  simpa only [translate,Complex.norm_real,Real.norm_eq_abs,sq_abs,pulse] using E

theorem prod (a b : ℝ) : Integrable fun x ↦ pulse a x * pulse b x :=
  (lp a).integrable_mul (lp b)

theorem correlation (a b : ℝ) :
    (∫ x, pulse a x * pulse b x) = twin (a-b) := by
  have E := inner_hat (integrable a) (square_int a) (integrable b) (square_int b)
  simp only [before] at E
  simp only [translate,RCLike.inner_apply',Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re] at E
  exact E

def delta (i : Cell) (x : ℝ) :=
  (pulse (edge i) x - pulse (edge (i.val+1)) x) / √dx

theorem delta_cont (i : Cell) : Continuous (delta i) :=
  ((pulse_cont _).sub (pulse_cont _)).div_const _

theorem delta_lp (i : Cell) : MemLp (delta i) 2 := by
  have H := ((lp (edge i)).sub (lp (edge (i.val+1)))).mul_const (√dx)⁻¹
  unfold delta
  simpa only [div_eq_mul_inv,Pi.sub_apply] using H

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.correlation
