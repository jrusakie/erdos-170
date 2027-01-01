module

public import Ruler170.LaplaceShape

/-!
# An integrated absolute error paid with the critical cosine
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open SparseRulers Borel

structure Roof where
  w : ℝ
  b : ℝ
  k : ℝ
  A : ℝ

namespace Roof

def level (d : Roof) := d.w*(1-d.k^2/32 + (1/2+d.k/16)*d.b*2.46739)
def slope (d : Roof) := d.w*(1/2+d.k/16)*d.b*3.1416
def intercept (d : Roof) := d.A-d.level
def fee (d : Roof) := d.intercept*1.5610178219 + d.slope*0.04806

structure Valid (d : Roof) (a : ℝ) : Prop where
  w0 : 0 ≤ d.w
  b0 : 0 ≤ d.b
  k0 : 0 ≤ d.k
  A0 : 0 ≤ d.A
  above : 0 ≤ d.intercept
  ratio : d.b*freq^2 ≤ a^2
  scale : d.w ≤ 2*exp (-a/2)
  top : 1+exp (-a)-d.A ≤ d.intercept - 0.626*d.slope

variable {d : Roof} {a : ℝ} (v : d.Valid a)
include v

theorem Valid.slope : 0 ≤ d.slope := by
  have := v.w0
  have := v.b0
  have := v.k0
  unfold Roof.slope
  positivity

theorem Valid.lower (x : ℝ) : d.level - d.slope*c freq x ≤ shell a x := by
  have h : d.b*(2.46739-3.1416*c freq x) ≤ (a*(x-1/2))^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (parabola_bound (freq*(x-1/2))) v.b0) ?_
    rw [mul_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right v.ratio (sq_nonneg _)
  have k := v.k0
  have l := mul_le_mul_of_nonneg_left h (show 0 ≤ 1/2+d.k/16 by positivity)
  have u : 1-d.k^2/32+(1/2+d.k/16)*(d.b*(2.46739-3.1416*c freq x)) ≤
      cosh (a*(x-1/2)) :=
    (add_le_add_right l _).trans (hyper_line _ _)
  rw [shell_eq]
  have z := (mul_le_mul_of_nonneg_left u v.w0).trans
    (mul_le_mul_of_nonneg_right v.scale (zero_le_one.trans (one_le_cosh _)))
  unfold level Roof.slope
  linarith only [z]

theorem Valid.error {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    |d.A-shell a x| ≤ d.intercept + d.slope*c freq x := by
  rw [abs_le]
  constructor
  · linarith only [shell_upper a h,v.top,mul_le_mul_of_nonneg_left (critical_floor h) v.slope]
  unfold intercept
  linarith only [v.lower x]

theorem Valid.integrated {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    (∫ x, d.intercept + d.slope*c freq x ∂μ) ≤ d.fee := by
  have g : re μ freq ≤ 0.04806 := by
    have e := (mass_bounds hf hc).2.2.2.2.1
    unfold power at e
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [e,sq_nonneg (im μ freq)]
  rw [integral_add (integrable_const _) (((good_c freq).integrable _).const_mul _),
    integral_const,smul_eq_mul,integral_const_mul,recenter (mem_ae_iff.mpr hf.1),mul_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (mass_bounds hf hc).2.1 v.above)
    (mul_le_mul_of_nonneg_left g v.slope)

end Roof
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @Roof.Valid.error
#print axioms Roof.Valid.error
#print axioms Roof.Valid.integrated
