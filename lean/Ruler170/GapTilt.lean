module

public import Ruler170.SpillDirectResult

/-! Masa del filtro inclinado por intercambio de los factores con signo. -/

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

theorem against_reverse (μ ν : Measure ℝ) :
    against (tuned 4 μ) ν (fun z ↦ exp (-4*z)) = against (tuned 4 ν) μ (fun _ ↦ 1) := by
  have E (x y : ℝ) : exp (4*x) * exp (-4*(x-y)) = exp (4*y) := by
    rw [← exp_add]
    congr 1
    ring
  rw [against,against,tuned_apply,tuned_apply]
  simp only [← integral_const_mul,E]
  simp only [integral_const,smul_eq_mul,one_mul,integral_mul_const,mul_comm]

variable {k : Tilt} (p : Profiles k)

include p in
theorem mass_reverse : (∫ z, exp (-4*z) ∂k.H) = k.H.real univ := by
  have a := p.mixed (fun _ ↦ 1) (Or.inr continuous_const)
  rw [integral_const,smul_eq_mul,mul_one] at a
  rw [p.mixed _ (Or.inr (by fun_prop)),a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Shares.cross,phased,against_reverse]
  ring

theorem h_integrable {g : ℝ → ℝ} (k : Tilt) (c : Continuous g) : Integrable g k.H := by
  have i : IntegrableOn g (Icc (-0.11) 0.11) k.H := c.integrableOn_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem k.support] at i

theorem exp_square {z : ℝ} (h : z ∈ Icc (-0.11:ℝ) 0.11) :
    1 + exp (-4*z) ≤ 2*exp (-2*z) + 6*z^2 := by
  have a := abs_exp_sub_one_sub_id_le (x := -2*z)
    (abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩)
  have e : |exp (-2*z)-1| ≤ 2.44*|z| := by
    have j := abs_le.mp a
    have r := mul_le_mul_of_nonneg_right
      (show |z| ≤ 0.11 from abs_le.mpr h) (abs_nonneg z)
    rw [← sq,sq_abs] at r
    rw [abs_le]
    constructor <;> linarith only [r,j.1,j.2,le_abs_self z,neg_le_abs z]
  have z0 := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [mul_pow,sq_abs,sq_abs,sub_sq,← exp_nat_mul] at z0
  rw [show (↑(2:ℕ):ℝ)*(-2*z) = -4*z by push_cast; ring] at z0
  linarith only [z0,sq_nonneg z]

theorem mass_bound (ev : p.Even) (L : Light k) : k.H.real univ ≤ 1.002 := by
  have i := h_integrable (g := fun z ↦ exp (-4*z)) k (by fun_prop)
  have j := h_integrable (g := fun z ↦ exp (-2*z)) k (by fun_prop)
  have e := h_integrable (g := fun z ↦ z^2) k (by fun_prop)
  have b : (∫ z, 1 + exp (-4*z) ∂k.H) ≤ ∫ z, 2*exp (-2*z) + 6*z^2 ∂k.H :=
    integral_mono_ae ((integrable_const _).add i) ((j.const_mul _).add (e.const_mul _))
      (k.support.mono fun _ h ↦ exp_square h)
  rw [integral_add (integrable_const _) i,integral_const,smul_eq_mul,mul_one,mass_reverse p,
    integral_add (j.const_mul _) (e.const_mul _),integral_const_mul,integral_const_mul] at b
  have m : (∫ z, z^2 ∂k.H) ≤ 1.3*(∫ z, z^2 ∂k.K) := by
    have a := integral_mono_measure k.dom (ae_of_all _ fun z ↦ sq_nonneg z)
      (square_int k).smul_measure_nnreal
    rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at a
    exact a
  have j0 := Wide.tilted_cap p ev L
  unfold Light at L
  linarith only [b,m,L,j0]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.against_reverse
#check @Gap.mass_reverse
#check @Gap.exp_square
#check @Gap.mass_bound
#print axioms Gap.against_reverse
#print axioms Gap.mass_reverse
#print axioms Gap.exp_square
#print axioms Gap.mass_bound
