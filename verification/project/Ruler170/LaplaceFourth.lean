module

public import Ruler170.LaplaceTrace4

/-! Quantitative estimates for the damped parameter number 4. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open SparseRulers Branches

theorem limit4 : ‖point b4‖ ≤ (30:ℕ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,re_point,im_point]
  norm_num [D,b4]

theorem size4 : 0.07709 ≤ exp (-(point b4).re) ∧ exp (-(point b4).re) ≤ 0.07711 :=
  proxy_size ok4 (valid ok4 data4_ok) (by norm_num)
    (by rw [proxy_re,proxy_im]; norm_num [data4,Gaussian.unit])
    (by rw [proxy_re,proxy_im]; norm_num [data4,Gaussian.unit])

theorem small4 : ‖center (point b4)‖ + radius (point b4) ≤ 0.00863 := by
  have n := small_test ok4 (valid ok4 data4_ok) size4 (R := 43.86)
    (by norm_num [im_point,b4,D,freq]) (by norm_num [im_point,b4,D])
    (limit4.trans (by norm_num)) (by norm_num [im_point,b4,D,freq])
    (numerator_bound (by rw [proxy_re,proxy_im,re_point,im_point]
                         norm_num [data4,b4,D,Gaussian.unit]))
  exact n.trans (by norm_num)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem product4 : ‖P μ (point b4)‖ * ‖Q μ (point b4)‖ ≤ 0.00863 :=
  (product_small hf hc ok4.real ok4.imag).trans small4

theorem left_norm {s : ℂ} (h : 0 ≤ s.re) : ‖P μ s‖ ≤ 1.5610178219 := by
  have g : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have i : Integrable (damp s) μ := on_segment g (by unfold damp; fun_prop)
  refine (norm_integral_le_integral_norm (damp s)).trans ?_
  have t : ∀ᵐ x ∂μ, ‖damp s x‖ ≤ 1 := g.mono (fun _ hx ↦ damp_norm h hx.1)
  apply (integral_mono_ae i.norm (integrable_const _) t).trans
  rw [integral_const,smul_eq_mul,mul_one,recenter g]
  exact (mass_bounds hf hc).2.1

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @product4
#print axioms small4
#print axioms product4
#print axioms left_norm
