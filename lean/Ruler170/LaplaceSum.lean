module

public import Ruler170.LaplaceShell

/-!
# A lower bound for the sum of the moduli

The two phases agree after rotating the conjugate of the left
transform and the unmodified right transform in opposite directions.
-/

@[expose] public section
open Real MeasureTheory Set
open scoped ComplexConjugate
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Borel

def rot (x : ℝ) := Complex.exp (↑x*Complex.I)
def centered (t x : ℝ) := rot (t*(x-1/2))

theorem rot_norm (x : ℝ) : ‖rot x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rotate_both (s : ℂ) (x : ℝ) :
    ↑(shell s.re x)*centered s.im x =
    rot (-s.im/2)*conj (damp s x) + rot (s.im/2)*damp s (1-x) := by
  rw [shell,Complex.ofReal_add,add_mul,centered,rot,rot,rot,damp,damp,
    Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_conj,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 2 <;> apply Complex.ext <;> simp <;> ring

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
include hf

theorem centered_power (t : ℝ) :
    ‖∫ x, centered t x ∂μ‖^2 = power μ t := by
  have i : Integrable (centered t) μ :=
    on_segment (mem_ae_iff.mpr hf.1) (by unfold centered rot; fun_prop)
  have a : (∫ x, centered t x ∂μ).re = re μ t := by
    refine (integral_re i).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    exact Complex.exp_ofReal_mul_I_re _
  have b : (∫ x, centered t x ∂μ).im = im μ t := by
    refine (integral_im i).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    exact Complex.exp_ofReal_mul_I_im _
  rw [Complex.sq_norm,Complex.normSq_apply,a,b,power,sq,sq]

theorem shell_integral (s : ℂ) :
    (∫ x, ↑(shell s.re x)*centered s.im x ∂μ) =
      rot (-s.im/2)*conj (P μ s) + rot (s.im/2)*Q μ s := by
  have l : Integrable (fun x ↦ rot (-s.im/2)*conj (damp s x)) μ :=
    on_segment (mem_ae_iff.mpr hf.1) (by unfold damp; fun_prop)
  have r : Integrable (fun x ↦ rot (s.im/2)*damp s (1-x)) μ :=
    on_segment (mem_ae_iff.mpr hf.1) (by unfold damp; fun_prop)
  simp_rw [rotate_both]
  rw [integral_add l r,integral_const_mul,integral_const_mul,integral_conj]
  simp only [damp,Complex.ofReal_sub,Complex.ofReal_one,P,Q]

theorem shell_norm (s : ℂ) :
    ‖∫ x, ↑(shell s.re x)*centered s.im x ∂μ‖ ≤ ‖P μ s‖ + ‖Q μ s‖ := by
  rw [shell_integral hf]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,rot_norm,rot_norm,one_mul,one_mul,Complex.norm_conj]

theorem sum_lower (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {s : ℂ} {d : Roof} (a : d.Valid s.re) {r : ℝ} (p : r^2 ≤ power μ s.im) :
    d.A*r-d.fee ≤ ‖P μ s‖ + ‖Q μ s‖ := by
  have i : Integrable (centered s.im) μ :=
    on_segment (mem_ae_iff.mpr hf.1) (by unfold centered rot; fun_prop)
  have j : Integrable (fun x ↦ ↑(shell s.re x)*centered s.im x) μ :=
    on_segment (mem_ae_iff.mpr hf.1) (by unfold shell centered rot; fun_prop)
  have g : ‖(d.A:ℂ)*(∫ x, centered s.im x ∂μ) -
      ∫ x, ↑(shell s.re x)*centered s.im x ∂μ‖ ≤ d.fee := by
    rw [← integral_const_mul,← integral_sub (i.const_mul _) j]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (a.integrated hf hc))
    apply integral_mono_ae (((i.const_mul _).sub j).norm)
      ((integrable_const _).add (((good_c freq).integrable _).const_mul _))
    filter_upwards [mem_ae_iff.mpr hf.1] with x hx
    simp only [Pi.sub_apply,Pi.add_apply]; rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      centered,rot_norm,mul_one]
    exact a.error hx
  have q := norm_le_norm_sub_add ((d.A:ℂ)*(∫ x, centered s.im x ∂μ))
    (∫ x, ↑(shell s.re x)*centered s.im x ∂μ)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a.A0] at q
  rw [← centered_power hf] at p
  linarith only [mul_le_mul_of_nonneg_left (le_of_sq_le_sq p (norm_nonneg _)) a.A0,
    q,g,shell_norm hf s]

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @sum_lower
#print axioms rotate_both
#print axioms centered_power
#print axioms shell_integral
#print axioms sum_lower
