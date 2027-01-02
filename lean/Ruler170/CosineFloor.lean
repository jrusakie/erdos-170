module

public import Ruler170.CosinePrice
public import Ruler170.Polar
public import Ruler170.Balance
public import Ruler170.Windows

/-!
# Frequency lower bound for the actual cluster law

The measure normalized in the proof is the restriction to [0,1/20).
All identities also apply when the variance vanishes.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Borel Windows Reduction Harmonic Ruler170.Dual

def span (v t : ℝ) := √v * |t|
def base (v t : ℝ) := cos (min (span v t) (π/2))^2
def flat (v t : ℝ) := cos (min (span v t) (√0.95))^2
def deficit (v t : ℝ) := flat v t - base v t

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem length_sq (μ : Measure ℝ) (t : ℝ) :
    span (variance μ) t ^2 = variance μ*t^2 := by
  rw [span,mul_pow,sq_sqrt (variance_nonneg μ),sq_abs]

theorem cost_mean (ha : 0 < initial μ) (t : ℝ)
    (h : span (variance μ) t ≤ π/2) :
    initial μ * cos (span (variance μ) t) ≤
      ∫ x, cos (t*(x-centre μ)) ∂front μ := by
  let s := span (variance μ) t
  have P : 0 ≤ s := mul_nonneg (sqrt_nonneg _) (abs_nonneg _)
  obtain ⟨b,r⟩ := cosine_quadratic P h
  have J := second_int μ (centre μ)
  have E : (∫ x, t^2*(x-centre μ)^2 - s^2 ∂front μ) = 0 := by
    rw [integral_sub (J.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,smul_eq_mul,front_mass]
    dsimp only [s]
    rw [length_sq,variance]
    unfold front
    field_simp
    ring
  have c : Good (fun x ↦ cos (t*(x-centre μ))) := ⟨by fun_prop,1,fun _ ↦ abs_cos_le_one _⟩
  have j : Integrable (fun x ↦ b*(t^2*(x-centre μ)^2-s^2)) (front μ) :=
    ((J.const_mul (t^2)).sub (integrable_const (s^2))).const_mul b
  have C : (∫ x, cos s-b*(t^2*(x-centre μ)^2-s^2) ∂front μ) ≤
      ∫ x, cos (t*(x-centre μ)) ∂front μ := by
    apply integral_mono ((integrable_const _).sub j) (c.integrable _)
    intro x
    change cos s-b*(t^2*(x-centre μ)^2-s^2) ≤ cos (t*(x-centre μ))
    rw [← mul_pow]
    exact r _
  rw [integral_sub (integrable_const _) j,integral_const_mul,E,integral_const,
    front_mass,smul_eq_mul,mul_zero,sub_zero] at C
  exact C

theorem cosine_floor (ha : 0 < initial μ) (t : ℝ) :
    base (variance μ) t ≤ ∫ z, score t z ∂kernel μ := by
  rw [kernel,integral_smul_nnreal_measure, NNReal.smul_def,Real.coe_toNNReal _ (by positivity),
    smul_eq_mul,real_power]
  change _ ≤ 1 / initial μ ^2 * power (front μ) t
  rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < initial μ ^2)]
  unfold base
  rcases le_total (span (variance μ) t) (π/2) with g|g
  · rw [min_eq_left g,← mul_pow]
    have L := cost_mean ha t g
    have e (x : ℝ) : t*(x-centre μ) = t*(x-1/2)-t*(centre μ-1/2) := by ring
    simp_rw [e] at L
    rw [projected] at L
    obtain ⟨θ,_,H⟩ := polar (re (front μ) t) (im (front μ) t)
    have h : phase (front μ) t θ := H
    rw [(projection h _).1] at L
    have a := L.trans (mul_le_of_le_one_right (sqrt_nonneg _) (cos_le_one _))
    have p : 0 ≤ span (variance μ) t := mul_nonneg (sqrt_nonneg _) (abs_nonneg _)
    have b := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [p,pi_pos]) g
    exact (pow_le_pow_left₀ (mul_nonneg ha.le b) a 2).trans_eq (sq_sqrt (power_nonneg ..))
  rw [min_eq_right g,cos_pi_div_two]
  simpa using power_nonneg (front μ) t

end Ruler170.Spectral
#print axioms Ruler170.Spectral.cosine_floor
