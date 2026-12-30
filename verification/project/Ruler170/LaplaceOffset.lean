module

public import Ruler170.LaplaceBudget

/-! Discos descentrados. Cargar a la misma pérdida una parte del desplazamiento de la masa. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

def offsetWave (s : ℂ) (c x : ℝ) :=
  wave s x - 1 + ((c * loss freq x : ℝ) : ℂ)

def displaced (s : ℂ) (m : ℝ) := Complex.exp (-s)*(main s + (m : ℂ))

theorem wave_re (s : ℂ) (x : ℝ) :
    (wave s x).re = cosh (s.re*x) * cos (s.im*x) := by
  rw [wave,Complex.cosh,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    Complex.add_re,Complex.exp_re,Complex.exp_re,Complex.neg_re,Complex.neg_im,Real.cos_neg,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_zero,zero_add,cosh_eq]
  ring

theorem offset_square (s : ℂ) (c x : ℝ) :
    ‖offsetWave s c x‖^2 = (cosh (s.re*x) - cos (s.im*x))^2 +
      2*c*loss freq x*(cosh (s.re*x)*cos (s.im*x)-1) + (c*loss freq x)^2 := by
  have E (z : ℂ) (a : ℝ) : ‖z + a‖^2 = ‖z‖^2 + 2*a*z.re + a^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [offsetWave,E,Complex.sub_re,wave_re,Complex.one_re,wave,norm_cosh_sub_one,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_zero,zero_add]
  ring

theorem offset_factor (s : ℂ) (c x : ℝ) :
    let C := cosh (s.re*x) - 1
    let D := loss s.im x
    let L := loss freq x
    ‖offsetWave s c x‖^2 = (C+c*L)^2 + D*(D+2*C-2*c*L*(1+C)) := by
  rw [offset_square]
  simp only [loss,score]
  ring

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℂ} {c K B : ℝ}
  (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

include hf in
theorem offset_average (h : ∀ x ∈ Icc (0:ℝ) 1, ‖offsetWave s c x‖ ≤ K * loss freq x) :
    ‖(∫ t, wave s t ∂fold μ) - ((fold μ).real univ : ℂ) +
      ((c * ∫ t, loss freq t ∂fold μ : ℝ) : ℂ)‖ ≤ K * ∫ t, loss freq t ∂fold μ := by
  have w : (∫ _t : ℝ, (1:ℂ) ∂fold μ) = ((fold μ).real univ : ℂ) := by
    rw [integral_const,Complex.real_smul,mul_one]
  have F : Integrable (fun x ↦ wave s x - 1) (fold μ) :=
    (wave_integrable hf s).sub (integrable_const (1:ℂ))
  have L := (good_loss freq).integrable (fold μ)
  have G : Integrable (fun x ↦ ((c*loss freq x : ℝ) : ℂ)) (fold μ) := (L.const_mul c).ofReal
  have E : (∫ x, offsetWave s c x ∂fold μ) = (∫ t, wave s t ∂fold μ) -
      ((fold μ).real univ : ℂ) + ((c * ∫ t, loss freq t ∂fold μ : ℝ) : ℂ) := by
    unfold offsetWave
    rw [integral_add F G,integral_sub (wave_integrable hf s) (integrable_const _),
      w,integral_complex_ofReal,integral_const_mul]
  rw [← E,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (F.add G).norm (L.const_mul K) ((supported hf).mono h))

include hf hc in
theorem displaced_disk (nz : s ≠ 0) (c0 : 1/2 ≤ c) (k : c ≤ K)
    (b : 2.43677664-leech ≤ B)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ‖offsetWave s c x‖ ≤ K * loss freq x) :
    ‖P μ s * Q μ s - displaced s (0.43677664-c*B)‖ ≤ exp (-s.re)*(K*B) := by
  let J := ∫ t, loss freq t ∂fold μ
  let d := 0.43677664 - (fold μ).real univ
  have d0 : 0 ≤ d := sub_nonneg.mpr (mass_bounds hf hc).2.2.2.1
  have d1 : d ≤ B-J := by
    unfold d J
    linarith only [b,total hf,(pays hf).2]
  have r : 0 ≤ B-J := d0.trans d1
  have E : |c*(B-J)-d| ≤ c*(B-J) := by
    rw [abs_le]
    constructor <;> linarith only [d0,d1,mul_le_mul_of_nonneg_right c0 r]
  rw [exact_product hf nz,displaced,← mul_sub,add_sub_add_left_eq_sub,norm_mul,
    Complex.norm_exp,Complex.neg_re]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have T (z : ℂ) :
      z - ((0.43677664-c*B:ℝ):ℂ) =
        (z - ((fold μ).real univ : ℂ) + ((c*J:ℝ):ℂ)) + ((c*(B-J)-d:ℝ):ℂ) := by
    unfold d
    push_cast
    ring
  rw [T]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (offset_average hf h) E).trans
    (by change K*J + c*(B-J) ≤ _; linarith only [mul_le_mul_of_nonneg_right k r])

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @displaced_disk
#print axioms offset_factor
#print axioms displaced_disk
