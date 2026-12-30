module

public import Ruler170.GramAllowances

/-! Extinción cuadrática en el corte y sexto momento de la banda. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Band
open Ruler170.Forms Ruler170.Spectral
open Ruler170.Stationary (b₀)

def stepAngle : ℝ := Ω * dx

theorem mesh_upper : dx ≤ 0.000671 := by norm_num [dx,b₀]

theorem freq_upper : Ω ≤ 242 := by
  rw [omega,s₀,div_le_iff₀ (by positivity)]
  have l : 0.00403 ≤ √(0.0000163:ℝ) := le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have u : √(0.95:ℝ) ≤ 0.975 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [l,u]

theorem cut_upper : cutoff ≤ 41 := by
  have E := freq_upper
  unfold Ω at E
  nlinarith only [E,pi_gt_three,cut_pos]

theorem step_bound : |stepAngle| ≤ 0.163 := by
  rw [stepAngle,abs_of_pos (mul_pos omega_pos dx_pos)]
  exact (mul_le_mul freq_upper mesh_upper dx_pos.le (by norm_num)).trans (by norm_num)

theorem window_unit (f : ℝ → ℝ) :
    eval f = cutoff * ∫ t in Ioc (-1:ℝ) 1, f (cutoff*t) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left f cut_pos.ne',smul_eq_mul,mul_neg_one,mul_one,
    mul_inv_cancel_left₀ cut_pos.ne']
  rfl

theorem cos_decay {x y : ℝ} (p : 0 ≤ x) (q : x ≤ y) :
    cos x ^ 2 - cos y ^ 2 ≤ y^2 - x^2 := by
  have e : sin (y+x) * sin (y-x) = cos x^2 - cos y^2 := by
    rw [sin_add,sin_sub,← sq_sub_sq,mul_pow,mul_pow,sin_sq,sin_sq]
    ring
  have a (t : ℝ) (u : 0 ≤ t) : |sin t| ≤ t := by
    simpa only [sin_zero,sub_zero,abs_of_nonneg u] using abs_sin_sub_sin_le t 0
  rw [← e,sq_sub_sq y x]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (a _ (by linarith only [p,q])) (a _ (sub_nonneg.mpr q)) (abs_nonneg _)
    (by linarith only [p,q])

theorem scaled_band {t : ℝ} (ht : |t| ≤ 1) : band (cutoff*t) ≤ 1 - t^2 := by
  have E : √0.0000163 * (2*π) * |cutoff*t| = √0.95 * |t| := by
    rw [abs_mul,abs_of_pos cut_pos,← mul_assoc,cutoff,mul_div_cancel₀ _ (by positivity)]
  have a : √(0.95:ℝ) * |t| ≤ √0.95 :=
    mul_le_of_le_one_right (sqrt_nonneg _) ht
  rw [band,flat,span_eq,E,min_eq_left a,κ]
  refine (cos_decay (by positivity) a).trans ?_
  rw [mul_pow,sq_sqrt (by norm_num),sq_abs]
  have h : t^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using ht)
  linarith only [h]

def sixth (t : ℝ) := (1-t^2)*t^6

theorem sixth_mass : (∫ t in Ioc (-1:ℝ) 1, sixth t) = 4/63 := by
  have p (n : ℕ) : Continuous (fun t : ℝ ↦ t^n) := by fun_prop
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    show sixth = fun t : ℝ ↦ t^6-t^8 by funext t; unfold sixth; ring,
    intervalIntegral.integral_sub ((p 6).intervalIntegrable _ _) ((p 8).intervalIntegrable _ _),
    integral_pow,integral_pow]
  norm_num

end Ruler170.Wirtinger.Band
open Ruler170.Wirtinger.Band
#check @scaled_band
#check @sixth_mass
#print axioms step_bound
#print axioms window_unit
#print axioms scaled_band
#print axioms sixth_mass
