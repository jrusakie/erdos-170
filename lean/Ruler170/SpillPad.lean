module

public import Ruler170.SpillShapeSums

/-! Retirada exacta de los indicadores y de las raíces de los pesos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

theorem left_exact (b : ℝ) (f g : Test) {a : ℝ} (l : 0.05 ≤ a) (h : a ≤ 1.11)
    (off : ∀ x ∈ Ico (0.05:ℝ) a, f.val x = 0)
    (on : ∀ x ∈ Icc a 1.11, f.val x = g.val x) :
    Spectral.weight (left b f) =
      exp (4*b)/0.055 * (∫ x in a..1.11, (g.val x)^2 * exp (-4*x)) := by
  have E : ∀ x ∉ Icc a 1.11, (left b f x)^2 = 0 := by
    intro x hx
    by_cases q : x ∈ pad
    · have R : x < a := lt_of_not_ge (fun t ↦ hx ⟨t,q.2⟩)
      rw [left,off x ⟨q.1,R⟩,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [left,indicator_of_notMem q,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [Spectral.weight,← setIntegral_eq_integral_of_forall_compl_eq_zero E,
    intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have k : x ∈ pad := ⟨l.trans hx.1,hx.2⟩
  change (left b f x)^2 = exp (4*b)/0.055 * ((g.val x)^2 * exp (-4*x))
  rw [left,indicator_of_mem k,on x hx,mul_pow,inv_pow,sq_sqrt (weight_pos b x).le,
    Borel.weight,show 4*(x-b) = 4*x-4*b by ring,exp_sub,neg_mul,exp_neg]
  field_simp

theorem right_exact (b : ℝ) (f : Test) :
    Spectral.weight (rightSide b f) =
      (0.055 * exp (-4*b)) * (∫ x in (0.05:ℝ)..1.11, (f.val x)^2 * exp (4*x)) := by
  have E : ∀ x ∉ pad, (rightSide b f x)^2 = 0 := by
    intro x hx
    rw [rightSide,indicator_of_notMem hx,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [Spectral.weight,← setIntegral_eq_integral_of_forall_compl_eq_zero E,
    intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1.11),
    ← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change (rightSide b f x)^2 = (0.055 * exp (-4*b)) * ((f.val x)^2 * exp (4*x))
  rw [rightSide,indicator_of_mem (show x ∈ pad from hx),mul_pow,sq_sqrt (weight_pos b x).le,
    Borel.weight,show 4*(x-b) = 4*x + -4*b by ring,exp_add]
  ring

theorem left_scale {b : ℝ} (e : b ≤ 0.1602) : exp (4*b)/0.055 ≤ 34.52 := by
  have P := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4))).trans
    br1602.up.2
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.055)).mpr (P.trans (by norm_num))

theorem right_scale {b : ℝ} (e : 0.16019 ≤ b) : 0.055 * exp (-4*b) ≤ 0.029 := by
  have P := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left e (by norm_num : (-4:ℝ) ≤ 0))).trans
    br16019.down.2
  linarith only [P]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.left_exact
#check @Wide.right_exact
#check @Wide.left_scale
#check @Wide.right_scale
#print axioms Wide.left_exact
#print axioms Wide.right_exact
#print axioms Wide.left_scale
#print axioms Wide.right_scale
