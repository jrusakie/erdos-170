module

public import Ruler170.LaplaceOffsetFour
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Transporte de la separación por una estimación puntual del exponencial amortiguado. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

theorem left_exp {z : ℂ} (h : z.re ≤ 0) : ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  let r := exp z.re
  have p : 0 ≤ r := (exp_pos _).le
  have q : r ≤ 1 := exp_le_one_iff.mpr h
  have g : 1-r ≤ -z.re := by unfold r; linarith only [add_one_le_exp z.re]
  have u := pow_le_pow_left₀ (sub_nonneg.mpr q) g 2
  have v := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := z.im)) p
  have d := mul_le_mul_of_nonneg_right q (sq_nonneg z.im)
  have f := congrArg (fun x : ℝ ↦ r^2*x) (sin_sq_add_cos_sq z.im)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.exp_re,Complex.exp_im,sub_zero,
    Complex.sq_norm,Complex.normSq_apply]
  unfold r at *
  linarith only [u,v,d,f]

theorem damp_transport {s t : ℂ} (h : s.re ≤ t.re) {x : ℝ} (p : 0 ≤ x) :
    ‖damp t x - damp s x‖ ≤ ‖t-s‖*(x*exp (-(s.re*x))) := by
  have k : (-((t-s)*(x:ℂ))).re ≤ 0 := by
    rw [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      mul_zero,sub_zero]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr h) p)
  have e : damp t x - damp s x = (Complex.exp (-((t-s)*(x:ℂ)))-1)*damp s x := by
    rw [damp,damp,sub_mul,one_mul,← Complex.exp_add]
    congr 2
    ring
  rw [e,norm_mul]
  apply (mul_le_mul_of_nonneg_right (left_exp k) (norm_nonneg _)).trans
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,damp,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,
    neg_mul,mul_assoc]

def frontSaving (x : ℝ) := (Ico (0:ℝ) 0.1).indicator (fun _ ↦ (0.071:ℝ)) x

theorem weighted_time {a x : ℝ} (ha : 2.44 ≤ a) (hx : 0 ≤ x) :
    x*exp (-(a*x)) ≤ 0.152 - frontSaving x := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have l := mul_le_mul_of_nonneg_right ha hx
  by_cases f : x ∈ Ico (0:ℝ) 0.1
  · rw [frontSaving,indicator_of_mem f]
    linarith only [f.2,add_one_le_exp (a*x),l]
  rw [frontSaving,indicator_of_notMem f,sub_zero]
  have t : 2.44*x ≤ exp (a*x-1) := by linarith only [l,add_one_le_exp (a*x-1)]
  have e := mul_le_mul t exp_one_gt_d9.le (by norm_num) (exp_pos _).le
  rw [← exp_add,sub_add_cancel] at e
  linarith only [hx,e]

theorem distance4x : ‖point b4 - point b4x‖ ≤ 0.1211 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  norm_num [re_point,im_point,D,b4,b4x]

theorem damp4x {x : ℝ} (hx : 0 ≤ x) :
    ‖damp (point b4) x - damp (point b4x) x‖ ≤ 0.1211 * (0.152-frontSaving x) := by
  have h : (point b4x).re ≤ (point b4).re := by norm_num [re_point,b4,b4x,D]
  exact (damp_transport h hx).trans (mul_le_mul distance4x
    (weighted_time (by norm_num [re_point,b4x,D]) hx) (mul_nonneg hx (exp_pos _).le) (by norm_num))

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @damp_transport
#print axioms left_exp
#print axioms damp4x
