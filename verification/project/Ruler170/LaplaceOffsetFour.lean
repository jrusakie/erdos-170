module

public import Ruler170.LaplaceZone

/-! Centro certificado del disco ajustado y cota del producto. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

def offsetNum (s z : ℂ) (m : ℝ) := 1 - z^2 + (m:ℂ)*s*z

theorem displaced_num {s : ℂ} (h : s ≠ 0) (m : ℝ) :
    displaced s m * s = offsetNum s (Complex.exp (-s)) m := by
  rw [displaced,main,offsetNum,mul_assoc,add_mul,div_mul_cancel₀ _ h,mul_add,mul_sub,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  ring

theorem small_displaced {s z : ℂ} {m : ℝ} (a : 0 ≤ s.re) (u : 29 ≤ ‖s‖)
    (v : ‖s‖ ≤ 200) (p : |m| ≤ 1) (e : ‖z - Complex.exp (-s)‖ ≤ 1/10^14)
    (n : ‖offsetNum s z m‖ ≤ 3/10^9) : ‖displaced s m‖ ≤ 1/10^9 := by
  have h : s ≠ 0 := norm_pos_iff.mp (by linarith only [u])
  have k : ‖Complex.exp (-s)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.neg_re,exp_le_one_iff]
    exact neg_nonpos.mpr a
  have z' : ‖z‖ ≤ 2 := by linarith only [k,e,norm_le_norm_sub_add z (Complex.exp (-s))]
  have y : ‖(m:ℂ)*s - z - Complex.exp (-s)‖ ≤ 203 := by
    have w : ‖(m:ℂ)*s‖ ≤ 200 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) p).trans v
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add w z')) k).trans (by norm_num))
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 29)
  apply (mul_le_mul_of_nonneg_left u (norm_nonneg (displaced s m))).trans
  rw [← norm_mul,displaced_num h]
  have id : offsetNum s (Complex.exp (-s)) m = offsetNum s z m -
      (z-Complex.exp (-s))*((m:ℂ)*s-z-Complex.exp (-s)) := by
    unfold offsetNum; ring
  rw [id]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add n (mul_le_mul e y (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem displaced4x :
    ‖displaced (point b4x) (0.43677664-21.25*0.002309383578)‖ ≤ 1/10^9 := by
  apply small_displaced ok4x.real
    ((show 29 ≤ (point b4x).im by norm_num [im_point,b4x,D]).trans (Complex.im_le_norm _))
    ((Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [im_point,re_point,b4x,D]))
    (by norm_num) (proxy_error ok4x (valid ok4x data4x_ok))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [offsetNum,sq]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,zero_sub,proxy_re,proxy_im,re_point,im_point]
  norm_num [data4x,b4x,D,Gaussian.unit]

theorem adjusted_product {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    ‖P μ (point b4x)‖ * ‖Q μ (point b4x)‖ ≤ 0.004723 := by
  have nz : point b4x ≠ 0 := by
    intro w
    have h := ok4x.imag
    rw [w,Complex.zero_im] at h
    exact lt_irrefl _ h
  have h := displaced_disk hf hc nz (by norm_num) (by norm_num) (B := 0.002309383578)
    (by linarith only [bounds.1]) envelope4x
  rw [← norm_mul]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h displaced4x).trans
    (by linarith only [decay4x.2]))

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @adjusted_product
#print axioms small_displaced
#print axioms displaced4x
#print axioms adjusted_product
