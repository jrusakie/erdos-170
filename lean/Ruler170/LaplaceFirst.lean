module

public import Ruler170.LaplaceDisk
public import Ruler170.LaplaceTrace1

/-!
# The first small product, with no side chosen in advance
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers

theorem proxy_re (T : Trace) : (proxy T).re = (T.last.x:ℝ) / Gaussian.unit := by
  rw [proxy, Complex.div_natCast_re, Gaussian.val_x]

theorem proxy_im (T : Trace) : (proxy T).im = (T.last.y:ℝ) / Gaussian.unit := by
  rw [proxy, Complex.div_natCast_im, Gaussian.val_y]

theorem proxy_size {b : Gaussian} {T : Trace} (a : Allowed b) (h : T.Valid b)
    {l u : ℝ} (q : 1/10^14 ≤ u)
    (lo : (l+1/10^14)^2 ≤ (proxy T).re^2 + (proxy T).im^2)
    (hi : (proxy T).re^2 + (proxy T).im^2 ≤ (u-1/10^14)^2) :
    l ≤ exp (-(point b).re) ∧ exp (-(point b).re) ≤ u := by
  have E := (abs_norm_sub_norm_le _ _).trans (proxy_error a h)
  rw [Complex.norm_exp,Complex.neg_re,abs_le] at E
  have eq : ‖proxy T‖^2 = (proxy T).re^2 + (proxy T).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have z := le_of_sq_le_sq (lo.trans_eq eq.symm) (norm_nonneg _)
  have w := le_of_sq_le_sq (eq.trans_le hi) (sub_nonneg.mpr q)
  constructor <;> linarith only [E.1,E.2,z,w]

theorem numerator_bound {s z : ℂ}
    (b : |1 - (z.re*z.re - z.im*z.im) + 0.43677664*s.re*z.re - 0.43677664*s.im*z.im| +
      |-(z.re*z.im+z.im*z.re) + 0.43677664*s.re*z.im + 0.43677664*s.im*z.re| ≤ 1/10^7) :
    ‖numerator s z‖ ≤ 1/10^7 := by
  have k : (0.43677664:ℂ) = ((0.43677664:ℝ):ℂ) := by norm_num
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  unfold numerator
  rw [k,sq]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,zero_sub]
  rw [show 1-(z.re*z.re-z.im*z.im) +
      (0.43677664*s.re*z.re-0.43677664*s.im*z.im) =
      1-(z.re*z.re-z.im*z.im)+0.43677664*s.re*z.re-0.43677664*s.im*z.im by ring,
      ← add_assoc (-(z.re * z.im + z.im * z.re))]
  exact b

theorem first_small : ‖center (point b1)‖ + radius (point b1) ≤ 0.00353 := by
  have v := valid ok1 data1_ok
  have k := proxy_error ok1 v
  obtain ⟨l,h⟩ := proxy_size ok1 v (l := 0.2186) (u := 0.2187)
    (by norm_num)
    (by rw [proxy_re,proxy_im]; norm_num [data1,Gaussian.unit])
    (by rw [proxy_re,proxy_im]; norm_num [data1,Gaussian.unit])
  have t : freq < (point b1).im := by norm_num [im_point,b1,D,freq]
  have r := radius_upper ok1.real t l h (R := 5.83)
    (by norm_num [im_point,b1,D,freq])
  have y := small_center ok1.real
    ((show 1 ≤ (point b1).im by norm_num [im_point,b1,D]).trans (Complex.im_le_norm _))
    ((Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [im_point,re_point,b1,D])) k
    (numerator_bound (by rw [proxy_re,proxy_im,re_point,im_point]
                         norm_num [data1,b1,D,Gaussian.unit]))
  exact (add_le_add y r).trans (by norm_num)

theorem first_product {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    ‖P μ (point b1)‖ * ‖Q μ (point b1)‖ ≤ 0.00353 :=
  (product_small hf hc ok1.real ok1.imag).trans first_small

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @first_product
#print axioms first_small
#print axioms first_product
