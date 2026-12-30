module

public import Ruler170.LaplaceEnvelope
public import Ruler170.LaplaceTrace4x

/-! Tres intervalos para el punto de Laplace ajustado. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

theorem scale_cosh {a l u x : ℝ} {k : ℕ} (a0 : 0 ≤ a) (l0 : 0 < l)
    (b : l ≤ exp (-a)) (u0 : 0 < u) (x0 : 0 ≤ x) (t : 10*x = (k:ℝ))
    (h : 1 ≤ l^k*u^10) : cosh (a*x) ≤ (u+u⁻¹)/2 := by
  have E : exp (-a)^k * exp (a*x)^10 = 1 := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
    rw [show (k:ℝ)*(-a)+(↑(10:ℕ):ℝ)*(a*x) = 0 by push_cast; rw [← t]; ring,exp_zero]
  have F : exp (a*x) ≤ u := by
    by_contra! p
    have B := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ p u0.le (by decide : (10:ℕ) ≠ 0)) (pow_pos l0 k)
    have D := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0.le b k)
      (pow_nonneg (exp_pos (a*x)).le 10)
    exact (h.trans_lt (B.trans_le D)).ne E.symm
  rw [← cosh_log u0,cosh_le_cosh,abs_of_nonneg (mul_nonneg a0 x0)]
  exact ((le_log_iff_exp_le u0).mpr F).trans (le_abs_self _)

theorem loss_tenth : 0.099 ≤ loss freq 0.1 := by
  have p : 0.2225 ≤ sin (freq * 0.1 / 2) :=
    le_trans (by norm_num [freq]) (sin_ge_sub_cube (by norm_num [freq]))
  rw [loss,score,shift]
  linarith only [pow_le_pow_left₀ (by norm_num) p 2]

theorem loss_nine : 1.59 ≤ loss freq 0.9 := by
  have t : 0 ≤ freq*0.9-π := by unfold freq; linarith only [pi_lt_d6]
  have v : freq*0.9-π ≤ 0.904 := by unfold freq; linarith only [pi_gt_d6]
  have r := one_sub_sq_div_two_le_cos (x := freq*0.9-π)
  rw [cos_sub_pi] at r
  unfold loss score
  linarith only [r,pow_le_pow_left₀ t v 2]

theorem decay4x : 0.087019 ≤ exp (-(point b4x).re) ∧ exp (-(point b4x).re) ≤ 0.087020 :=
  proxy_size ok4x (valid ok4x data4x_ok) (by norm_num)
    (by rw [proxy_re,proxy_im]; norm_num [data4x,Gaussian.unit])
    (by rw [proxy_re,proxy_im]; norm_num [data4x,Gaussian.unit])

theorem envelope4x (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) :
    ‖offsetWave (point b4x) 21.25 x‖ ≤ 23.50 * loss freq x := by
  have P {u x : ℝ} {k : ℕ} := scale_cosh (u := u) (x := x) (k := k) ok4x.real (by norm_num) decay4x.1
  rcases le_total x 0.1 with h1|h1
  · apply offset_near (A := 0.305) (R := 43.871) (by norm_num) (by norm_num)
    · apply hyper_prefix ok4x.real (y := 0.1) (by norm_num) (by norm_num)
        ⟨h.1,h1⟩ (by norm_num)
      have V := P (u := 1.277) (x := 0.1) (k := 1) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      linarith only [V,loss_tenth]
    · apply (ratio_bound ok4x.imag h).trans
      exact mul_le_mul_of_nonneg_right (by norm_num [ratio,im_point,D,b4x,freq]) (loss_nonneg _ _)
    · norm_num
    · norm_num
  rcases le_total x 0.9 with h2|h2
  · apply offset_middle (by norm_num)
    · linarith only [loss_strip (x := x) ⟨by linarith only [h1],h.2⟩]
    apply hyper_prefix ok4x.real (y := 0.9) (by norm_num) (by norm_num)
      ⟨h.1,h2⟩ (by norm_num)
    have V := P (u := 9.01) (x := 0.9) (k := 9) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    linarith only [V,loss_nine]
  apply offset_far (U := 7.6) (by norm_num) (by norm_num)
    (loss_far ⟨by linarith only [h2],h.2⟩)
  · rw [← cos_sub_int_mul_two_pi _ (4:ℤ)]
    apply cos_nonpos_of_pi_div_two_le_of_le
    · norm_num [im_point,b4x,D]
      linarith only [h2,pi_lt_d6]
    · norm_num [im_point,b4x,D]
      linarith only [h.2,pi_gt_d6]
  · have V := P (u := 11.5) (x := 1) (k := 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have L : cosh ((point b4x).re*x) ≤ cosh ((point b4x).re*1) := by
      rw [cosh_le_cosh,abs_of_nonneg (mul_nonneg ok4x.real h.1)]
      exact (mul_le_mul_of_nonneg_left h.2 ok4x.real).trans (le_abs_self _)
    linarith only [L,V]
  · norm_num

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @envelope4x
#print axioms scale_cosh
#print axioms decay4x
#print axioms envelope4x
