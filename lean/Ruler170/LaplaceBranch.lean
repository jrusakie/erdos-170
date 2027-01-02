module

public import Ruler170.LaplaceSum

/-!
# The two factors cannot both be small

The orientation test only needs to exclude the smaller root.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open SparseRulers Branches

theorem choose_large {x y H R q : ℝ} (h : H ≤ x+y) (r : x*y ≤ R)
    (p : 0 ≤ q) (e : R < q*(H-q)) (l : q ≤ x) : H-q < x ∧ y < q := by
  have a : H-q < x := by
    by_contra! i
    have d := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr i)
    linarith only [e,r,d,mul_le_mul_of_nonneg_left h (p.trans l)]
  refine ⟨a,?_⟩
  by_contra! k
  linarith only [r,e,mul_le_mul_of_nonneg_left k (p.trans l),mul_le_mul_of_nonneg_right a.le p]

theorem roof_of_bounds {d : Roof} {a l u : ℝ}
    (h : l ≤ exp (-a) ∧ exp (-a) ≤ u)
    (s : 0 ≤ d.w ∧ 0 ≤ d.b ∧ 0 ≤ d.k ∧ 0 ≤ d.A ∧ 0 ≤ d.intercept)
    (m : d.b*freq^2 ≤ a^2) (t : d.w^2 ≤ 4*l)
    (e : 1+u-d.A ≤ d.intercept-0.626*d.slope) : d.Valid a := by
  refine ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2,m,?_,by linarith only [e,h.2]⟩
  apply le_of_sq_le_sq _ (by positivity)
  have f : exp (-a/2)^2 = exp (-a) := by
    rw [sq,← exp_add]; congr 1; ring
  rw [mul_pow,f]
  linarith only [t,h.1]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem power_floor {t r : ℝ} (g : freq < t)
    (e : r^2 ≤ -2/t + 0.43677664 - (t/freq)^2*0.002309383578) :
    r^2 ≤ power μ t := by
  have h := freq_pos.trans g
  apply le_trans _ (roots hf hc h).1
  apply le_max_of_le_right
  have w : 1 ≤ (t/freq)^2 := one_le_pow₀ ((one_le_div freq_pos).mpr g.le)
  rw [ratio,ite_eq_right g.not_ge,max_eq_left (sub_nonneg.mpr w),box,ite_eq_right h.ne']
  have v : -2/t ≤ 2*sin t/t :=
    div_le_div_of_nonneg_right (by linarith only [neg_one_le_sin t]) h.le
  linarith only [v,e,mul_le_mul_of_nonneg_left bounds.1.le (sq_nonneg (t/freq))]

theorem first_sum : 0.375 ≤ ‖P μ (point b1)‖ + ‖Q μ (point b1)‖ := by
  let d : Roof := ⟨0.935,0.11445,0.28,1.199⟩
  have f := proxy_size ok1 (valid ok1 data1_ok) (l := 0.2186) (u := 0.2187)
    (by norm_num)
    (by rw [proxy_re,proxy_im]; norm_num [data1,Gaussian.unit])
    (by rw [proxy_re,proxy_im]; norm_num [data1,Gaussian.unit])
  have v : d.Valid (point b1).re := by
    apply roof_of_bounds f <;>
      norm_num [d,Roof.intercept,Roof.slope,Roof.level,re_point,b1,D,freq]
  have p := power_floor hf hc (t := (point b1).im) (r := 0.4887)
    (by norm_num [im_point,b1,D,freq]) (by norm_num [im_point,b1,D,freq])
  exact le_trans (by norm_num [d,Roof.fee,Roof.intercept,Roof.slope,Roof.level])
    (sum_lower hf hc v p)

theorem first_split (hL : LeftMass μ) :
    0.3653 < ‖P μ (point b1)‖ ∧ ‖Q μ (point b1)‖ < 0.0097 := by
  have u := choose_large (first_sum hf hc) (first_product hf hc) (q := 0.0097)
    (by norm_num) (by norm_num) (le_trans (by norm_num) (first_separation hf hc hL))
  exact ⟨by linarith only [u.1],u.2⟩

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @first_split
#print axioms choose_large
#print axioms power_floor
#print axioms first_sum
#print axioms first_split
