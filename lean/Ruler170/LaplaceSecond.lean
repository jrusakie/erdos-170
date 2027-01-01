module

public import Ruler170.LaplaceTrace2

/-!
# The second point and its two admissible alternatives
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open SparseRulers Branches

theorem small_test {b : Gaussian} {T : Trace} (h : Allowed b) (H : T.Valid b)
    {l u R : ℝ} (f : l ≤ exp (-(point b).re) ∧ exp (-(point b).re) ≤ u)
    (t : freq < (point b).im) (w : 1 ≤ (point b).im) (j : ‖point b‖ ≤ 200)
    (x : ((point b).im/freq)^2 ≤ R) (n : ‖numerator (point b) (proxy T)‖ ≤ 1/10^7) :
    ‖center (point b)‖ + radius (point b) ≤
      1/10^6 + (u*R + (1-l)^2 / (2*1.2172)) * 0.002309383578 :=
  add_le_add (small_center h.real (w.trans (Complex.im_le_norm _)) j (proxy_error h H) n)
    (radius_upper h.real t f.1 f.2 x)

theorem limit2 : ‖point b2‖ ≤ (18:ℕ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,re_point,im_point]
  norm_num [D,b2]

theorem size2 : 0.13487 ≤ exp (-(point b2).re) ∧ exp (-(point b2).re) ≤ 0.13488 :=
  proxy_size ok2 (valid ok2 data2_ok) (by norm_num)
    (by rw [proxy_re,proxy_im]; norm_num [data2,Gaussian.unit])
    (by rw [proxy_re,proxy_im]; norm_num [data2,Gaussian.unit])

theorem second_small : ‖center (point b2)‖ + radius (point b2) ≤ 0.00526 := by
  have n := small_test ok2 (valid ok2 data2_ok) size2 (R := 14.59)
    (by norm_num [im_point,b2,D,freq]) (by norm_num [im_point,b2,D])
    (limit2.trans (by norm_num)) (by norm_num [im_point,b2,D,freq])
    (numerator_bound (by rw [proxy_re,proxy_im,re_point,im_point]
                         norm_num [data2,b2,D,Gaussian.unit]))
  exact n.trans (by norm_num)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem second_sum : 0.2918 ≤ ‖P μ (point b2)‖ + ‖Q μ (point b2)‖ := by
  let d : Roof := ⟨0.7344,0.1987,0.49,1.104⟩
  have v : d.Valid (point b2).re := by
    apply roof_of_bounds size2 <;>
      norm_num [d,Roof.intercept,Roof.slope,Roof.level,re_point,b2,D,freq]
  have p := power_floor hf hc (t := (point b2).im) (r := 0.5352)
    (by norm_num [im_point,b2,D,freq]) (by norm_num [im_point,b2,D,freq])
  exact le_trans (by norm_num [d,Roof.fee,Roof.intercept,Roof.slope,Roof.level])
    (sum_lower hf hc v p)

theorem second_alternative (g : 0.0194 ≤ ‖P μ (point b2)‖) :
    0.2724 < ‖P μ (point b2)‖ ∧ ‖Q μ (point b2)‖ < 0.0194 := by
  have k := (product_small hf hc ok2.real ok2.imag).trans second_small
  have u := choose_large (second_sum hf hc) k (q := 0.0194)
    (by norm_num) (by norm_num) g
  exact ⟨by linarith only [u.1],u.2⟩

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @second_alternative
#print axioms second_small
#print axioms second_sum
#print axioms second_alternative
