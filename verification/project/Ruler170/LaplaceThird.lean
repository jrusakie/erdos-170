module

public import Ruler170.LaplaceTrace3

/-! Quantitative estimates for the damped parameter number 3. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open SparseRulers Branches

theorem limit3 : ‖point b3‖ ≤ (24:ℕ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,re_point,im_point]
  norm_num [D,b3]

theorem size3 : 0.09802 ≤ exp (-(point b3).re) ∧ exp (-(point b3).re) ≤ 0.09803 :=
  proxy_size ok3 (valid ok3 data3_ok) (by norm_num)
    (by rw [proxy_re,proxy_im]; norm_num [data3,Gaussian.unit])
    (by rw [proxy_re,proxy_im]; norm_num [data3,Gaussian.unit])

theorem small3 : ‖center (point b3)‖ + radius (point b3) ≤ 0.00696 := by
  have n := small_test ok3 (valid ok3 data3_ok) size3 (R := 27.27)
    (by norm_num [im_point,b3,D,freq]) (by norm_num [im_point,b3,D])
    (limit3.trans (by norm_num)) (by norm_num [im_point,b3,D,freq])
    (numerator_bound (by rw [proxy_re,proxy_im,re_point,im_point]
                         norm_num [data3,b3,D,Gaussian.unit]))
  exact n.trans (by norm_num)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem product3 : ‖P μ (point b3)‖ * ‖Q μ (point b3)‖ ≤ 0.00696 :=
  (product_small hf hc ok3.real ok3.imag).trans small3

theorem third_sum : 0.2146 ≤ ‖P μ (point b3)‖ + ‖Q μ (point b3)‖ := by
  let d : Roof := ⟨0.6261,0.2671,0.66,1.059⟩
  have v : d.Valid (point b3).re := by
    apply roof_of_bounds size3 <;>
      norm_num [d,Roof.intercept,Roof.slope,Roof.level,re_point,b3,D,freq]
  have p := power_floor hf hc (t := (point b3).im) (r := 0.5371)
    (by norm_num [im_point,b3,D,freq]) (by norm_num [im_point,b3,D,freq])
  exact le_trans (by norm_num [d,Roof.fee,Roof.intercept,Roof.slope,Roof.level])
    (sum_lower hf hc v p)

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @product3
#print axioms small3
#print axioms product3
#print axioms third_sum
