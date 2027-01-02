module

public import Ruler170.TinyCross

/-! Cuerdas y diferencia hiperbólica centrada de la inclinación. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

theorem exp_22 : exp (0.22:ℝ) ≤ 1.25 := by
  have E := (abs_le.mp (Real.exp_bound (by norm_num : |(0.22:ℝ)| ≤ 1)
    (n:=4) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at E
  linarith only [E]

theorem exp_16 : exp (0.16:ℝ) ≤ 1.18 := by
  have E := (abs_le.mp (Real.exp_bound (by norm_num : |(0.16:ℝ)| ≤ 1)
    (n:=4) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at E
  linarith only [E]

theorem exp_11 : exp (0.11:ℝ) ≤ 1.12 := by
  have E := (abs_le.mp (exp_quad (by norm_num : |(0.11:ℝ)| ≤ 0.11))).2
  unfold Strip.quad at E
  linarith only [E]

theorem cosh_bound {x : ℝ} (a : |x| ≤ 0.13) : cosh x ≤ 1.01 := by
  have K := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (abs_nonneg x))
    (tanh_form (abs_nonneg x)) 2
  rw [← abs_sinh,sq_abs,cosh_abs,mul_pow] at K
  have V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) a 2)
    (sq_nonneg (cosh x))
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [K,V,cosh_sq x]

theorem sinh_bound {x : ℝ} (a : |x| ≤ 0.13) : |sinh x| ≤ |x| * 1.01 := by
  rw [abs_sinh]
  have K := tanh_form (abs_nonneg x)
  rw [cosh_abs] at K
  exact K.trans (mul_le_mul_of_nonneg_left (cosh_bound a) (abs_nonneg _))

theorem exp_line {r c t : ℝ} (h : r ∈ Icc (0:ℝ) 1) (b : exp t ≤ 1+c) :
    exp (t*r) ≤ 1+c*r := by
  have E := convexOn_exp.2 (mem_univ t) (mem_univ (0:ℝ)) h.1 (sub_nonneg.mpr h.2) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,exp_zero,mul_zero,add_zero,mul_comm r t] at E
  exact E.trans ((add_le_add (mul_le_mul_of_nonneg_left b h.1) le_rfl).trans_eq (by ring))

theorem avg_eq (a z x : ℝ) :
    avg a z x = exp (a*z/2)*cosh (a*(x-z/2)) := by
  rw [avg,cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add]
  congr 3 <;> ring

theorem avg_drop (a z x : ℝ) :
    (1+exp (a*z))/2 - avg a z x =
      2*exp (a*z/2)*sinh (a*x/2)*sinh (a*(z-x)/2) := by
  rw [avg_eq,show a*(x-z/2) = a*x/2 - a*(z-x)/2 by ring,cosh_sub]
  have E := avg_eq a z 0
  rw [avg,mul_zero,exp_zero,sub_zero,zero_sub,mul_neg,cosh_neg,← mul_div_assoc,
    show a*z/2 = a*x/2 + a*(z-x)/2 by ring,cosh_add] at E
  rw [E,show a*x/2 + a*(z-x)/2 = a*z/2 by ring]
  ring

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.sinh_bound
#check @Ruler170.FinitePoly.Tiny.exp_line
#check @Ruler170.FinitePoly.Tiny.avg_eq
#check @Ruler170.FinitePoly.Tiny.avg_drop
#print axioms Ruler170.FinitePoly.Tiny.sinh_bound
#print axioms Ruler170.FinitePoly.Tiny.exp_line
#print axioms Ruler170.FinitePoly.Tiny.avg_eq
#print axioms Ruler170.FinitePoly.Tiny.avg_drop
