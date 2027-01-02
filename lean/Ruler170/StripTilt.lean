module

public import Ruler170.StripVoice

/-! Resto cuadrático de la inclinación con un precio proporcional al segundo momento absoluto. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def quad (z : ℝ) := 1+z+z^2/2

theorem exp_quad {z : ℝ} (h : |z| ≤ 0.11) :
    |exp z-quad z| ≤ 0.02*z^2 := by
  have E := abs_le.mp (Real.exp_bound (h.trans (by norm_num : (0.11:ℝ) ≤ 1))
    (n := 4) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,Even.pow_abs (show Even 4 by decide)] at E
  have P := abs_le.mp h
  have A := mul_le_mul_of_nonneg_right P.1 (sq_nonneg z)
  have B := mul_le_mul_of_nonneg_right P.2 (sq_nonneg z)
  have C := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) h 2) (sq_nonneg z)
  rw [sq_abs] at C
  rw [quad,abs_le]
  constructor <;> linarith only [A,B,C,E.1,E.2,sq_nonneg z]

theorem exp_cost {a t : ℝ} (h : a ∈ Set.Icc (0:ℝ) 0.11) (b : t ∈ Set.Icc (-1:ℝ) 1) :
    |exp (a*t)-quad (a*t)| ≤ 0.00025*t^2 := by
  have e : |a*t| ≤ 0.11 := by
    rw [abs_mul,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_right h.1 (abs_le.mpr b)).trans h.2
  apply (exp_quad e).trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_pow_left₀ h.1 h.2 2]) (sq_nonneg t)

def model (p : Panel) (a x : ℝ) :=
  osc p 0 x + (a:ℂ)*osc p 1 x + ((a:ℂ)^2/2)*osc p 2 x

theorem model_eq (p : Panel) (a x : ℝ) :
    model p a x = ∫ t in Set.Ioc (-1:ℝ) 1, phase x t * ((quad (a*t) * p.P t:ℝ):ℂ) := by
  have J (k : ℕ) : IntegrableOn
      (fun t ↦ phase x t * ((p.P t*t^k:ℝ):ℂ)) (Set.Ioc (-1:ℝ) 1) :=
    Continuous.integrableOn_Icc (by have C := p.P_cont; unfold phase; fun_prop)
      |>.mono_set Set.Ioc_subset_Icc_self
  simp only [model,osc,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  rw [← integral_const_mul,← integral_const_mul,← integral_add (J 0)
     ((J 1).const_mul _),← integral_add (f:=fun t ↦ phase x t * ((p.P t*t^0:ℝ):ℂ) +
         (a:ℂ)*(phase x t * ((p.P t*t^1:ℝ):ℂ))) ((J 0).add ((J 1).const_mul (a:ℂ)))
        ((J 2).const_mul ((a:ℂ)^2/2))]
  apply integral_congr_ae
  filter_upwards with t
  unfold quad
  push_cast
  ring

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.exp_cost
#check @Ruler170.FinitePoly.Strip.model_eq
#print axioms Ruler170.FinitePoly.Strip.exp_cost
#print axioms Ruler170.FinitePoly.Strip.model_eq
