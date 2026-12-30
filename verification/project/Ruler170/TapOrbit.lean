module

public import Ruler170.TapSeed

/-! Recurrencia por redondeo euclídeo y estimación uniforme de la órbita. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def orbit (q : ℤ) : ℕ → ℤ
  | 0 => scale
  | n+1 => q*orbit q n / scale

variable {q : ℤ} {x : ℝ} {n : ℕ}

theorem Seed.iterate (a : Seed q x) (m : ℕ) :
    |(orbit q m:ℝ) - scale * exp (m*x)| ≤ 101*m*exp (m*0.0014) := by
  induction m with
  | zero => simp [orbit]
  | succ m ih =>
    have S := scale_pos
    have H := floor_mul S q (orbit q m)
    have E : |(q:ℝ)/scale * ((orbit q m:ℝ) - scale * exp (m*x))| ≤
        exp 0.0014 * (101*m*exp (m*0.0014)) := by
      rw [abs_mul,abs_of_nonneg (div_nonneg a.pos S.le)]
      exact mul_le_mul a.upper ih (abs_nonneg _) (exp_pos _).le
    have F : |((q:ℝ)-scale * exp x)*exp (m*x)| ≤ 100 * exp (m*0.0014) := by
      rw [abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul a.accurate
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left a.step (Nat.cast_nonneg _)))
        (exp_pos _).le (by norm_num)
    have T : (q:ℝ) /scale * ((scale:ℝ) * exp (m*x)) = q*exp (m*x) := by
      rw [← mul_assoc,div_mul_cancel₀ _ S.ne']
    rw [mul_sub,T] at E
    have P := one_le_exp_iff.mpr (show (0:ℝ) ≤ 0.0014 by norm_num)
    have R := one_le_exp_iff.mpr (show 0 ≤ (m:ℝ)*0.0014 by positivity)
    have G := mul_le_mul_of_nonneg_right P (exp_pos ((m:ℝ)*0.0014)).le
    rw [orbit,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,exp_add,exp_add,abs_le]
    constructor <;> linarith only [abs_le.mp H,abs_le.mp E,abs_le.mp F,G,R]

theorem Seed.finite (a : Seed q x) (h : n < 2831) :
    |(orbit q n:ℝ) - scale * exp (n*x)| ≤ 100000000 := by
  have C : (n:ℝ) ≤ 2830 := by exact_mod_cast (show n ≤ 2830 by omega)
  have E : exp 4 ≤ 81 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 4).trans (by norm_num)
  have F : exp (n*0.0014) ≤ 81 :=
    (exp_le_exp.mpr (by linarith only [C])).trans E
  exact (a.iterate n).trans ((mul_le_mul (mul_le_mul_of_nonneg_left C
    (by norm_num : (0:ℝ) ≤ 101)) F (exp_pos _).le (by norm_num)).trans (by norm_num))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.Seed.iterate
#check @Cubic.Seed.finite
#print axioms Cubic.Seed.iterate
#print axioms Cubic.Seed.finite
