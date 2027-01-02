module

public import Ruler170.PriceForce

/-! Pasos de integración sobre cajas y caja intermedia de la variación. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem slope_middle : slope.check (35*10^43) (85*10^43) ⟨-3999000,3999000⟩ 4 = true := by
  decide +kernel

theorem br11600 : Bracket 1.16 103.54 103.56 0.00965 0.00967 := by
  constructor
  · rw [show (4:ℝ)*1.16 = 4*0.16 + 4*1 by norm_num,exp_add]
    exact ⟨le_trans (by norm_num)
      (mul_le_mul br1600.up.1 br10000.up.1 (by norm_num) (exp_pos _).le),
      (mul_le_mul br1600.up.2 br10000.up.2 (exp_pos _).le (by norm_num)).trans (by norm_num)⟩
  rw [show (-4:ℝ)*1.16 = -4*0.16 + -4*1 by norm_num,exp_add]
  exact ⟨le_trans (by norm_num)
    (mul_le_mul br1600.down.1 br10000.down.1 (by norm_num) (exp_pos _).le),
    (mul_le_mul br1600.down.2 br10000.down.2 (exp_pos _).le (by norm_num)).trans (by norm_num)⟩

variable {f : Test} {a b c l h r s L H R S : ℝ}

theorem decay (X : Bracket a l h r s) (Y : Bracket b L H R S)
    (e : a ≤ b) (C : Boxed f a b c) :
    4 * (flux f (-4) b - flux f (-4) a) ≤ c^2*(s-R) := by
  linarith only [flux_inc (k := -4) (by norm_num) e C,
    mul_le_mul_of_nonneg_left X.down.2 (sq_nonneg c),
    mul_le_mul_of_nonneg_left Y.down.1 (sq_nonneg c)]

theorem growth (X : Bracket a l h r s) (Y : Bracket b L H R S)
    (e : a ≤ b) (C : Boxed f a b c) :
    4 * (flux f 4 b - flux f 4 a) ≤ c^2*(H-l) := by
  linarith only [flux_inc (k := 4) (by norm_num) e C,
    mul_le_mul_of_nonneg_left X.up.1 (sq_nonneg c),
    mul_le_mul_of_nonneg_left Y.up.2 (sq_nonneg c)]

theorem stopped (f : Test) (w : ℝ) (e : a ≤ b)
    (C : ∀ x ∈ Ioc a b, f.val x = 0) : flux f w b = flux f w a := by
  rw [← sub_eq_zero,flux_sub,intervalIntegral.integral_of_le e]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  simp [C x hx]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.slope_middle
#check @Wide.br11600
#check @Wide.decay
#check @Wide.growth
#check @Wide.stopped
#print axioms Wide.slope_middle
#print axioms Wide.br11600
#print axioms Wide.decay
#print axioms Wide.growth
#print axioms Wide.stopped
