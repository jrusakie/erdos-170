module

public import Ruler170.TinyCore

/-! Minoraciones interiores después del corte y aportación del factor uniforme. -/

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

variable {L z : ℝ}

theorem level_sq (p : 0 < L) : level L ^ 2 * L^4 = 0.0125 := by
  rw [level,div_pow]
  field_simp
  linarith only [floor_sq p]

theorem fund_scale (p : 0 < L) (z : ℝ) :
    L^4 * fund L z = 0.0125*(2*L-z) := by
  rw [fund,← mul_assoc,mul_comm (L^4),level_sq p]

theorem radius_le (h : 358 ≤ L) (u : 0 ≤ z) (v : z ≤ L) :
    radius z ≤ L^2 :=
  max_le (by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 2])
    (pow_le_pow_left₀ u v 2)

theorem core_floor (h : 358 ≤ L) (u : 0 ≤ z) (d : z ≤ L-40) :
    3.98 ≤ L^2 * radius z * core L z := by
  have P : 0 < L := by linarith
  have m := radius_pos z
  have v : z ≤ L := by linarith
  have g : 4 ≤ squareQ.image z * radius z * max (358^2) (z^2) := f_floor u
  have V := max_le (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 2) (pow_le_pow_left₀ u v 2)
  have A : 0 ≤ squareQ.image z * radius z :=
    nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ) ≤ 4).trans g) (by positivity)
  have B := g.trans (mul_le_mul_of_nonneg_left V A)
  have C := mul_le_mul_of_nonneg_left (core_error h d) (show 0 ≤ L^2*radius z by positivity)
  have K : L^2 * radius z * (0.015/L^4) ≤ 0.015 := by
    field_simp
    linarith only [radius_le h u v]
  linarith only [B,C,K]

theorem fund_floor (h : 358 ≤ L) (v : z ≤ L) :
    4.4*(z/L)^2 ≤ L^2 * radius z * fund L z := by
  have p : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  rw [show L^2*(4.4*(z/L)^2) = 4.4*z^2 by field_simp,
    show L^2*(L^2*radius z * fund L z) = radius z * (L^4*fund L z) by ring,fund_scale p]
  rw [mul_comm (radius z)]
  exact mul_le_mul (by linarith : 4.4 ≤ 0.0125*(2*L-z)) (le_max_right 40 (z^2))
    (sq_nonneg _) (by linarith)

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.core_floor
#check @Ruler170.FinitePoly.Tiny.fund_floor
#print axioms Ruler170.FinitePoly.Tiny.core_floor
#print axioms Ruler170.FinitePoly.Tiny.fund_floor
