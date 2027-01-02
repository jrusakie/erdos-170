module

public import Ruler170.TinyBalance

/-! Margen cuadrático positivo para las dos condiciones en toda la banda interior. -/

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

theorem quadratic_margin (r : ℝ) :
    1.0125 * (1+0.12*r) ≤ (0.3-0.125*r)*3.98 + 0.175*(4.4*r^2) := by
  linarith only [sq_nonneg (1540*r-619)]

theorem inner_sign {L z : ℝ} (h : 358 ≤ L) (u : 0 ≤ z) (d : z ≤ L-40) (b : Bool) :
    0 ≤ balance b L z := by
  have P : 0 < L := by linarith
  have V : z ≤ L := by linarith
  have R := radius_pos z
  have Y : 0 < L^2*radius z := by positivity
  obtain ⟨C,B,A⟩ := bounds_inner P u V
  have T : 0.3-0.125*(z/L) ≤ paySide b (chord L z) := by
    unfold paySide
    split
    · linarith only [B]
    linarith only [C,div_nonneg u P.le]
  have J := mul_le_mul T (core_floor h u d) (by norm_num)
    (show 0 ≤ paySide b (chord L z) by
      linarith only [T,show z/L ≤ 1 from (div_le_iff₀ P).mpr (by simpa using V)])
  have K := mul_le_mul_of_nonneg_left (inside_bill P u V b) Y.le
  let W := ∫ x in Icc (z-L) L, crossWeight z x
  have F : L^2 * radius z * (middle L z*(0.025/L^2)*W) ≤ 1.0125*(1+0.12*(z/L)) := by
    rw [show L^2 * radius z * (middle L z*(0.025/L^2)*W) =
      0.025 * middle L z * (radius z * W) by field_simp]
    have H := mul_le_mul_of_nonneg_left (cross_area (by linarith : z ≤ 2*L))
      (show 0 ≤ 0.025 * middle L z from mul_nonneg (by norm_num) (middle_pos L z).le)
    exact H.trans (by linarith only [A])
  apply nonneg_of_mul_nonneg_right _ Y
  unfold W at F
  linarith only [K,F,J,quadratic_margin (z/L),fund_floor h V]

theorem inner_both {L z : ℝ} (h : 358 ≤ L) (u : 0 ≤ z) (d : z ≤ L-40) :
    0 ≤ kernel (raw L) (tilt L) z ∧ kernel (raw L) (tilt L) z ≤ 1.3*kernel (raw L) 0 z :=
  signs_of_balance u (by linarith) (inner_sign h u d)

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.quadratic_margin
#check @Ruler170.FinitePoly.Tiny.inner_both
#print axioms Ruler170.FinitePoly.Tiny.quadratic_margin
#print axioms Ruler170.FinitePoly.Tiny.inner_both
