module

public import Ruler170.LanesTests
public import Ruler170.ExactOutput

/-!
# Remaining inequalities for the fixed profiles

No matrix, oscillation, normalization, support or window assumptions.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

structure Residuals : Prop where
  first : ∀ t ∈ Icc b₀ 1, |a₀*seed.val t + phi seed.val t - 1| ≤ 2.225e-44
  transpose : ∀ t ∈ Icc b₀ 1, |adj a₀ seed.val dual.val t - 1| ≤ 1e-32
  tangent : ∀ t ∈ Icc b₀ 1, |linear a₀ seed.val slope.val t + seed.val t| ≤ 2.63e-43
  edge : ∀ t ∈ axis, corr dual.val seed.val t ≤ 0.899
  left_h : ∀ t ∈ Ico 0.160103 b₀, |phi seed.val t - 1| ≤ 0.000181
  left_v : ∀ t ∈ Ico 0.160103 b₀, |a₀*dual.val b₀ + symm dual.val seed.val t - 1| ≤ 0.00012
  left_p : ∀ t ∈ Ico 0.160103 b₀, |a₀*slope.val b₀ +
    corr seed.val slope.val t + corr slope.val seed.val t| ≤ 0.00084
  before : ∀ t ∈ Ico (b₀-0.000001) b₀, |phi seed.val t-1| ≤ 0.000002
  weight : 2.301 ≤ -Ruler170.Stationary.form dual.val slope.val

theorem h_mass : |mass a₀ seed.val - centre| ≤ 2e-45 := by
  rw [← initial]
  simpa only [Rat.cast_abs,Rat.cast_sub,cast_mass,Rat.cast_ofScientific] using
    (Rat.cast_le (K := ℝ)).mpr Short.bound

theorem Residuals.narrow (z : Residuals) : Series.Narrow seed.val dual.val slope.val := by
  have P : Tangent seed.val slope.val :=
    ⟨p_piece,fun x ↦ (p_range x).trans (by norm_num),p_budget,z.tangent,p_area⟩
  exact ⟨⟨Ruler170.Lanes.tests,h_piece,v_piece,P,h_node,h_near,h_window,h_mass,
    z.first,z.transpose,fun x p ↦ (v_range x p).1,v_height,z.edge,p_range,p_origin,p_near,
    z.left_h,z.left_v,z.left_p,z.weight⟩,h_tip,z.before⟩

end Ruler170.Enclose
#print axioms Ruler170.Enclose.Residuals.narrow
