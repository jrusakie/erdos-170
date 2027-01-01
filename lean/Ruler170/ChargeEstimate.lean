module

public import Ruler170.ChargeRows

/-!
# The two-level weight controls charge on the actual signal support

The four estimates are for the directed row. The passage to the quadratic
form, including the factor of two, is the one in ChargeIntegral.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral.Schur

theorem decay_pos (t : ℝ) : 0 < decay t := exp_pos _

theorem reciprocal (t : ℝ) : decay (-t) * decay t = 1 := by
  rw [← decay_add,neg_add_cancel,decay,mul_zero,exp_zero]

theorem threshold_upper : decay 0.16 < 0.7262 := by
  have H := (abs_le.mp (Real.exp_bound (x := -2*0.16) (by norm_num)
    (n := 6) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial,decay] at H ⊢
  linarith only [H]

theorem large_lower : 0.3867 < decay 0.475 := by
  have H := (abs_le.mp (Real.exp_bound (x := -2*0.475) (by norm_num)
    (n := 9) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial,decay] at H ⊢
  linarith only [H]

theorem small_range : 0.6065 < decay 0.25 ∧ decay 0.25 < 0.6066 := by
  have H := abs_le.mp (Real.exp_bound (x := -2*0.25) (by norm_num)
    (n := 7) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,decay] at H ⊢
  constructor <;> linarith only [H.1,H.2]

theorem inverse_range : 1.648 < decay (-0.25) ∧ decay (-0.25) < 1.649 := by
  constructor
  · apply (mul_lt_mul_iff_left₀ (decay_pos 0.25)).mp
    rw [reciprocal]
    linarith only [small_range.2]
  apply (mul_lt_mul_iff_left₀ (decay_pos 0.25)).mp
  rw [reciprocal]
  linarith only [small_range.1]

theorem center_row (u : ℝ) (hu : u ∈ Icc (0:ℝ) 0.09) :
    total u ≤ 0.3164 * (9/8) := by
  have e : 2 ≤ decay u + decay (-u) := by
    apply le_of_sq_le_sq _ (add_nonneg (decay_pos _).le (decay_pos _).le)
    linarith only [sq_nonneg (decay u - decay (-u)),reciprocal u]
  have L := pair_inner (r := 0.475) hu.1 (by linarith only [hu.2])
  have R := pair_inner (r := 0.25) hu.1 (by linarith only [hu.2])
  unfold total
  linarith only [L,R,threshold_upper,large_lower,small_range.1,
    mul_le_mul_of_nonneg_left e (decay_pos 0.475).le,
    mul_le_mul_of_nonneg_left e (decay_pos 0.25).le]

/-- Both sides of the discontinuity of the weight use this same numerator. -/
theorem middle_row {u : ℝ} (l : 0.09 ≤ u) (h : u ≤ 0.315) :
    2 * total u ≤ 17/8 * 0.7262 -
      (0.3867 * decay (-u) + (0.3867+0.6065/8) * decay u) := by
  have L := pair_inner (r := 0.475) (u := u) (by linarith) (by linarith)
  have R := pair_middle (r := 0.25) (u := u) (by norm_num) (by linarith) (by linarith)
  unfold total
  linarith only [L,R,threshold_upper,
    mul_le_mul_of_nonneg_right large_lower.le (decay_pos (-u)).le,
    mul_le_mul_of_nonneg_right large_lower.le (decay_pos u).le,
    mul_le_mul_of_nonneg_right small_range.1.le (decay_pos u).le]

theorem inner_row (u : ℝ) (hu : u ∈ Icc (0.09:ℝ) 0.25) :
    total u ≤ 0.3164 * (9/8) := by
  have e : 2 * 0.422 ≤ 0.3867 * decay (-u) + (0.3867+0.6065/8) * decay u := by
    have X := decay_pos (-u)
    have Y := decay_pos u
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [reciprocal u,
      sq_nonneg (0.3867 * decay (-u) - (0.3867+0.6065/8) * decay u)]
  linarith only [middle_row hu.1 (by linarith only [hu.2]),e]

/-- For X ≥ t, multiply the difference of the two prices by tX.
The resulting product is (X - t) (0.3867 t X - (0.3867 + 0.6065/8)). -/
private theorem price_lower {X Y : ℝ} (h : 1.648 ≤ X) (p : 0 ≤ Y) (e : X * Y = 1) :
    0.3867 * 1.648 + (0.3867+0.6065/8)/1.648 ≤ 0.3867 * X + (0.3867+0.6065/8) * Y := by
  have q : 0 ≤ 0.3867 * 1.648 * X - (0.3867+0.6065/8) := by linarith only [h]
  have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) q) p
  have f : X * (X*Y) = X := by rw [e,mul_one]
  linarith only [m,e,f]

theorem outer_row (u : ℝ) (hu : u ∈ Icc (0.25:ℝ) 0.315) :
    total u ≤ 0.3164 := by
  have h : 1.648 ≤ decay (-u) :=
    inverse_range.1.le.trans (decay_anti (neg_le_neg hu.1))
  have e := price_lower h (decay_pos u).le (reciprocal u)
  linarith only [middle_row (by linarith only [hu.1]) hu.2,e]

theorem edge_row (u : ℝ) (hu : u ∈ Icc (0.315:ℝ) 0.475) :
    total u ≤ 0.3164 := by
  have L := pair_middle (r := 0.475) (u := u) (by norm_num)
    (by linarith only [hu.1]) (by linarith only [hu.2])
  have R := pair_edge (r := 0.25) (u := u) (by norm_num) (by linarith only [hu.1])
  have e : 0.3867 ≤ decay u := large_lower.le.trans (decay_anti hu.2)
  unfold total
  linarith only [L,R,e,threshold_upper,
    mul_le_mul_of_nonneg_right large_lower.le (decay_pos u).le,
    mul_le_mul_of_nonneg_right inverse_range.2.le (decay_pos u).le,
    mul_le_mul_of_nonneg_right small_range.1.le (decay_pos u).le]

theorem rows : RowBound := rows_of_cases center_row inner_row outer_row edge_row

theorem charge_bound : ChargeBound := charge_of_rows rows

end Ruler170.Spectral.Schur

namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares
open Ruler170.Wirtinger.Trace (Plan Sign Second)

theorem parts_of_two_signs (P : Plan) (signs : ∀ r ∈ Second, Sign (P.sign 0.6219 r))
    {k : Tilt} (p : Profiles k) (s : Setting) (w : Corners s) (A : Axes)
    (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a) (b : 0.16 ≤ s.b)
    (ok : p.Admissible s.V) (e : ResidualTests s.b s.h s.p)
    (direct : (s.tests d k w).Direct (s.energy k))
    (cmp : (recipe s w A).LowComparison P.grid) :
    (s.tests d k w).Parts (s.energy k) (p.horizontal A s) (p.vertical A s) :=
  parts_of_signs P signs Schur.charge_bound p s w A d l b ok e direct cmp

end Ruler170.Forms

#check @Ruler170.Spectral.Schur.rows
#print Ruler170.Spectral.ChargeBound
#check @Ruler170.Spectral.Schur.charge_bound
#check @Ruler170.Forms.parts_of_two_signs
#print axioms Ruler170.Spectral.Schur.threshold_upper
#print axioms Ruler170.Spectral.Schur.large_lower
#print axioms Ruler170.Spectral.Schur.small_range
#print axioms Ruler170.Spectral.Schur.inverse_range
#print axioms Ruler170.Spectral.Schur.center_row
#print axioms Ruler170.Spectral.Schur.inner_row
#print axioms Ruler170.Spectral.Schur.outer_row
#print axioms Ruler170.Spectral.Schur.edge_row
#print axioms Ruler170.Spectral.Schur.rows
#print axioms Ruler170.Spectral.Schur.charge_bound
#print axioms Ruler170.Forms.parts_of_two_signs
