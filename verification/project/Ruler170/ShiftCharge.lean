module

public import Ruler170.ShiftBands

/-! Cobro de la traslación para toda ley de la fuente y unión de las dos franjas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem moderate (a : (1e-7:ℝ) ≤ u.V) (h : u.V ≤ 0.00001622)
    {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loL u.hiL) ≤ (0.0743 * √u.V)^2 := by
  obtain ⟨l,r⟩ := begin_bound d
  apply (Wide.pair_bound (α := 8/7) (γ := 8) p (by linarith only [l]) ev
    (by norm_num) (by norm_num) (by norm_num) L u.loL u.hiL).trans
  have n := Gap.law_pos d
  have m : √(2*u.V) ≤ 0.0057 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h]⟩
  have E := low_cost d a
  unfold peak at E
  rw [mul_pow,sq_sqrt n]
  linarith only [Wide.left_price r u.loL,Wide.right_price l u.hiL,E,high_cost d a,
    mul_le_mul_of_nonneg_right h n,mul_le_mul_of_nonneg_right m n,n]

theorem ell (h : u.V ≤ 0.00001622)
    {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loL u.hiL) ≤ (Price.ell u.V)^2 := by
  rcases le_or_gt u.V 0.0000001 with v|v
  · exact small d v p ev L
  have g : ¬ u.V ≤ Assembly.cut 20000 := by
    unfold Assembly.cut
    linarith only [v]
  rw [Price.ell,ite_eq_right g]
  exact (moderate d v.le h p ev L).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)) 2)

theorem all_charges (h : u.V ≤ 0.00001622)
    {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k) :
    u.Charges p (Price.ell u.V) 0.095 30 :=
  Wide.charges d h p ev L (ell d h p ev L)

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.moderate
#check @Shift.ell
#check @Shift.all_charges
#print axioms Shift.moderate
#print axioms Shift.ell
#print axioms Shift.all_charges
