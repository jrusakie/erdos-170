module

public import Ruler170.ShiftPrice

/-! Tarifa de la primera carga hasta varianza 10⁻⁷. -/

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

theorem compare {v : ℝ} (n : 0 ≤ v) (h : v ≤ 0.0000001) :
    46000*v^2 + 1.2*√(2*v)*v ≤ (Price.ell v)^2 := by
  rw [Price.ell,show 46000*v^2 + 1.2*√(2*v)*v = (46000*v+1.2*√(2*v))*v by ring]
  split_ifs with a
  · rw [mul_pow,sq_sqrt n]
    apply mul_le_mul_of_nonneg_right _ n
    unfold Assembly.cut at a
    have e : √(2*v) ≤ 0.000004 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [a]⟩
    linarith only [a,e]
  rw [mul_pow,sq_sqrt n]
  apply mul_le_mul_of_nonneg_right _ n
  have e : √(2*v) ≤ 0.00045 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h]⟩
  linarith only [h,e]

theorem small {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (h : u.V ≤ 0.0000001) {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loL u.hiL) ≤ (Price.ell u.V)^2 :=
  (price d p ev L).trans (compare (Gap.law_pos d) h)

theorem charges {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (h : u.V ≤ 0.0000001) {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k) :
    u.Charges p (Price.ell u.V) 0.095 30 :=
  Wide.charges d (h.trans (by norm_num)) p ev L (small d h p ev L)

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.compare
#check @Shift.small
#check @Shift.charges
#print axioms Shift.compare
#print axioms Shift.small
#print axioms Shift.charges
