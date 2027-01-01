module

public import Ruler170.AffineAdjoint

/-!
# The origin value of the recurrence and the second variation
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

variable {B : Source} {u : Front} (t : B.Ready) (d : Domain B u)
include t d

theorem test_p : read (u.r Zero.tilt) u.P = 0 := by
  rw [Front.P,signed_read]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change u.p x * (u.r _).val x = 0
  by_cases a : x ∈ Icc u.b 1
  · rw [recurrence t d x a,mul_zero]
  rw [u.slope.off x a,zero_mul]

theorem normalization : read u.W u.H = 1 := by
  obtain ⟨w,J⟩ := d.stationary
  have P : read (fixed 1) u.P = -1 := by
    rw [Front.P,signed_read]
    simpa only [fixed_val,mul_one] using d.variation.total J
  have R := test_p t d
  rw [Front.r,W,Front.F,Switch.plus,Switch.smul,Switch.zero,read_sub,read_add,
    read_smul,read_right,P] at R
  linarith only [identity t d,R]

theorem origin_value : read (u.r Zero.tilt) Borel.origin = 0 := by
  rw [Front.r,W,Front.F,Switch.plus,Switch.smul,Switch.zero,read_sub,read_add,
    read_smul,read_right,origin_right,reverse_read,rev_eq (even t d),normalization t d,
    at_origin,at_origin,fixed_val,w_zero t d]
  ring

theorem second :
    -form u.W u.π₀ u.π₀ / 2 = -read (positive u) (u.P + corr u.P u.P) := by
  have H := half_diagonal (even t d) (w_zero t d) u.P
  rw [read_right] at H
  have P : read (positive u) u.P = read u.W u.P := restrict_positive (start d) u.slope
  rw [Front.π₀,(form _).map_add,LinearMap.add_apply,form_origin,add,
    (form _ _).map_add,form_symmetric (even t d) u.P Borel.origin,form_origin,at_origin,
    w_zero t d,add,P]
  change -(0 + read u.W u.P + (read u.W u.P + read u.W (corr u.P u.P))) / 2 =
    -(read u.W u.P + read (rising u.W) (corr u.P u.P))
  linarith only [H]

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.origin_value
