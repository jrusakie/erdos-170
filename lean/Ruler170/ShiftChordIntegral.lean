module

public import Ruler170.ShiftChord

/-! Integración exacta del producto de dos cuerdas. -/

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

def charge (a b u v l r : ℝ) :=
  (b-a)*((2*u+v)*l+(u+2*v)*r)/6

theorem mix_integral (u v l r : ℝ) :
    (∫ t in (0:ℝ)..1, mix u v t * mix l r t) = ((2*u+v)*l+(u+2*v)*r)/6 := by
  let f (t : ℝ) := u*l*t + (u*(r-l)+l*(v-u))*t^2/2 + (v-u)*(r-l)*t^3/3
  have E (t : ℝ) : HasDerivAt f (mix u v t * mix l r t) t := by
    have d := hasDerivAt_id' t
    convert (((d.const_mul (u*l)).add
      (((d.pow 2).const_mul (u*(r-l)+l*(v-u))).div_const 2)).add
      (((d.pow 3).const_mul ((v-u)*(r-l))).div_const 3)) using 1
    unfold mix
    norm_num
    ring
  have H : Continuous (fun t ↦ mix u v t * mix l r t) := by unfold mix; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ E z) (H.intervalIntegrable _ _)]
  unfold f
  ring

theorem charge_eq {a b : ℝ} (ab : a < b) (u v l r : ℝ) :
    (∫ x in a..b, mix u v (frac a b x) * mix l r (frac a b x)) = charge a b u v l r := by
  have h := (sub_pos.mpr ab).ne'
  let F (t : ℝ) := mix u v t * mix l r t
  let c := (b-a)⁻¹
  let d := -a/(b-a)
  have L : c*a+d = 0 := by unfold c d; field_simp; ring
  have R : c*b+d = 1 := by unfold c d; field_simp; ring
  have P (x : ℝ) : frac a b x = c*x+d := by unfold frac c d; ring
  have j := intervalIntegral.integral_comp_mul_add (a := a) (b := b) F (inv_ne_zero h) d
  change (∫ x in a..b, F (c*x+d)) = c⁻¹ • (∫ x in c*a+d..c*b+d, F x) at j
  rw [L,R,smul_eq_mul] at j
  simp_rw [P]
  exact j.trans (by unfold F c charge; rw [inv_inv,mix_integral]; ring)

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.mix_integral
#check @Shift.charge_eq
#print axioms Shift.mix_integral
#print axioms Shift.charge_eq
