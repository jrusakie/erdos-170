module

public import Ruler170.ShiftIdentity

/-! Intersección exacta de dos franjas cerradas y coste de un salto. -/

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

open Wide.Kink

def slab (r z : ℝ) := strip (r-z) r 1

def overlap (a r z : ℝ) := strip (max (a-z) (r-z)) (min a r) 1

theorem slab_nonneg (a z y : ℝ) : 0 ≤ slab a z y := strip_pos zero_le_one _

theorem slab_one {a z y : ℝ} (l : y ≤ a) (r : a ≤ y+z) : slab a z y = 1 :=
  indicator_of_mem (show y ∈ Icc (a-z) a from ⟨by linarith only [r],l⟩) (fun _ ↦ (1:ℝ))

theorem overlap_eq (a r z y : ℝ) : overlap a r z y = slab a z y * slab r z y := by
  simp only [overlap,slab,strip,indicator,mem_Icc,max_le_iff,le_min_iff]
  split_ifs <;> first | norm_num; done | tauto

theorem overlap_eval (a x : ℝ) {z : ℝ} (p : 0 ≤ z) :
    (∫ y, overlap a (1-x) z y) = tent (1-a) z x := by
  rw [overlap,strip,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,
    volume_real_Icc,tent,abs_of_nonneg p]
  congr 1
  rcases le_total a (1-x) with h|h
  · rw [min_eq_left h,max_eq_right (sub_le_sub h (le_refl z)),
      abs_of_nonpos (show x-(1-a) ≤ 0 by linarith only [h])]
    ring
  rw [min_eq_right h,max_eq_left (sub_le_sub h (le_refl z)),
    abs_of_nonneg (show 0 ≤ x-(1-a) by linarith only [h])]
  ring

def stripeCost (a x z y : ℝ) := 8.2*z * slab a z y + 1.6 * overlap a (1-x) z y

theorem stripe_int (a x z : ℝ) : Integrable (stripeCost a x z) :=
  ((strip_int _ _ _).const_mul _).add ((strip_int _ _ _).const_mul _)

theorem stripe_eval (a x : ℝ) {z : ℝ} (p : 0 ≤ z) :
    (∫ y, stripeCost a x z y) = 8.2*z^2 + 1.6*tent (1-a) z x := by
  unfold stripeCost
  have j : Integrable (slab a z) := strip_int ..
  have k : Integrable (overlap a (1-x) z) := strip_int ..
  rw [integral_add (j.const_mul _) (k.const_mul _),
    integral_const_mul,integral_const_mul,overlap_eval a x p,slab,
    strip_eval (sub_le_self _ p)]
  ring

theorem stripe_nonneg (a x y : ℝ) {z : ℝ} (p : 0 ≤ z) : 0 ≤ stripeCost a x z y :=
  add_nonneg (mul_nonneg (by positivity) (slab_nonneg ..))
    (mul_nonneg (by norm_num) (strip_pos zero_le_one _))

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.overlap_eq
#check @Shift.overlap_eval
#check @Shift.stripe_eval
#print axioms Shift.overlap_eq
#print axioms Shift.overlap_eval
#print axioms Shift.stripe_eval
