module

public import Ruler170.TinyTilt

/-! Pérdida fuera de banda del primer factor tras el corte y la inclinación. -/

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

variable {L t : ℝ} 

theorem cover_point (p : 0 < L) (x : ℝ) :
    |tilted (rate L) (slice L f) x - trial L x| ≤ major L x := by
  rw [tilted,trial,major]
  by_cases k : x ∈ Icc (-L) L
  · rw [slice_in k,slice_in k,sub_self,add_zero,
      show exp (rate L*x)*f x-(f x+rate L*(x*f x)) = (exp (rate L*x)-1-rate L*x)*f x by ring,
      abs_mul]
    exact (mul_le_mul_of_nonneg_right (exp_error (on_cut p k)) (abs_nonneg _)).trans_eq (by ring)
  rw [slice_out k,slice_out k,sub_zero,mul_zero,zero_sub,abs_neg]
  refine (abs_add_le _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [coverAbs,abs_mul,abs_mul,abs_of_pos (rate_pos p),mul_comm |x|]

variable (h : 358 ≤ L)
include h

theorem cover_price : (∫ x, major L x) ≤ 0.21/L^2 := by
  have P : 0 < L := by linarith
  have I : Integrable (slice L (coverAbs L)) := (coverAbs_int L).indicator measurableSet_Icc
  have J := coverAbs_int L
  have B : (∫ x in Ioi L, coverAbs L x) ≤ 2.14/L^3 + rate L*(3.2/L^2) := by
    unfold coverAbs
    rw [integral_add f_int.abs.integrableOn (first_int.integrableOn.const_mul _),integral_const_mul]
    exact add_le_add (mass_tail (by linarith)) (mul_le_mul_of_nonneg_left
      (first_tail (by linarith)) (rate_pos P).le)
  unfold major
  rw [integral_add (f:=fun x ↦ 0.52 * rate L^2 * (|f x| * x^2))
    (g:=fun x ↦ coverAbs L x - slice L (coverAbs L) x)
    (second_int.const_mul _) (J.sub I),integral_const_mul,integral_sub J I,slice_area,
    even_area P.le J (coverAbs_even L)]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left second_cap (by positivity))
    (show (∫ x, coverAbs L x) - ((∫ x, coverAbs L x) - 2*(∫ x in Ioi L, coverAbs L x)) ≤
      2*(2.14/L^3 + rate L*(3.2/L^2)) by linarith only [B])) ?_
  unfold rate
  field_simp
  linarith

theorem first_wave (u : 1 < t) :
    ‖Filtration.wave (tilted (rate L) (slice L f)) t‖ ≤ 0.21/L^2 := by
  have H := wave_gap (tilted_int f_cont (rate L) L) (trial_int L)
    (major_int L) (cover_point (by linarith)) t
  rw [trial_zero L u,sub_zero] at H
  exact H.trans (cover_price h)

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.cover_price
#check @Ruler170.FinitePoly.Tiny.first_wave
#print axioms Ruler170.FinitePoly.Tiny.cover_price
#print axioms Ruler170.FinitePoly.Tiny.first_wave
