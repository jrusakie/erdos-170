module

public import Ruler170.FilterLeakage

/-! Transferencia de precios y momentos desde una escala superior. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




structure Rates (p : Pair) (R : ℝ) : Prop where
  basic : ∑ i, basicFee (size (p i)) (R*firstAbs (p i)) (R^2*secondAbs (p i)) ^ 2 ≤ 0.00922^2
  near : ∑ i, nearFee (size (p i)) (R*firstAbs (p i)) ^ 2 ≤ 0.239
  late : ∑ i, lateFee (size (p i)) (R*firstAbs (p i)) ^ 2 ≤ 0.54

theorem size_nn (f : ℝ → ℝ) : 0 ≤ size f := integral_nonneg (fun _ ↦ abs_nonneg _)
theorem first_nn (f : ℝ → ℝ) : 0 ≤ firstAbs f :=
  integral_nonneg (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
theorem second_nn (f : ℝ → ℝ) : 0 ≤ secondAbs f :=
  integral_nonneg (fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))

variable {r R v D : ℝ} {p : Pair}

theorem Rates.zoom_le (a : Rates p R) (h : 0 < r) (s : r ≤ R) : Prices (zoom r p) := by
  have E i := mul_le_mul_of_nonneg_right s (first_nn (p i))
  have J i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le s 2) (second_nn (p i))
  constructor
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans a.basic
    rw [zoom,stretch_size h,stretch_first h,stretch_second h]
    have := size_nn (p i)
    have := first_nn (p i)
    have := second_nn (p i)
    unfold basicFee
    exact pow_le_pow_left₀ (by positivity) (by linarith only [E i,J i]) _
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans a.near
    rw [zoom,stretch_size h,stretch_first h]
    have := size_nn (p i)
    have := first_nn (p i)
    unfold nearFee
    exact pow_le_pow_left₀ (by positivity) (by linarith only [E i]) _
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans a.late
  rw [zoom,stretch_size h,stretch_first h]
  have := size_nn (p i)
  have := first_nn (p i)
  unfold lateFee
  exact pow_le_pow_left₀ (by positivity) (by linarith only [E i]) _

theorem spread_le {m : ℝ} (h : 0 < r) (d : 0 < D) (e : v = 0.95*(r/D)^2)
    (t : D^2*dispersion p ≤ m*0.95) : dispersion (zoom r p) ≤ m*v := by
  rw [zoom_two h,e]
  exact (le_of_eq (show r^2*dispersion p = (r/D)^2*(D^2*dispersion p) by field_simp)).trans
    ((mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans_eq (by ring))

theorem fourth_le (h : 0 < r) (d : 0 < D) (e : v = 0.95*(r/D)^2)
    (s : r ≤ R) (t : D^2*R^2*fourth p ≤ 0.008*0.95) :
    fourth (zoom r p) ≤ 0.008*v := by
  rw [zoom_four h,e]
  rcases le_total (fourth p) 0 with l|l
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) l).trans (by positivity)
  have U := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le s 2) (sq_nonneg D)) l).trans t
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left U (sq_nonneg (r/D))).trans_eq (by ring))
  exact le_of_eq (by field_simp)


theorem contact_price {C E : ℝ} (h : 0 < r) (d : 0 < D) (e : v = 0.95*(r/D)^2)
    (s : r ≤ R) (a : 0 ≤ C) (b : 0 ≤ E)
    (t : (C*0.95^2 + E*0.95*1.38*D)*R ≤ 0.000041*D^4) :
    C/r^3*v^2 + E/r^2*v*√(2*v) ≤ 0.000041 := by
  have U : √(2*v) ≤ 1.38*(r/D) := by
    apply Real.sqrt_le_iff.mpr
    rw [e]
    exact ⟨by positivity,by linarith only [sq_nonneg (r/D)]⟩
  have V : 0 ≤ v := by rw [e]; positivity
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left U
    (show 0 ≤ E/r^2*v by positivity))) ?_
  have m := (mul_le_mul_of_nonneg_left s
    (show 0 ≤ C*0.95^2+E*0.95*1.38*D by positivity)).trans t
  refine le_trans ?_ ((div_le_iff₀ (by positivity : 0 < D^4)).mpr m)
  rw [e]
  apply le_of_eq
  field_simp

theorem pulse_price {M : ℝ} (h : 0 < r) (d : 0 < D) (e : v = 0.95*(r/D)^2)
    (s : r ≤ R) (a : 0 ≤ M) (l : kernel p 0 0 ≤ M)
    (t : M*0.95^2*R^3 ≤ 8.1e-9*D^4) : kernel p 0 0/r*v^2 ≤ 8.1e-9 := by
  have m := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le s 3)
    (show 0 ≤ M*0.95^2 by positivity)).trans t
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l h.le) (sq_nonneg v)) ?_
  refine le_trans ?_ ((div_le_iff₀ (by positivity : 0 < D^4)).mpr m)
  rw [e]
  apply le_of_eq
  field_simp

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.contact_price
#check @Filtration.pulse_price
#print axioms Filtration.contact_price
#print axioms Filtration.pulse_price
#check @Filtration.Rates.zoom_le
#check @Filtration.spread_le
#check @Filtration.fourth_le
#print axioms Filtration.Rates.zoom_le
#print axioms Filtration.spread_le
#print axioms Filtration.fourth_le
