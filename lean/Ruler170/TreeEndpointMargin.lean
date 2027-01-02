module

public import Ruler170.TreeEndpointChoice

/-!
# A numerical separation of the two orientations

The second real-part bound at the root was certified at a rational
angle close to π. Both component errors are included here.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees.RootArc
open Ruler170.Borel Harmonic SparseRulers Reduction

private theorem tilted {x y : ℝ} (u : x^2+y^2 ≤ 0.5582^2)
    (e : -0.5194 ≤ -cos 3.1415927*x + -sin 3.1415927*y) : -0.519401 ≤ x := by
  have t : |(3.1415927:ℝ)-π| ≤ 0.0000001 := by
    rw [abs_le]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  have a := (abs_cos_sub_cos_le _ _).trans t
  have b := (abs_sin_sub_sin_le _ _).trans t
  rw [cos_pi] at a
  rw [sin_pi,sub_zero] at b
  have s : |x| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [u,sq_nonneg y]
  have r : |y| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [u,sq_nonneg x]
  have i := mul_le_mul a s (abs_nonneg _) (by norm_num)
  have j := mul_le_mul b r (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at i j
  linarith only [i.1,j.1,e]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem im_margin : 0.1734 ≤ |im μ tone| := by
  obtain ⟨Γ,hΓ,H⟩ := Even.root_rows.sound (frame Even.chart hf hc)
    (mem_ae_iff.mpr hf.1) (supported hf) (nil μ (fold μ))
  rw [List.mem_singleton.mp hΓ] at H
  have a := H realRow (by simp [rows])
  have b := H tiltedRow (by simp [rows])
  rw [realRow,down_iff,vector_eval] at a
  rw [tiltedRow,down_iff,vector_eval] at b
  obtain ⟨_,_,u,v⟩ := Turn.bands (k := 9) (by decide)
  rw [show Even.angle 9 = tone by norm_num [Even.angle,tone]] at u v
  obtain ⟨l,h⟩ := roots hf hc tone_pos
  have lo : (0.5476:ℝ)^2 ≤ re μ tone ^ 2 + im μ tone ^ 2 :=
    le_trans (by norm_num [Turn.low,Turn.band]) (u.trans l)
  have hi : re μ tone ^ 2 + im μ tone ^ 2 ≤ 0.5582^2 :=
    (h.trans v).trans (by norm_num [Turn.high,Turn.band])
  have xr : |re μ tone| ≤ 0.519401 := abs_le.mpr ⟨tilted hi b,by linarith only [a]⟩
  have xs := pow_le_pow_left₀ (abs_nonneg _) xr 2
  rw [sq_abs] at xs
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith only [lo,xs]

theorem signed_left (left : LeftMass μ) : 0.1734 ≤ im μ tone := by
  obtain ⟨x,⟨l,u⟩,h⟩ := left_phase hf hc left
  have p : 0 ≤ sin x :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith only [l]) (by linarith only [u,pi_gt_d6])
  have e : 0 ≤ im μ tone := by
    rw [h.2]
    exact mul_nonneg (sqrt_nonneg _) p
  simpa only [abs_of_nonneg e] using im_margin hf hc

theorem signed_right (right : RightMass μ) : im μ tone ≤ -0.1734 := by
  have cut : ((reflect μ).real (Icc 0 1))^2 ≤ 2.43677664 := by
    rw [mass_reflect]
    exact hc
  have t := signed_left (reflect_feasible hf) cut ((exchange μ).mp right)
  rw [(mirrored μ tone).2] at t
  linarith only [t]

theorem signed_iff : LeftMass μ ↔ 0 ≤ im μ tone := by
  refine ⟨fun l ↦ le_trans (by norm_num) (signed_left hf hc l),fun t ↦ ?_⟩
  rcases endpoint hf hc with l|r
  · exact l
  have e : RightMass μ := by
    rw [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num]
    exact r
  linarith only [t,signed_right hf hc e]

end Ruler170.Branches.Trees.RootArc
open Ruler170.Branches.Trees.RootArc
#check @im_margin
#check @signed_iff
#print axioms im_margin
#print axioms signed_left
#print axioms signed_right
#print axioms signed_iff
