module

public import Ruler170.SpillTrim

/-! Coste del recorte de la ventana para un desplazamiento fijo de cualquier signo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Ruler170.Stationary.Solution

theorem ref_piece (u : Front) : Stationary.Piece u.b u.shape.val :=
  u.primal.add (u.slope.smul u.β)

theorem ref_signed (u : Front) : signed u.shape.val (ref_piece u).integrable = u.ref :=
  (signed_add u.primal.integrable (u.slope.integrable.const_mul u.β)).trans
    (congrArg (u.H + ·) (signed_smul u.slope.integrable u.β))

theorem trim_read (u : Front) (t z : ℝ) :
    (Borel.slice u.ref (trim u t)).val z = ∫ y, u.shape.val y * (trim u t).val (y-z) := by
  rw [← left_read,← ref_signed,signed_read]
  rfl

theorem trim_zero (u : Front) (t : ℝ) {z : ℝ} (l : z ≤ 0) :
    (Borel.slice u.ref (trim u t)).val z = 0 := by
  rw [trim_read]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change u.shape.val y * (trim u t).val (y-z) = 0
  by_cases h : y ∈ Icc u.b 1
  · rw [trim_off t (fun j ↦ by linarith only [h.1,j.2,l]),mul_zero]
  rw [(ref_piece u).off _ h,zero_mul]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem shape_line {y : ℝ} (h : y ∈ Icc u.b 1) :
    u.shape.val y ≤ 8.2*(y-u.b)+0.033 := by
  obtain ⟨w,S⟩ := d.stationary
  have L := (abs_le.mp (S.h_step le_rfl h.1 h.2)).2
  rw [S.1.boundary,sub_zero] at L
  have r := mul_le_mul (beta_cap d) (S.p_top d.variation y) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at r
  change u.h y + u.β*u.p y ≤ _
  linarith only [L,(abs_le.mp r).2]

theorem trim_cost {t : ℝ} (ht : t ∈ Icc u.b 0.30) {z : ℝ} (l : 0 ≤ z) :
    (Borel.slice u.ref (trim u t)).val z ≤ z*((8.2*z+0.033)*0.70) := by
  have K : 0 ≤ (8.2*z+0.033)*0.70 := by positivity
  rw [trim_read,← show (u.b+z-u.b)*((8.2*z+0.033)*0.70) =
      z*((8.2*z+0.033)*0.70) by ring,← strip_eval (le_add_of_nonneg_right l)]
  refine integral_mono (Borel.product (ref_piece u).integrable (shift z (trim u t))) (strip_int ..) ?_
  intro y
  change u.shape.val y * (trim u t).val (y-z) ≤ _
  by_cases i : y ∈ Icc u.b 1
  · by_cases j : y-z ∈ Ico (u.b-0.11) u.b
    · have R : y ∈ Icc u.b (u.b+z) := ⟨i.1,by linarith only [j.2]⟩
      have W := trim_range d ht (y-z)
      rw [strip,indicator_of_mem R]
      exact mul_le_mul (by linarith only [shape_line d i,R.2]) W.2 W.1 (by positivity)
    rw [trim_off t j,mul_zero]
    exact strip_pos K _
  rw [(ref_piece u).off _ i,zero_mul]
  exact strip_pos K _

theorem trim_pair {t : ℝ} (ht : t ∈ Icc u.b 0.30) (z : ℝ) :
    (Borel.slice u.ref (trim u t)).val z + (Borel.slice u.ref (trim u t)).val (-z) ≤
      0.70*(9.2*z^2+0.000273) := by
  rcases le_total 0 z with p|p
  · rw [trim_zero u t (neg_nonpos.mpr p)]
    linarith only [trim_cost d ht p,sq_nonneg (z-0.0165)]
  rw [trim_zero u t p]
  linarith only [trim_cost d ht (neg_nonneg.mpr p),sq_nonneg (z+0.0165)]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @trim_read
#check @shape_line
#check @trim_cost
#check @trim_pair
#print axioms trim_read
#print axioms shape_line
#print axioms trim_cost
#print axioms trim_pair
